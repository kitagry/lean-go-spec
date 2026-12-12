package order

import (
	"context"
	"errors"
	"slices"
	"sync"

	"github.com/kitagry/lean-go-spec/go/examples/inventory"
	"github.com/kitagry/lean-go-spec/go/examples/payment"
)

// maxAttempts is how many times one call is sent before the order gives up for
// now and leaves its outcome unknown (a later Resume sends it again).
const maxAttempts = 3

type record struct {
	lines  []inventory.Line
	amount payment.Amount
	status Status
	stock  Leg
	pay    Leg
}

// Memory is the hand-written implementation of Handler, kept in memory. All
// state is kept as if persisted.
type Memory struct {
	mu     sync.Mutex
	stock  InventoryClient
	pay    PaymentClient
	orders []record
}

var _ Handler = (*Memory)(nil)

func NewMemory(stock InventoryClient, pay PaymentClient) *Memory {
	return &Memory{stock: stock, pay: pay}
}

func (m *Memory) get(id OrderID) (*record, error) {
	if uint64(id) >= uint64(len(m.orders)) {
		return nil, ErrNotFound
	}
	return &m.orders[id], nil
}

func holdKey(id OrderID, attempt int) inventory.HoldKey {
	return inventory.HoldKey{Order: uint64(id), Attempt: uint64(attempt)}
}

func payKey(id OrderID, attempt int) payment.Key {
	return payment.Key{Res: uint64(id), Attempt: uint64(attempt)}
}

// keyAttempt is the attempt part of the key of the i-th send of one call. The
// same key every time: a resend must not hold or charge again.
func keyAttempt(i int) int {
	if injectedBug == "newKeyPerRetry" {
		return i
	}
	return 0
}

// call sends f until it answers or maxAttempts sends time out. E is the
// callee's spec error: any other error means the outcome is unknown. The bool
// is false when the outcome is still unknown; the error is the spec's, if any.
func call[E error, T any](f func(attempt int) (T, error)) (T, error, bool) {
	for i := range maxAttempts {
		out, err := f(keyAttempt(i))
		var specErr E
		if err == nil || errors.As(err, &specErr) {
			return out, err, true
		}
	}
	var zero T
	return zero, nil, false
}

// The lock is held across calls: calls are sequential in this experiment, and
// it keeps the record from changing under a call.

func (m *Memory) Place(ctx context.Context, lines []inventory.Line, amount payment.Amount) (OrderID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.orders = append(m.orders, record{lines: slices.Clone(lines), amount: amount, status: StatusPlacing, stock: LegPending, pay: LegPending})
	id := OrderID(len(m.orders) - 1)
	r := &m.orders[id]
	m.reserve(ctx, id, r)
	m.charge(ctx, id, r)
	m.settle(ctx, id, r)
	return id, nil
}

func (m *Memory) reserve(ctx context.Context, id OrderID, r *record) {
	out, err, done := call[inventory.APIError](func(a int) (inventory.HoldOutcome, error) {
		return m.stock.Reserve(ctx, holdKey(id, a), r.lines)
	})
	if done {
		if err == nil && out == inventory.HoldOutcomeHeld {
			r.stock = LegDone
		} else {
			r.stock = LegRejected
		}
	}
}

func (m *Memory) charge(ctx context.Context, id OrderID, r *record) {
	_, err, done := call[payment.APIError](func(a int) (uint64, error) {
		return m.pay.Charge(ctx, payKey(id, a), r.amount)
	})
	switch {
	case done && err == nil:
		r.pay = LegDone
	case done:
		r.pay = LegRejected
	case injectedBug == "timeoutIsFailure":
		// "The charge timed out, so nothing was charged."
		r.pay = LegRejected
	}
}

func (m *Memory) release(ctx context.Context, id OrderID, r *record) {
	if _, err, done := call[inventory.APIError](func(int) (inventory.ReleaseOutcome, error) {
		return m.stock.Release(ctx, holdKey(id, 0))
	}); done && err == nil {
		r.stock = LegUndone
	}
}

func (m *Memory) refund(ctx context.Context, id OrderID, r *record) {
	if _, err, done := call[payment.APIError](func(int) (payment.RefundOutcome, error) {
		return m.pay.Refund(ctx, payKey(id, 0))
	}); done && err == nil {
		r.pay = LegUndone
	}
}

// undo undoes every leg that went through.
func (m *Memory) undo(ctx context.Context, id OrderID, r *record) {
	if r.stock == LegDone {
		r.stock = LegUndoing
		m.release(ctx, id, r)
	}
	if r.pay == LegDone && (injectedBug != "cancelOnlyStock" || r.status != StatusCancelling) {
		r.pay = LegUndoing
		m.refund(ctx, id, r)
	}
}

// settle moves the order on once its legs say so.
func (m *Memory) settle(ctx context.Context, id OrderID, r *record) {
	switch r.status {
	case StatusPlacing:
		switch {
		case r.stock == LegDone && r.pay == LegDone:
			r.status = StatusConfirmed
		case r.stock == LegRejected && injectedBug == "noRefundOnStockOut":
			r.status = StatusFailed
		case r.stock == LegRejected || r.pay == LegRejected:
			if r.stock == LegPending || r.pay == LegPending {
				return
			}
			r.status = StatusCompensating
			m.undo(ctx, id, r)
			m.settle(ctx, id, r)
		}
	case StatusCompensating, StatusCancelling:
		if r.stock == LegUndoing || r.pay == LegUndoing {
			return
		}
		if r.status == StatusCompensating {
			r.status = StatusFailed
		} else {
			r.status = StatusCancelled
		}
	}
}

func (m *Memory) Cancel(ctx context.Context, id OrderID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return err
	}
	if r.status != StatusConfirmed {
		return ErrInvalidTransition
	}
	r.status = StatusCancelling
	m.undo(ctx, id, r)
	m.settle(ctx, id, r)
	return nil
}

func (m *Memory) Resume(ctx context.Context, id OrderID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return err
	}
	switch r.stock {
	case LegPending:
		m.reserve(ctx, id, r)
	case LegUndoing:
		m.release(ctx, id, r)
	}
	switch r.pay {
	case LegPending:
		m.charge(ctx, id, r)
	case LegUndoing:
		m.refund(ctx, id, r)
	}
	m.settle(ctx, id, r)
	return nil
}

func view(id OrderID, r *record) OrderView {
	return OrderView{ID: id, Lines: slices.Clone(r.lines), Amount: r.amount, Status: r.status, Stock: r.stock, Pay: r.pay}
}

func (m *Memory) Get(_ context.Context, id OrderID) (OrderView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return OrderView{}, err
	}
	return view(id, r), nil
}

func (m *Memory) List(context.Context) ([]OrderView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	vs := make([]OrderView, 0, len(m.orders))
	for i := range m.orders {
		vs = append(vs, view(OrderID(i), &m.orders[i]))
	}
	return vs, nil
}
