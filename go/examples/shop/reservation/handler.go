package reservation

import (
	"context"
	"errors"
	"sync"

	"github.com/kitagry/lean-go-spec/go/examples/payment"
)

// maxAttempts is how many times one Confirm or Refund calls the payment
// service before it gives up and leaves the outcome unknown.
const maxAttempts = 3

type record struct {
	amount  payment.Amount
	status  Status
	attempt uint64
}

// Memory is the hand-written implementation of Handler, kept in memory. All
// state, including `paying`, is kept as if persisted: a restart would not lose it.
type Memory struct {
	mu  sync.Mutex
	pay PaymentClient
	rs  []record
}

var _ Handler = (*Memory)(nil)

func NewMemory(pay PaymentClient) *Memory { return &Memory{pay: pay} }

func (m *Memory) get(id ResID) (*record, error) {
	if uint64(id) >= uint64(len(m.rs)) {
		return nil, ErrNotFound
	}
	return &m.rs[id], nil
}

func keyOf(id ResID, r *record) payment.Key { return payment.Key{Res: uint64(id), Attempt: r.attempt} }

func (m *Memory) Create(_ context.Context, a payment.Amount) (ResID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.rs = append(m.rs, record{amount: a, status: StatusPending})
	return ResID(len(m.rs) - 1), nil
}

func isAPIError(err error) bool {
	var e payment.APIError
	return errors.As(err, &e)
}

// The lock is held across payment calls: calls are sequential in this
// experiment, and it keeps the record from changing under a call.
func (m *Memory) Confirm(ctx context.Context, id ResID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return err
	}
	switch r.status {
	case StatusPending:
		r.status = StatusPaying
	case StatusPaying:
		// Resume a charge whose outcome is unknown.
		if injectedBug == "newKeyPerConfirm" {
			r.attempt++
		}
	default:
		return ErrInvalidTransition
	}
	for i := range maxAttempts {
		if i > 0 && injectedBug == "newKeyPerRetry" {
			r.attempt++
		}
		_, err := m.pay.Charge(ctx, keyOf(id, r), r.amount)
		switch {
		case err == nil:
			r.status = StatusConfirmed
			return nil
		case isAPIError(err):
			r.status = StatusPending
			return nil
		}
	}
	if injectedBug == "pendingOnTimeout" {
		r.status = StatusPending
	}
	return nil
}

func (m *Memory) Cancel(_ context.Context, id ResID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return err
	}
	if r.status != StatusPending {
		return ErrInvalidTransition
	}
	r.status = StatusCancelled
	return nil
}

func (m *Memory) Refund(ctx context.Context, id ResID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return err
	}
	switch r.status {
	case StatusPaying:
		if injectedBug == "refundSkipsUnknown" {
			// "The charge timed out, so nothing was charged."
			r.status = StatusRefunded
			return nil
		}
		r.status = StatusRefunding
	case StatusConfirmed:
		r.status = StatusRefunding
	case StatusRefunding:
	default:
		return ErrInvalidTransition
	}
	for range maxAttempts {
		_, err := m.pay.Refund(ctx, keyOf(id, r))
		switch {
		case err == nil:
			r.status = StatusRefunded
			return nil
		case isAPIError(err):
			return nil
		}
	}
	return nil
}

func (m *Memory) Get(_ context.Context, id ResID) (ResView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	r, err := m.get(id)
	if err != nil {
		return ResView{}, err
	}
	return ResView{ID: id, Amount: r.amount, Status: r.status}, nil
}
