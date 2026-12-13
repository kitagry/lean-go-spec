package inventory

import (
	"context"
	"slices"
	"sync"
)

// Memory is the hand-written implementation of Handler, kept in memory.
type Memory struct {
	mu    sync.Mutex
	items []item
	holds []Hold
}

type item struct{ initial, left uint64 }

var _ Handler = (*Memory)(nil)

// NewMemory starts with one item per stock, numbered in order.
func NewMemory(stocks []Stock) *Memory {
	m := &Memory{}
	for _, s := range stocks {
		m.items = append(m.items, item{initial: uint64(s.Val()), left: uint64(s.Val())})
	}
	return m
}

func (m *Memory) find(k HoldKey) *Hold {
	for i := range m.holds {
		if m.holds[i].Key == k {
			return &m.holds[i]
		}
	}
	return nil
}

func outcome(s HoldStatus) HoldOutcome {
	switch s {
	case HoldStatusRejected:
		return HoldOutcomeOutOfStock
	case HoldStatusVoided:
		return HoldOutcomeVoided
	default:
		return HoldOutcomeHeld
	}
}

func (m *Memory) Reserve(_ context.Context, k HoldKey, lines []Line) (HoldOutcome, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if h := m.find(k); h != nil {
		return outcome(h.Status), nil
	}
	// The ledger keeps its own copy: the caller's slice is not ours to keep.
	lines = slices.Clone(lines)
	for _, l := range lines {
		if int(l.Sku) >= len(m.items) {
			return "", ErrNotFound
		}
	}
	// Take from a copy, so a line that runs short leaves every item as it was.
	items := slices.Clone(m.items)
	if injectedBug == "partialReserve" {
		items = m.items
	}
	for _, l := range lines {
		it := &items[l.Sku]
		q := uint64(l.Qty.Val())
		if q > it.left {
			m.holds = append(m.holds, Hold{Key: k, Lines: lines, Status: HoldStatusRejected})
			return HoldOutcomeOutOfStock, nil
		}
		it.left -= q
	}
	m.items = items
	m.holds = append(m.holds, Hold{Key: k, Lines: lines, Status: HoldStatusHeld})
	return HoldOutcomeHeld, nil
}

func (m *Memory) Release(_ context.Context, k HoldKey) (ReleaseOutcome, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	h := m.find(k)
	if h == nil {
		// Void the key so a reserve delivered after this release holds nothing.
		m.holds = append(m.holds, Hold{Key: k, Lines: []Line{}, Status: HoldStatusVoided})
		return ReleaseOutcomeVoided, nil
	}
	switch h.Status {
	case HoldStatusHeld:
		m.give(h.Lines)
		h.Status = HoldStatusReleased
	case HoldStatusReleased:
		if injectedBug == "releaseTwice" {
			m.give(h.Lines)
		}
	case HoldStatusVoided:
		return ReleaseOutcomeVoided, nil
	}
	return ReleaseOutcomeReleased, nil
}

func (m *Memory) give(lines []Line) {
	for _, l := range lines {
		m.items[l.Sku].left += uint64(l.Qty.Val())
	}
}

func (m *Memory) Item(_ context.Context, sku ItemID) (ItemView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(sku) >= len(m.items) {
		return ItemView{}, ErrNotFound
	}
	it := m.items[sku]
	return ItemView{ID: sku, Initial: it.initial, Left: it.left}, nil
}

func (m *Memory) Items(context.Context) ([]ItemView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	views := make([]ItemView, 0, len(m.items))
	for i, it := range m.items {
		views = append(views, ItemView{ID: ItemID(i), Initial: it.initial, Left: it.left})
	}
	return views, nil
}

func (m *Memory) Holds(context.Context) ([]Hold, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return slices.Clone(m.holds), nil
}
