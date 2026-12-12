package payment

import (
	"context"
	"slices"
	"sync"
)

// Memory is an in-memory Service.
type Memory struct {
	mu      sync.Mutex
	entries []Entry
}

func NewMemory() *Memory { return &Memory{} }

func (m *Memory) find(k Key) *Entry {
	for i := range m.entries {
		if m.entries[i].Key == k {
			return &m.entries[i]
		}
	}
	return nil
}

func (m *Memory) Charge(_ context.Context, k Key, amount uint32) (uint32, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e := m.find(k); e != nil {
		if e.Status == EntryVoided {
			return 0, ErrVoided
		}
		return e.Amount, nil
	}
	if amount == 0 {
		return 0, ErrInvalidAmount
	}
	m.entries = append(m.entries, Entry{Key: k, Amount: amount, Status: EntryCharged})
	return amount, nil
}

func (m *Memory) Refund(_ context.Context, k Key) (RefundOutcome, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	e := m.find(k)
	if e == nil {
		if injectedBug == "refundUnknownNotFound" {
			return "", ErrNotFound
		}
		// Void the key so a charge delivered after this refund cannot go through.
		m.entries = append(m.entries, Entry{Key: k, Status: EntryVoided})
		return Voided, nil
	}
	switch e.Status {
	case EntryCharged:
		e.Status = EntryRefunded
		if injectedBug == "refundForgetsKey" {
			m.entries = slices.DeleteFunc(m.entries, func(x Entry) bool { return x.Key == k })
		}
		return Refunded, nil
	case EntryVoided:
		return Voided, nil
	default:
		return Refunded, nil
	}
}

func (m *Memory) Ledger(context.Context) ([]Entry, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return slices.Clone(m.entries), nil
}
