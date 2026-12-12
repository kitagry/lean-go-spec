package payment

import (
	"context"
	"slices"
	"sync"
)

// Memory is the hand-written implementation of Handler, kept in memory.
type Memory struct {
	mu      sync.Mutex
	entries []Entry
}

var _ Handler = (*Memory)(nil)

func NewMemory() *Memory { return &Memory{} }

func (m *Memory) find(k Key) *Entry {
	for i := range m.entries {
		if m.entries[i].Key == k {
			return &m.entries[i]
		}
	}
	return nil
}

func (m *Memory) Charge(_ context.Context, k Key, amount Amount) (uint64, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if e := m.find(k); e != nil {
		if e.Status == EntryStatusVoided {
			return 0, ErrVoided
		}
		return e.Amount, nil
	}
	m.entries = append(m.entries, Entry{Key: k, Amount: uint64(amount.Val()), Status: EntryStatusCharged})
	return uint64(amount.Val()), nil
}

func (m *Memory) Refund(_ context.Context, k Key) (RefundOutcome, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	e := m.find(k)
	if e == nil {
		if injectedBug == "refundUnknownNotFound" {
			return "", APIError("notFound")
		}
		// Void the key so a charge delivered after this refund cannot go through.
		m.entries = append(m.entries, Entry{Key: k, Status: EntryStatusVoided})
		return RefundOutcomeVoided, nil
	}
	switch e.Status {
	case EntryStatusCharged:
		e.Status = EntryStatusRefunded
		if injectedBug == "refundForgetsKey" {
			m.entries = slices.DeleteFunc(m.entries, func(x Entry) bool { return x.Key == k })
		}
		return RefundOutcomeRefunded, nil
	case EntryStatusVoided:
		return RefundOutcomeVoided, nil
	default:
		return RefundOutcomeRefunded, nil
	}
}

func (m *Memory) Ledger(context.Context) ([]Entry, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	return slices.Clone(m.entries), nil
}
