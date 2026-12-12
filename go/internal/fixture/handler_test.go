package fixture

import "context"

// memory is the fixture's implementation: it keeps the items it was given.
type memory struct{ items []Item }

func newTestHandler() Handler { return &memory{} }

func (m *memory) Put(_ context.Context, name Name, window Window) (ItemID, error) {
	m.items = append(m.items, Item{Name: name, Window: window, Tags: []string{}})
	return ItemID(len(m.items) - 1), nil
}

func (m *memory) List(context.Context) ([]Item, error) {
	return append([]Item{}, m.items...), nil
}
