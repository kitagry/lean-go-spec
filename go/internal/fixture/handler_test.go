package fixture

import (
	"context"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

// memory is the fixture's implementation: it keeps the items it was given.
type memory struct{ items []Item }

func newTestHandler(*lgs.Case) Handler { return &memory{} }

func (m *memory) Put(_ context.Context, name Name, window Window) (ItemID, error) {
	m.items = append(m.items, Item{Name: name, Window: window, Tags: []string{}})
	return ItemID(len(m.items) - 1), nil
}

func (m *memory) List(context.Context) ([]Item, error) {
	return append([]Item{}, m.items...), nil
}

func (m *memory) Pick(_ context.Context, ids []ItemID, one *ItemID) ([]Name, error) {
	if one != nil {
		ids = append(ids, *one)
	}
	names := []Name{}
	for _, id := range ids {
		if int(id) < len(m.items) {
			names = append(names, m.items[id].Name)
		}
	}
	return names, nil
}

func (m *memory) SizePrime(context.Context, bool) (uint64, error) {
	return uint64(len(m.items)), nil
}
