package pick

import (
	"context"
	"math/rand/v2"
	"os"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

// memory shows a random item among those that can be shown: an answer the
// spec does not fix. PICK_BUG=showHidden lets it pick a hidden one too.
type memory struct {
	items []ItemView
	bug   string
	rnd   *rand.Rand
}

// The pick is random, seeded from the case so a failing case runs again the same way.
func newTestHandler(t *lgs.Case) Handler {
	return &memory{bug: os.Getenv("PICK_BUG"), rnd: t.Rand()}
}

func (m *memory) Add(_ context.Context, hidden bool) (ItemID, error) {
	id := ItemID(len(m.items))
	m.items = append(m.items, ItemView{ID: id, Hidden: hidden})
	return id, nil
}

func (m *memory) Next(context.Context) (ItemID, error) {
	var showable []ItemID
	for _, it := range m.items {
		if !it.Shown && (!it.Hidden || m.bug == "showHidden") {
			showable = append(showable, it.ID)
		}
	}
	if len(showable) == 0 {
		return 0, ErrEmpty
	}
	id := showable[m.rnd.IntN(len(showable))]
	m.items[id].Shown = true
	return id, nil
}

func (m *memory) Get(_ context.Context, id ItemID) (ItemView, error) {
	if int(id) >= len(m.items) {
		return ItemView{}, ErrNotFound
	}
	return m.items[id], nil
}
