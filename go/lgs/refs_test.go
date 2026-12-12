package lgs

import (
	"encoding/json/v2"
	"reflect"
	"testing"

	"pgregory.net/rapid"
)

type itemID uint32

type line struct {
	Sku itemID
	Qty uint32
}

type entity struct{ sku itemID }

type hold struct {
	Lines []line
	Main  *itemID
	E     entity
}

// SeenIn finds the ids anywhere inside a value: in structs (exported or not),
// slices and pointers.
func TestRefsSeenIn(t *testing.T) {
	r := NewRefs(map[reflect.Type]string{reflect.TypeFor[itemID](): "Item"})
	main := itemID(4)
	r.SeenIn(hold{Lines: []line{{Sku: 2, Qty: 9}}, Main: &main, E: entity{sku: 6}})
	if got := r.Count("Item"); got != 7 {
		t.Fatalf("Count = %d, want 7", got)
	}
	r.SeenIn([]itemID{1})
	r.SeenIn(nil)
	if got := r.Count("Item"); got != 7 {
		t.Fatalf("Count = %d after smaller ids, want 7", got)
	}
}

// The rows a config creates are counted from the model's reset reply.
func TestRefsSeenCounts(t *testing.T) {
	var r Refs
	r.SeenCounts(map[string]uint32{"Item": 3})
	r.SeenCounts(map[string]uint32{"Item": 1})
	if got := r.Count("Item"); got != 3 {
		t.Fatalf("Count = %d, want 3", got)
	}
}

// A drawn list is never nil, so its raw form encodes as [] as Lean's does.
func TestDrawList(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		var r Refs
		r.Seen("Item", 1)
		xs, raw, ok := DrawList(t, "xs", func(t *rapid.T, label string) (itemID, any, bool) {
			return DrawRef[itemID](t, &r, "Item", label)
		})
		if !ok || xs == nil {
			t.Fatalf("ok %v, xs %v", ok, xs)
		}
		b, err := json.Marshal(raw)
		if err != nil {
			t.Fatal(err)
		}
		var back []uint32
		if err := json.Unmarshal(b, &back); err != nil || len(back) != len(xs) {
			t.Fatalf("raw %s, %v", b, err)
		}
		for i, x := range xs {
			if x > 2 || uint32(x) != back[i] {
				t.Fatalf("xs %v, raw %s", xs, b)
			}
		}
	})
}

// An invalid element makes the whole list invalid.
func TestDrawListInvalid(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		xs, _, ok := DrawList(t, "xs", func(*rapid.T, string) (int, any, bool) { return 0, 0, false })
		if ok != (len(xs) == 0) {
			t.Fatalf("%d elements, ok %v", len(xs), ok)
		}
		o, _, ok := DrawOption(t, "o", func(*rapid.T, string) (int, any, bool) { return 0, 0, false })
		if ok != (o == nil) {
			t.Fatalf("option %v, ok %v", o, ok)
		}
	})
	sawNone := false
	rapid.Check(t, func(t *rapid.T) {
		o, raw, ok := DrawOption(t, "o", func(*rapid.T, string) (int, any, bool) { return 5, 5, true })
		switch {
		case !ok:
			t.Fatal("not ok")
		case o == nil && raw != nil:
			t.Fatalf("none, raw %v", raw)
		case o == nil:
			sawNone = true
		case *o != 5 || raw != 5:
			t.Fatalf("some %d, raw %v", *o, raw)
		}
	})
	if !sawNone {
		t.Fatal("never drew none")
	}
}
