package lgs

import (
	"slices"
	"testing"
	"unicode/utf8"

	"pgregory.net/rapid"
)

// Without a bound, an element that breaks its rules is kept, not drawn again:
// the entity's answer to it is what is tested.
func TestDrawListNearKeepsInvalidWithoutBound(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		calls := 0
		xs, _, ok := DrawListNear(t, "xs", -1, func(t *rapid.T, label string) (int, any, bool) {
			calls++
			return 0, 0, false
		})
		if calls != len(xs) {
			t.Fatalf("draw called %d times for %d elements", calls, len(xs))
		}
		if len(xs) > 0 && ok {
			t.Fatal("a list of invalid elements is ok")
		}
	})
}

// At the bound, an element that breaks its rules is drawn again, so the
// length decides the answer.
func TestDrawListNearRedrawsAtBound(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		calls := 0
		xs, _, ok := DrawListNear(t, "xs", 1, func(t *rapid.T, label string) (int, any, bool) {
			calls++
			// Every other draw is invalid: one redraw makes it valid.
			return calls, calls, calls%2 == 0
		})
		if len(xs) >= 1 && !ok {
			t.Fatalf("elements %v at the bound were not drawn again", xs)
		}
	})
}

// Strings drawn earlier in a case come back, so two strings are often equal.
func TestDrawStringReuses(t *testing.T) {
	same := false
	rapid.Check(t, func(t *rapid.T) {
		var r Refs
		a := r.DrawString(t, "a", -1)
		b := r.DrawString(t, "b", -1)
		if n := len([]rune(a)); n > 3 {
			t.Fatalf("%q has %d runes, want at most 3 without a bound", a, n)
		}
		if a == b {
			same = true
		}
	})
	if !same {
		t.Fatal("no two drawn strings were equal")
	}
}

// A long bound is drawn at and past it, cheaply: the string repeats a short one.
func TestDrawStringLongBound(t *testing.T) {
	var lens []int
	// 50 fresh strings a case: with 100 cases, a 2000 or a 2001 is all but sure.
	rapid.Check(t, func(t *rapid.T) {
		for range 50 {
			s := NewRefs(nil).DrawString(t, "s", 2000)
			lens = append(lens, utf8.RuneCountInString(s))
		}
	})
	if !slices.Contains(lens, 2000) || !slices.Contains(lens, 2001) {
		t.Errorf("never drew 2000 or 2001 runes in %d strings", len(lens))
	}
	for _, n := range lens {
		if n > 20 && n < 2000 {
			t.Errorf("drew %d runes: past 20, only the bound and one more", n)
		}
	}
}
