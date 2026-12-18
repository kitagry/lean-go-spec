package lgs

import (
	"slices"
	"strings"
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

// At the bound, an element that cannot be drawn valid repeats a valid one of
// the list, also one drawn after it.
func TestDrawListNearRepeatsValidAtBound(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		xs, _, ok := DrawListNear(t, "xs", 2, func(t *rapid.T, label string) (string, any, bool) {
			// Only the second element is ever valid.
			return label, label, label == "xs[1]"
		})
		if len(xs) < 2 {
			return
		}
		if !ok {
			t.Fatalf("elements %v at the bound are not all valid", xs)
		}
		for _, x := range xs {
			if x != "xs[1]" {
				t.Fatalf("elements %v: an invalid one is kept", xs)
			}
		}
	})
}

// Once the config is drawn (SeenCounts), its strings come back more often than
// the others drawn before: an operation's string is compared with them.
func TestDrawStringReusesConfig(t *testing.T) {
	fromConfig, fromOps := 0, 0
	rapid.Check(t, func(t *rapid.T) {
		var r Refs
		c := r.DrawString(t, "config", -1)
		r.SeenCounts(nil)
		o := r.DrawString(t, "op", -1)
		if o == c {
			return
		}
		for range 10 {
			switch r.DrawString(t, "later", -1) {
			case c:
				fromConfig++
			case o:
				fromOps++
			}
		}
	})
	if fromConfig <= fromOps {
		t.Fatalf("the config's string came back %d times, another %d times", fromConfig, fromOps)
	}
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

// A trimmed length bound is drawn at and past it, with no spaces at the ends,
// and one past it with a space at the end, which trims to the bound.
func TestDrawStringTrimAtBound(t *testing.T) {
	var lens []int
	padded := false
	rapid.Check(t, func(t *rapid.T) {
		for range 50 {
			s := NewRefs(nil).DrawStringTrim(t, "s", 30)
			n := utf8.RuneCountInString(s)
			if n < 30 {
				continue
			}
			trimmed := utf8.RuneCountInString(strings.TrimSpace(s))
			lens = append(lens, trimmed)
			padded = padded || (n == 31 && trimmed == 30)
		}
	})
	if !slices.Contains(lens, 30) || !slices.Contains(lens, 31) {
		t.Errorf("never drew a trimmed length of 30 and 31: %v", lens)
	}
	if !padded {
		t.Error("never drew 31 runes that trim to 30")
	}
	for _, n := range lens {
		if n < 30 {
			t.Errorf("a string at the bound trims to %d runes", n)
		}
	}
}
