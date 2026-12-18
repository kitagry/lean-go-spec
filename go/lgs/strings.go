package lgs

import (
	"strconv"
	"unicode"

	"pgregory.net/rapid"
)

// stringRunes are what a drawn string is made of: letters, the spaces a trim
// drops (ASCII, a tab, the ideographic space U+3000) and a comma, a common
// separator. Input checks on whitespace and separators are drawn this way.
var stringRunes = []rune{'a', 'あ', ' ', ',', '\t', '\u3000'}

// DrawString draws a string. Half the time it is a string drawn before in
// the same case (mostly the config's, once it is drawn), so two strings are
// often equal (a tag and an excluded tag, a title and another note's). Else it
// is short (0 to 3 runes), up to min(bound+1, 20) one time in four, and of
// length bound or bound+1 one time in ten, so a rule on its length is tested
// on both sides. bound < 0 means no bound. A string past 20 runes repeats a
// short drawn one, so a long bound (2000) costs a few draws, not one per rune.
func (r *Refs) DrawString(t *rapid.T, label string, bound int) string {
	return r.drawString(t, label, bound, false)
}

// DrawStringTrim is DrawString for a string whose length a rule bounds once
// trimmed (`(Str.trim val).length ≤ bound`): a string drawn at the bound or
// past it has no spaces at its ends, so its trimmed length is its length,
// except that one past the bound it sometimes ends in a space (trimmed, it is
// at the bound), so the untrimmed length is tested against the rule too.
func (r *Refs) DrawStringTrim(t *rapid.T, label string, bound int) string {
	return r.drawString(t, label, bound, true)
}

func (r *Refs) drawString(t *rapid.T, label string, bound int, trim bool) string {
	// The last value of a draw picks the earlier string: rapid shrinks toward
	// the first, a fresh string, which keeps counterexamples readable.
	if len(r.strs) > 0 && rapid.IntRange(0, 1).Draw(t, label+".reuse") == 1 {
		// Three times in four one of the config's, which the operations are
		// compared with: a tag equal to an excluded one is otherwise left to luck.
		if len(r.configStrs) > 0 && rapid.IntRange(0, 3).Draw(t, label+".fromConfig") != 0 {
			return rapid.SampledFrom(r.configStrs).Draw(t, label)
		}
		return rapid.SampledFrom(r.strs).Draw(t, label)
	}
	n := drawLen(t, label, 3, bound)
	var s string
	if n <= longString {
		s = string(rapid.SliceOfN(rapid.SampledFrom(stringRunes), n, n).Draw(t, label))
	} else {
		unit := rapid.SliceOfN(rapid.SampledFrom(stringRunes), 1, 3).Draw(t, label+".unit")
		rs := make([]rune, n)
		for i := range rs {
			rs[i] = unit[i%len(unit)]
		}
		s = string(rs)
	}
	if trim && bound >= 0 && n >= bound && n > 0 {
		rs := []rune(s)
		for _, i := range []int{0, len(rs) - 1} {
			if unicode.IsSpace(rs[i]) {
				rs[i] = 'a'
			}
		}
		// Past the bound, a space at the end sometimes stays: the trimmed
		// length is then the bound, so a server that bounds the untrimmed
		// length rejects a string the rule takes.
		if n == bound+1 && n >= 2 && rapid.Bool().Draw(t, label+".pad") {
			rs[n-1] = ' '
			if unicode.IsSpace(rs[n-2]) {
				rs[n-2] = 'a'
			}
		}
		s = string(rs)
	}
	r.strs = append(r.strs, s)
	return s
}

// maxListNear is the longest length bound a list is drawn up to.
const maxListNear = 20

// longString is how long a string is drawn rune by rune; past it, it repeats.
const longString = 20

// drawLen draws a length: 0 to small, up to min(bound+1, 20) one time in four,
// and bound or bound+1 one time in ten (bound < 0: no bound).
func drawLen(t *rapid.T, label string, small, bound int) int {
	if bound < 0 {
		return rapid.IntRange(0, small).Draw(t, label+".len")
	}
	switch rapid.IntRange(0, 19).Draw(t, label+".lenKind") {
	case 18, 19:
		return bound + rapid.IntRange(0, 1).Draw(t, label+".len")
	case 13, 14, 15, 16, 17:
		return rapid.IntRange(0, min(bound+1, longString)).Draw(t, label+".len")
	}
	return rapid.IntRange(0, min(small, bound+1)).Draw(t, label+".len")
}

// DrawListNear is DrawList for a list whose length a rule bounds: its length
// is drawn as a string's (drawLen), so lists of bound and bound+1 elements
// come up too. A bound past maxListNear is not drawn up to: a list is drawn
// element by element, and its elements' own rules would mostly decide.
func DrawListNear[T any](t *rapid.T, label string, bound int, draw func(*rapid.T, string) (T, any, bool)) ([]T, any, bool) {
	if bound > maxListNear {
		bound = -1
	}
	n := drawLen(t, label, maxList, bound)
	atBound := bound >= 0 && n >= bound
	xs := make([]T, 0, n)
	raw := make([]any, 0, n)
	// valid is an element that keeps its rules; bad are those that do not.
	valid := -1
	var bad []int
	for i := range n {
		elem := label + "[" + strconv.Itoa(i) + "]"
		x, xr, xok := draw(t, elem)
		// At the bound, the length is what is tested: an element that breaks
		// its own rules would decide the answer first (ten valid tags are rare
		// otherwise), so it is drawn again a few times. Without a bound, an
		// invalid element is kept, so the entity's answer to it is tested.
		for try := 0; !xok && atBound && try < 5; try++ {
			x, xr, xok = draw(t, elem+".again")
		}
		xs = append(xs, x)
		raw = append(raw, xr)
		if !xok {
			bad = append(bad, i)
		} else if valid < 0 {
			valid = i
		}
	}
	// At the bound, an element still invalid (one with strict rules, a tag of
	// one word) repeats a valid one of the list, drawn before it or after.
	if atBound && valid >= 0 {
		for _, i := range bad {
			xs[i], raw[i] = xs[valid], raw[valid]
		}
		bad = nil
	}
	ok := len(bad) == 0
	return xs, raw, ok
}
