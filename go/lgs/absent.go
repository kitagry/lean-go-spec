package lgs

import (
	"slices"

	"pgregory.net/rapid"
)

// absenter is a value whose key is left out of a JSON object: Absent, or a
// generated Optional that is not set.
type absenter interface{ Absent() bool }

type absent struct{}

func (absent) Absent() bool { return true }

// Absent is the raw form of an Optional left out: its key is dropped from the
// objects sent to the model and the server.
var Absent any = absent{}

// StripAbsent copies v with every key whose value is absent left out, in
// objects at any depth. Values that are not raw objects or lists are kept.
func StripAbsent(v any) any {
	return pruneKeys(v, func(_ string, e any) bool {
		a, ok := e.(absenter)
		return ok && a.Absent()
	})
}

// pruneKeys copies the raw value v without the keys drop holds for (given the
// key and its value), in objects at any depth.
func pruneKeys(v any, drop func(string, any) bool) any {
	switch x := v.(type) {
	case map[string]any:
		c := make(map[string]any, len(x))
		for k, e := range x {
			if !drop(k, e) {
				c[k] = pruneKeys(e, drop)
			}
		}
		return c
	case []any:
		c := slices.Clone(x)
		for i, e := range c {
			c[i] = pruneKeys(e, drop)
		}
		return c
	}
	return v
}

// DrawOptional draws an Optional: half the time absent (its raw form is
// Absent), else a value from draw. mk builds the generated Optional.
func DrawOptional[T, O any](t *rapid.T, label string, draw func(*rapid.T, string) (T, any, bool), mk func(T, bool) O) (O, any, bool) {
	if !rapid.Bool().Draw(t, label+".set") {
		var zero T
		return mk(zero, false), Absent, true
	}
	x, raw, ok := draw(t, label)
	return mk(x, true), raw, ok
}
