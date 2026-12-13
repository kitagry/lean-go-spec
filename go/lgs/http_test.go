package lgs

import (
	"encoding/json/v2"
	"reflect"
	"testing"

	"pgregory.net/rapid"
)

// A mutated request is still JSON, its root is still an object (so the model
// can be sent it with a $tag), and the original is left alone.
func TestMutate(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		orig := map[string]any{"key": map[string]any{"n": uint64(1)}, "lines": []any{map[string]any{"sku": uint32(0)}}, "note": "a"}
		before, _ := json.Marshal(orig, json.Deterministic(true))
		got := Mutate(t, orig)
		if after, _ := json.Marshal(orig, json.Deterministic(true)); string(after) != string(before) {
			t.Fatalf("the original changed: %s", after)
		}
		b, err := json.Marshal(got)
		if err != nil {
			t.Fatalf("not JSON: %v", err)
		}
		var root map[string]any
		if err := json.Unmarshal(b, &root); err != nil {
			t.Fatalf("root is not an object: %s", b)
		}
	})
}

// Every kind of mutation shows up.
func TestMutateKinds(t *testing.T) {
	seen := map[string]bool{}
	rapid.Check(t, func(t *rapid.T) {
		orig := map[string]any{"n": uint32(1), "s": "a"}
		got := Mutate(t, orig).(map[string]any)
		b, _ := json.Marshal(got)
		switch {
		case reflect.DeepEqual(got, orig):
			seen["none"] = true
		case len(got) < len(orig):
			seen["drop"] = true
		case len(got) > len(orig):
			seen["unknown"] = true
		case got["n"] == nil || got["s"] == nil:
			seen["null"] = true
		default:
			seen["value "+string(b)] = true
		}
	})
	for _, k := range []string{"none", "drop", "unknown", "null"} {
		if !seen[k] {
			t.Errorf("never saw %s; saw %v", k, seen)
		}
	}
}
