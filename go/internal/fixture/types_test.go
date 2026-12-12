package fixture

import (
	"encoding/json/v2"
	"errors"
	"testing"
)

func TestEntityWithTwoFields(t *testing.T) {
	if _, err := NewWindow(3, 2); !isRule(err, "ordered: lo ≤ hi") {
		t.Errorf("NewWindow(3, 2) = %v", err)
	}
	if _, err := NewWindow(0, 100); !isRule(err, "bounded: hi < 100") {
		t.Errorf("NewWindow(0, 100) = %v", err)
	}
	w, err := NewWindow(1, 2)
	if err != nil || w.Lo() != 1 || w.Hi() != 2 {
		t.Fatalf("NewWindow(1, 2) = %v, %v", w, err)
	}
	b, _ := json.Marshal(w)
	if string(b) != `{"lo":1,"hi":2}` {
		t.Errorf("Window JSON = %s", b)
	}
	if err := json.Unmarshal([]byte(`{"lo":2,"hi":1}`), &w); err == nil {
		t.Error("decoding an unordered window succeeded")
	}
}

func TestStringLengthCountsRunes(t *testing.T) {
	if _, err := NewName("ああああ"); err != nil {
		t.Errorf("4 runes (12 bytes) rejected: %v", err)
	}
	if _, err := NewName("abcdef"); !isRule(err, "short: s.length ≤ maxName") {
		t.Errorf("6 runes = %v", err)
	}
	if _, err := NewName(""); !isRule(err, "nonEmpty: s.length ≠ 0") {
		t.Errorf("empty = %v", err)
	}
}

func TestPlainStructFields(t *testing.T) {
	// Unbounded Nat is uint64, List is a slice, Option is a pointer.
	var it Item
	it.Total = 1 << 40
	it.Tags = []string{"a"}
	it.Note = nil
	_ = ItemID(0)
}

func isRule(err error, rule string) bool {
	var v *ValidationError
	return errors.As(err, &v) && v.Rule == rule
}
