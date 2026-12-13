package lgs

import (
	"encoding/json/jsontext"
	"testing"

	"github.com/google/go-cmp/cmp"
)

// Keys are renamed at any depth, and only keys: a string value equal to a key stays.
func TestRenameKeys(t *testing.T) {
	got, err := RenameKeys([]byte(`{"id":1,"lines":[{"id":2,"name":"id"}],"x":{"id":[]}}`), map[string]string{"id": "reservation_id"})
	if err != nil {
		t.Fatal(err)
	}
	want := `{"reservation_id":1,"lines":[{"reservation_id":2,"name":"id"}],"x":{"reservation_id":[]}}`
	if diff := cmp.Diff(want, string(got)); diff != "" {
		t.Errorf("(-want +got):\n%s", diff)
	}
}

// Only a whole number is shifted: a broken id (null, a string, a fraction) goes
// to the server as it is, for it to reject.
func TestShiftRaw(t *testing.T) {
	for _, tc := range []struct {
		in, want any
	}{
		{uint32(3), uint64(4)},
		{nil, nil},
		{"x", "x"},
		{jsontext.Value("1.5"), jsontext.Value("1.5")},
	} {
		if diff := cmp.Diff(tc.want, ShiftRaw(tc.in, 1)); diff != "" {
			t.Errorf("ShiftRaw(%v, 1) (-want +got):\n%s", tc.in, diff)
		}
	}
}
