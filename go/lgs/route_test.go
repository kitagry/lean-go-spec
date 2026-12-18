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

// IgnoreKeys and NullAsAbsent drop keys at any depth and keep every number as
// the server wrote it: 1.0 must still fail an integer, a uint64 must stay exact.
func TestDecodeDropsKeysKeepsNumbers(t *testing.T) {
	sh := RouteShape{IgnoreKeys: []string{"self"}, NullAsAbsent: true, OptionalKeys: []string{"t", "u"}}
	var got map[string]jsontext.Value
	err := sh.decode([]byte(`{"n":18446744073709551615,"f":1.0,"self":"/x","t":null,"o":null,"l":[{"self":1,"u":null},null]}`), &got)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]jsontext.Value{"n": jsontext.Value("18446744073709551615"), "f": jsontext.Value("1.0"), "o": jsontext.Value("null"), "l": jsontext.Value("[{},null]")}
	if diff := cmp.Diff(want, got); diff != "" {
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
