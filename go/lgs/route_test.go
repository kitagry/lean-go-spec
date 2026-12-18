package lgs

import (
	"encoding/json/jsontext"
	"errors"
	"io/fs"
	"net/http"
	"os"
	"testing"

	"github.com/google/go-cmp/cmp"
	"pgregory.net/rapid"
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

// A case's directory exists while the case runs and is gone after it.
func TestCaseTempDir(t *testing.T) {
	var dirs []string
	rapid.Check(t, func(t *rapid.T) {
		dir := NewCase(t).TempDir()
		if _, err := os.Stat(dir); err != nil {
			t.Fatal(err)
		}
		dirs = append(dirs, dir)
	})
	for _, dir := range dirs {
		if _, err := os.Stat(dir); !errors.Is(err, fs.ErrNotExist) {
			t.Errorf("%s is still there after its case: %v", dir, err)
		}
	}
}

// A -header value reads $VAR from the environment; a variable that is not set,
// or a header without a name, is an error rather than an empty credential.
func TestHeaderFlags(t *testing.T) {
	t.Setenv("LGS_TEST_TOKEN", "secret")
	h := headerFlags{}
	if err := h.Set("Authorization: Bearer $LGS_TEST_TOKEN"); err != nil {
		t.Fatal(err)
	}
	if got := http.Header(h).Get("Authorization"); got != "Bearer secret" {
		t.Errorf("Authorization = %q, want %q", got, "Bearer secret")
	}
	for _, v := range []string{"Authorization: Bearer $LGS_TEST_UNSET", ": x", "no colon"} {
		if err := (headerFlags{}).Set(v); err == nil {
			t.Errorf("Set(%q) = nil, want an error", v)
		}
	}
}

// With -base-url, the clock moves only on a server whose routes have an
// advance path; without -base-url, always.
func TestCanAdvance(t *testing.T) {
	if !CanAdvance("") || !CanAdvance("/clock") {
		t.Error("without -base-url, the clock moves")
	}
	old := *baseURL
	*baseURL = "http://example.invalid"
	t.Cleanup(func() { *baseURL = old })
	if CanAdvance("") {
		t.Error("-base-url and no advance path: the clock moves")
	}
	if !CanAdvance("/clock") {
		t.Error("-base-url and an advance path: the clock stands still")
	}
}
