package lgs

import (
	"encoding/json/v2"
	"errors"
	"fmt"
	"reflect"
	"testing"

	"github.com/google/go-cmp/cmp"
	"github.com/google/go-cmp/cmp/cmpopts"
	"pgregory.net/rapid"
)

// Model is the reference model of one service.
type Model struct{ p *Proc }

// StartModel starts the model at path and checks that it was built from the
// same spec as the generated code (specHash).
func StartModel(t testing.TB, path, specHash string) *Model {
	t.Helper()
	m := &Model{p: Start(t, path)}
	r, err := m.p.Call(map[string]any{"$hello": map[string]any{}})
	if err != nil {
		t.Fatal(err)
	}
	var hello struct {
		SpecHash string `json:"specHash"`
	}
	if err := json.Unmarshal(r.OK, &hello); err != nil {
		t.Fatal(err)
	}
	if hello.SpecHash != specHash {
		t.Fatalf("%s was built from another version of the spec than the generated Go code; run `go generate`", path)
	}
	return m
}

// Reset starts a new run with the raw (JSON) config.
func (m *Model) Reset(t *rapid.T, config any) {
	if _, err := m.p.Call(map[string]any{"$reset": config}); err != nil {
		t.Fatal(err)
	}
}

// Op is an operation in the model's JSON form.
func Op(tag string, kv ...any) map[string]any {
	op := map[string]any{"$tag": tag}
	for i := 0; i+1 < len(kv); i += 2 {
		op[kv[i].(string)] = kv[i+1]
	}
	return op
}

// APIError is the constraint of a service's generated error type.
type APIError interface {
	~string
	error
}

// Check sends op to the model and fails t if got/err differ from its reply.
// E is the service's error type: any other error from the Handler is a failure.
func Check[E APIError, T any](t *rapid.T, m *Model, op any, got T, err error) {
	r := call(t, m, op)
	gotErr := specError[E](t, err)
	switch {
	case r.Error != nil && gotErr == nil:
		t.Fatalf("%v: model answered %q, handler answered %+v", op, *r.Error, got)
	case r.Error != nil && *r.Error != *gotErr:
		t.Fatalf("%v: model answered %q, handler answered %q", op, *r.Error, *gotErr)
	case r.Error == nil && gotErr != nil:
		t.Fatalf("%v: model answered %s, handler answered %q", op, r.OK, *gotErr)
	case r.Error == nil:
		var want T
		if err := json.Unmarshal(r.OK, &want); err != nil {
			t.Fatalf("%v: decode the model's answer %s: %v", op, r.OK, err)
		}
		// A nil and an empty slice are the same answer on the wire (both encode
		// as []), so a Handler may return either.
		if diff := cmp.Diff(want, got, allFields, cmpopts.EquateEmpty()); diff != "" {
			t.Fatalf("%v: answers differ (-model +handler):\n%s", op, diff)
		}
	}
}

// CheckErr is Check for an operation that returns no value.
func CheckErr[E APIError](t *rapid.T, m *Model, op any, err error) {
	Check[E](t, m, op, struct{}{}, err)
}

// ExpectInvalid checks that the model answers op, whose arguments break an
// entity's rule (so the Handler is not called), with invalidInput.
func ExpectInvalid(t *rapid.T, m *Model, op any) {
	r := call(t, m, op)
	if r.Error == nil || *r.Error != "invalidInput" {
		t.Fatalf("%v: the Go constructor rejected an argument, but the model answered %s", op, describe(r))
	}
}

func call(t *rapid.T, m *Model, op any) Reply {
	r, err := m.p.Call(op)
	if err != nil {
		t.Fatal(err)
	}
	return r
}

func specError[E APIError](t *rapid.T, err error) *string {
	if err == nil {
		return nil
	}
	var e E
	if !errors.As(err, &e) {
		t.Fatalf("handler returned an error outside the spec: %v", err)
	}
	s := string(e)
	return &s
}

func describe(r Reply) string {
	if r.Error != nil {
		return *r.Error
	}
	return string(r.OK)
}

// allFields lets cmp see the unexported fields of generated entities.
var allFields = cmp.Exporter(func(reflect.Type) bool { return true })

// Refs tracks the rows each Ref type can point at, so generators pick existing
// ids (plus one that does not exist).
type Refs struct{ n map[string]uint32 }

// Seen records that id of table exists.
func (r *Refs) Seen(table string, id uint32) {
	if r.n == nil {
		r.n = map[string]uint32{}
	}
	r.n[table] = max(r.n[table], id+1)
}

// Draw picks an existing id of table, or the next one that does not exist yet.
func (r *Refs) Draw(t *rapid.T, table, label string) uint32 {
	return rapid.Uint32Range(0, r.n[table]).Draw(t, label)
}

// NearBound draws from 0..small, and one time in ten bound or bound+1, so a
// rule whose bound lies past the small range is tested too.
func NearBound(t *rapid.T, label string, small, bound uint64) uint64 {
	// rapid shrinks a draw toward 0, so 0 must pick the small range; otherwise a
	// shrunk counterexample drifts to the bound (a capacity of 1000, say).
	if rapid.IntRange(0, 9).Draw(t, label+".edge") == 9 {
		return bound + rapid.Uint64Range(0, 1).Draw(t, label)
	}
	return rapid.Uint64Range(0, small).Draw(t, label)
}

// ResetTo starts a new run with the raw (JSON) config, outside a rapid check.
func (m *Model) ResetTo(config any) error {
	_, err := m.p.Call(map[string]any{"$reset": config})
	return err
}

// Invoke sends op and decodes the answer into out (nil for an operation that
// returns nothing). An answer of the spec's errors is returned as an E; any
// other error means the model process misbehaved.
func Invoke[E APIError](m *Model, op any, out any) error {
	r, err := m.p.Call(op)
	if err != nil {
		return err
	}
	if r.Error != nil {
		return E(*r.Error)
	}
	if out == nil {
		return nil
	}
	if err := json.Unmarshal(r.OK, out); err != nil {
		return fmt.Errorf("%v: decode the model's answer %s: %w", op, r.OK, err)
	}
	return nil
}

// Count is how many rows of table the test has seen (ids 0..Count-1).
func (r *Refs) Count(table string) uint32 { return r.n[table] }

// SpecErr fails t when err is neither nil nor one of the spec's errors E.
func SpecErr[E APIError](t *rapid.T, err error) {
	if err != nil {
		specError[E](t, err)
	}
}

// CheckInvariants asks the system's model which of its invariants obs, what
// the test observed, breaks, and fails t if any does.
func CheckInvariants(t *rapid.T, sys *Model, obs any) {
	r := call(t, sys, map[string]any{"$check": obs})
	var broken []string
	if err := json.Unmarshal(r.OK, &broken); err != nil {
		t.Fatalf("decode the system model's answer %s: %v", r.OK, err)
	}
	if len(broken) > 0 {
		b, _ := json.Marshal(obs)
		t.Fatalf("invariants broken: %v\nobserved: %s", broken, b)
	}
}
