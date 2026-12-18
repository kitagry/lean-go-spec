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

// Reset starts a new run with the raw (JSON) config. It returns how many rows
// of each table the config created (the ids 0..n-1 exist from the start).
func (m *Model) Reset(t *rapid.T, config any) map[string]uint32 {
	counts, err := m.ResetTo(config)
	if err != nil {
		t.Fatal(err)
	}
	return counts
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

// answerText is an answer as the model would write it: JSON, and null for an
// operation without one (not the {} of an empty struct).
func answerText(got any) string {
	if _, unit := got.(struct{}); unit {
		return "null"
	}
	b, err := json.Marshal(got)
	if err != nil {
		return fmt.Sprintf("%+v", got)
	}
	return string(b)
}

// Check sends op to the model and fails t if got/err differ from its reply.
// E is the service's error type: any other error from the Handler is a failure.
func Check[E APIError, T any](t *rapid.T, m *Model, op any, got T, err error) {
	r := call(t, m, op)
	gotErr := specError[E](t, err)
	switch {
	case r.Error != nil && gotErr == nil:
		t.Fatalf("%v: model answered %q, handler answered %s", op, *r.Error, answerText(got))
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
		if diff := cmp.Diff(want, got, allFields, timeToSecond, cmpopts.EquateEmpty()); diff != "" {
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
	switch {
	case r.Error != nil:
		return *r.Error
	case r.ProtocolError != nil:
		return "malformed: " + *r.ProtocolError
	case r.Rejected != nil:
		return "rejected: " + *r.Rejected
	}
	return string(r.OK)
}

// allFields lets cmp see the unexported fields of generated entities.
var allFields = cmp.Exporter(func(reflect.Type) bool { return true })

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

// ResetTo is Reset outside a rapid check.
func (m *Model) ResetTo(config any) (map[string]uint32, error) {
	r, err := m.p.Call(map[string]any{"$reset": config})
	if err != nil {
		return nil, err
	}
	var counts map[string]uint32
	if err := json.Unmarshal(r.OK, &counts); err != nil {
		return nil, fmt.Errorf("decode the model's answer to $reset %s: %w", r.OK, err)
	}
	return counts, nil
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

// Observe sends op and the Handler's answer (got, or the spec's error err) to
// the model, for a spec that allows more than one answer. It fails t when the
// spec allows no such answer, or when the state the answer leads to breaks an
// invariant of the spec. The model then moves to that state.
func Observe[E APIError](t *rapid.T, m *Model, op map[string]any, got any, err error) {
	out := map[string]any{"ok": got}
	if err != nil {
		out = map[string]any{"error": *specError[E](t, err)}
	}
	observe(t, m, op, out)
}

func observe(t *rapid.T, m *Model, op map[string]any, out map[string]any) {
	r := call(t, m, map[string]any{"$observe": op, "out": out})
	answer := func() []byte {
		b, _ := json.Marshal(out)
		return b
	}
	if r.Rejected != nil {
		t.Fatalf("%v: the spec does not allow the handler's answer %s: %s", op, answer(), *r.Rejected)
	}
	var accepted struct {
		Broken []string `json:"broken"`
	}
	if err := json.Unmarshal(r.OK, &accepted); err != nil {
		t.Fatalf("%v: decode the model's answer %s: %v", op, r.OK, err)
	}
	if len(accepted.Broken) > 0 {
		t.Fatalf("%v: after the handler's answer %s, invariants broken: %v", op, answer(), accepted.Broken)
	}
}
