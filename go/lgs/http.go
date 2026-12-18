package lgs

import (
	"bytes"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"fmt"
	"maps"
	"net/http"
	"net/http/httptest"
	"reflect"
	"slices"

	"github.com/google/go-cmp/cmp"
	"github.com/google/go-cmp/cmp/cmpopts"
	"pgregory.net/rapid"
)

// Mutate returns v (a request in its raw JSON form, as the drawers make it),
// half the time as it is and otherwise broken in one place: a key dropped, an
// unknown key added, a value made null, a number Go or Lean cannot take
// (past uint32 or uint64, negative, a fraction, an exponent), or a value of
// another JSON type. The root stays an object. v itself is not changed.
func Mutate(t *rapid.T, v any) any {
	return mutate(t, v, true)
}

// MutateKnownKeys is Mutate without unknown keys, for a server that ignores
// keys it does not know.
func MutateKnownKeys(t *rapid.T, v any) any {
	return mutate(t, v, false)
}

func mutate(t *rapid.T, v any, unknown bool) any {
	v = StripAbsent(v)
	if !rapid.Bool().Draw(t, "mutate") {
		return v
	}
	paths := nodes(v, nil)
	at := paths[rapid.IntRange(0, len(paths)-1).Draw(t, "mutate.at")]
	return replaceAt(v, at, func(node any) any { return mutateNode(t, node, len(at) == 0, unknown) })
}

// A node of a raw value: the keys and indexes that lead to it.
type path []any

func nodes(v any, at path) []path {
	out := []path{at}
	switch x := v.(type) {
	case map[string]any:
		for _, k := range slices.Sorted(maps.Keys(x)) {
			out = append(out, nodes(x[k], append(slices.Clone(at), k))...)
		}
	case []any:
		for i, e := range x {
			out = append(out, nodes(e, append(slices.Clone(at), i))...)
		}
	}
	return out
}

// replaceAt copies the containers on the way to at and replaces the node there.
func replaceAt(v any, at path, f func(any) any) any {
	if len(at) == 0 {
		return f(v)
	}
	switch x := v.(type) {
	case map[string]any:
		c := maps.Clone(x)
		k := at[0].(string)
		c[k] = replaceAt(x[k], at[1:], f)
		return c
	case []any:
		c := slices.Clone(x)
		i := at[0].(int)
		c[i] = replaceAt(x[i], at[1:], f)
		return c
	}
	return v
}

// numbers Lean and Go must read alike: past uint32, past uint64, negative, a
// fraction, an integer with an exponent, and a fraction that only looks whole.
var numbers = []string{"4294967296", "18446744073709551616", "-1", "1.5", "1e2", "1.0"}

func mutateNode(t *rapid.T, node any, root, unknown bool) any {
	if m, ok := node.(map[string]any); ok {
		keys := slices.Sorted(maps.Keys(m))
		var kinds []string
		if unknown {
			kinds = append(kinds, "unknown")
		}
		if len(keys) > 0 {
			kinds = append(kinds, "drop", "null")
		}
		if len(kinds) == 0 {
			return m
		}
		c := maps.Clone(m)
		switch rapid.SampledFrom(kinds).Draw(t, "mutate.object") {
		case "unknown":
			c["unknownKey"] = uint32(0)
		case "drop":
			delete(c, rapid.SampledFrom(keys).Draw(t, "mutate.key"))
		case "null":
			c[rapid.SampledFrom(keys).Draw(t, "mutate.key")] = nil
		}
		return c
	}
	if root {
		return node
	}
	if isNumber(node) && rapid.Bool().Draw(t, "mutate.number") {
		return jsontext.Value(rapid.SampledFrom(numbers).Draw(t, "mutate.to"))
	}
	// A value of another JSON type.
	if _, ok := node.(string); ok {
		return jsontext.Value("1")
	}
	return jsontext.Value(`"x"`)
}

func isNumber(v any) bool {
	if raw, ok := v.(jsontext.Value); ok {
		return raw.Kind() == '0'
	}
	switch reflect.ValueOf(v).Kind() {
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
		reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64,
		reflect.Float32, reflect.Float64:
		return true
	}
	return false
}

// httpAnswer is an answer of the HTTP layer: the same three kinds as the model's.
type httpAnswer struct {
	OK            jsontext.Value `json:"ok"`
	Error         *string        `json:"error"`
	ProtocolError *string        `json:"protocolError"`
	InternalError *string        `json:"internalError"`
}

// CheckHTTP sends body (an operation's arguments as a JSON object) to the model
// as the operation tag and to srv as POST /tag, and fails t unless they answer
// alike: both malformed (400), both the same error of the spec (invalidInput
// 400, any other 422), or both ok (200). With values, the ok answers must be
// equal too; without, only what the request's decoding decides is compared
// (malformed, invalidInput, or past decoding), for a Handler whose answers
// the model does not predict (a caller's, which calls other services). It
// returns the answer and whether it was ok.
func CheckHTTP[T any](t *rapid.T, m *Model, tag string, body any, srv http.Handler, values bool) (T, bool) {
	mode := httpDecodeOnly
	if values {
		mode = httpValues
	}
	return checkHTTP[T](t, m, tag, body, srv, mode)
}

// CheckHTTPObserve is CheckHTTP for a spec that allows more than one answer:
// the model only decodes the request ($decode), and the HTTP layer's answer to
// a request past decoding is then checked against the spec (as Observe does),
// which moves the model to the state that answer leads to.
func CheckHTTPObserve[T any](t *rapid.T, m *Model, tag string, body any, srv http.Handler) (T, bool) {
	return checkHTTP[T](t, m, tag, body, srv, httpObserve)
}

type httpMode int

const (
	httpValues httpMode = iota
	httpDecodeOnly
	httpObserve
)

func checkHTTP[T any](t *rapid.T, m *Model, tag string, body any, srv http.Handler, mode httpMode) (T, bool) {
	var zero T
	op := map[string]any{"$tag": tag}
	if obj, ok := body.(map[string]any); ok {
		maps.Copy(op, obj)
	}
	var req any = op
	if mode == httpObserve {
		req = map[string]any{"$decode": op}
	}
	want, err := m.p.CallRaw(req)
	if err != nil {
		t.Fatal(err)
	}
	b, err := json.Marshal(StripAbsent(body))
	if err != nil {
		t.Fatal(err)
	}
	rec := httptest.NewRecorder()
	srv.ServeHTTP(rec, httptest.NewRequest(http.MethodPost, "/"+tag, bytes.NewReader(b)))
	var got httpAnswer
	if err := json.Unmarshal(rec.Body.Bytes(), &got); err != nil {
		t.Fatalf("POST /%s %s: answer %d %s: %v", tag, b, rec.Code, rec.Body, err)
	}
	fail := func(why string) {
		t.Fatalf("POST /%s %s: %s\nmodel: %s\nHTTP %d: %s", tag, b, why, describe(want), rec.Code, rec.Body)
	}
	if got.InternalError != nil {
		fail("the handler failed")
	}
	switch {
	case want.ProtocolError != nil:
		if got.ProtocolError == nil || rec.Code != http.StatusBadRequest {
			fail("the model rejects it as malformed")
		}
		return zero, false
	case want.Error != nil && *want.Error == "invalidInput":
		if got.Error == nil || *got.Error != "invalidInput" || rec.Code != http.StatusBadRequest {
			fail("the model answers invalidInput")
		}
		return zero, false
	case got.ProtocolError != nil:
		fail("the model takes it")
	case mode == httpObserve:
		// The model only decoded the request, so an invalidInput here is the
		// Handler's answer past decoding, which the spec's check decides on.
		out, status := map[string]any{"ok": got.OK}, http.StatusOK
		if got.Error != nil {
			out, status = map[string]any{"error": *got.Error}, http.StatusUnprocessableEntity
			if *got.Error == "invalidInput" {
				status = http.StatusBadRequest
			}
		}
		if rec.Code != status {
			fail(fmt.Sprintf("the answer is %d", status))
		}
		observe(t, m, op, out)
		if got.Error != nil {
			return zero, false
		}
		var v T
		if err := json.Unmarshal(got.OK, &v); err != nil {
			fail("decode the answer: " + err.Error())
		}
		return v, true
	case got.Error != nil && *got.Error == "invalidInput":
		fail("the model takes it")
	case mode == httpDecodeOnly:
		if got.Error != nil || rec.Code != http.StatusOK {
			return zero, false
		}
		var v T
		if err := json.Unmarshal(got.OK, &v); err != nil {
			fail("decode the answer: " + err.Error())
		}
		return v, true
	case want.Error != nil:
		if got.Error == nil || *got.Error != *want.Error || rec.Code != http.StatusUnprocessableEntity {
			fail("the model answers an error of the spec")
		}
		return zero, false
	}
	if got.Error != nil || rec.Code != http.StatusOK {
		fail("the model answers ok")
	}
	var w, g T
	if err := json.Unmarshal(want.OK, &w); err != nil {
		fail("decode the model's answer: " + err.Error())
	}
	if err := json.Unmarshal(got.OK, &g); err != nil {
		fail("decode the answer: " + err.Error())
	}
	if diff := cmp.Diff(w, g, allFields, timeToSecond, cmpopts.EquateEmpty()); diff != "" {
		fail("answers differ (-model +HTTP):\n" + diff)
	}
	return g, true
}
