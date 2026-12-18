package lgs

import (
	"bytes"
	"context"
	"encoding/json/jsontext"
	"encoding/json/v2"
	"errors"
	"flag"
	"fmt"
	"io"
	"maps"
	"math/rand/v2"
	"net/http"
	"net/url"
	"os"
	"reflect"
	"slices"
	"strings"

	"github.com/google/go-cmp/cmp"
	"github.com/google/go-cmp/cmp/cmpopts"
	"pgregory.net/rapid"
)

// RouteShape is how a server's HTTP API differs from the spec's JSON: the
// status of each error of the spec, JSON keys with other names, and ids that
// count from another number (in Options). The generated HTTP clients fill it
// from a spec's routes.
type RouteShape struct {
	// Errors maps a status to the error of the spec it means.
	Errors map[int]string
	// Renames maps a key of the spec's JSON to the server's.
	Renames map[string]string
	// Options marshal the ids of a request as the server counts them.
	Options json.Options
	// IDBase is where the server's ids start, and IDTypes the generated id
	// types: an answer's ids are moved back to the spec's (from 0) after it is
	// decoded, as the generated types decode their fields without Options.
	IDBase  uint64
	IDTypes []reflect.Type
	// IgnoreKeys are keys of the server's answers the spec does not have: they
	// are dropped, at any depth, before an answer is read.
	IgnoreKeys []string
	// NullAsAbsent: the server reads a null as a key that is not there, and may
	// answer one so. A null under one of OptionalKeys (the keys of the spec's
	// Optional values) is dropped from its answers and from the requests the
	// model reads; an Option's null means none and stays.
	NullAsAbsent bool
	OptionalKeys []string
}

// RouteClient calls a server at Base.
type RouteClient struct {
	Base string
	// Header is added to every request (credentials).
	Header http.Header
	Client *http.Client
	Shape  *RouteShape
}

// NewRouteClient calls srv through routes of shape sh.
func NewRouteClient(srv Server, sh *RouteShape) RouteClient {
	return RouteClient{Base: srv.URL, Header: srv.Header, Client: http.DefaultClient, Shape: sh}
}

// PathArg is v as it appears in a path: its JSON form, without quotes for a
// string, escaped.
func (rc RouteClient) PathArg(v any) (string, error) {
	b, err := json.Marshal(v, rc.Shape.Options)
	if err != nil {
		return "", err
	}
	return pathForm(b), nil
}

// pathForm is the JSON value b as a path segment: a string without its
// quotes, escaped.
func pathForm(b []byte) string {
	s := string(b)
	if jsontext.Value(b).Kind() == '"' {
		var unquoted string
		if err := json.Unmarshal(b, &unquoted); err == nil {
			s = unquoted
		}
	}
	return url.PathEscape(s)
}

// do sends body (nil for none) to the route method path in the server's JSON,
// and reads the whole answer. sent is the body as sent.
func (rc RouteClient) do(ctx context.Context, method, path string, body any) (resp *http.Response, sent, got []byte, err error) {
	var reqBody io.Reader
	if body != nil {
		if sent, err = json.Marshal(StripAbsent(body), rc.Shape.Options); err != nil {
			return nil, nil, nil, err
		}
		if sent, err = RenameKeys(sent, rc.Shape.Renames); err != nil {
			return nil, nil, nil, err
		}
		reqBody = bytes.NewReader(sent)
	}
	req, err := http.NewRequestWithContext(ctx, method, strings.TrimSuffix(rc.Base, "/")+path, reqBody)
	if err != nil {
		return nil, nil, nil, err
	}
	if body != nil {
		req.Header.Set("Content-Type", "application/json")
	}
	addHeader(req, rc.Header)
	resp, err = rc.Client.Do(req)
	if err != nil {
		return nil, nil, nil, err
	}
	defer func() { _ = resp.Body.Close() }()
	got, err = io.ReadAll(resp.Body)
	return resp, sent, got, err
}

// Statuses are the statuses of a route's successes: OK with the answer as its
// body, and Empty (0 for none) with no body, for an answer that is none.
type Statuses struct {
	OK    int
	Empty int
}

// CallRoute calls the route method path (body is the JSON body, nil for none)
// and decodes the answer into out (nil when the operation answers nothing). A
// status of the route's ok answers out, its empty status answers none (out is
// zeroed); a status of an error of the spec is that error as an E; any other
// status is an error outside the spec.
func CallRoute[E APIError](ctx context.Context, rc RouteClient, method, path string, body map[string]any, ok Statuses, out any) error {
	// A nil map in an any is not nil: a route without a body must send none.
	var reqBody any
	if body != nil {
		reqBody = body
	}
	resp, _, b, err := rc.do(ctx, method, path, reqBody)
	if err != nil {
		return err
	}
	switch name, isErr := rc.Shape.Errors[resp.StatusCode]; {
	case ok.Empty != 0 && resp.StatusCode == ok.Empty:
		if len(b) != 0 {
			return fmt.Errorf("%s %s: %d has a body, but it answers none: %s", method, path, resp.StatusCode, b)
		}
		if out != nil {
			reflect.ValueOf(out).Elem().SetZero()
		}
		return nil
	case resp.StatusCode == ok.OK:
		if out == nil {
			return nil
		}
		if ok.Empty != 0 && isNull(b) {
			return fmt.Errorf("%s %s: %d null, but the route answers none with %d", method, path, resp.StatusCode, ok.Empty)
		}
		if err := rc.Shape.decode(b, out); err != nil {
			return fmt.Errorf("%s %s: %d %s: %w", method, path, resp.StatusCode, b, err)
		}
		return nil
	case isErr:
		return E(name)
	default:
		return fmt.Errorf("%s %s: unexpected status %d: %s", method, path, resp.StatusCode, b)
	}
}

// isNull reports whether b is the JSON null: an Option's none when the route
// has no empty status.
func isNull(b []byte) bool { return string(bytes.TrimSpace(b)) == "null" }

// decode reads the server's answer b into out (a pointer), with the spec's
// key names and ids.
func (sh *RouteShape) decode(b []byte, out any) error {
	back := make(map[string]string, len(sh.Renames))
	for lean, wire := range sh.Renames {
		back[wire] = lean
	}
	b, err := RenameKeys(b, back)
	if err != nil {
		return err
	}
	if len(sh.IgnoreKeys) > 0 || sh.NullAsAbsent {
		// Token by token, so a number keeps its digits (1.0 stays malformed, a
		// uint64 past 2^53 stays exact).
		b, err = rewriteKeys(b, func(dec *jsontext.Decoder, k string) (string, bool) {
			drop := slices.Contains(sh.IgnoreKeys, k) || (sh.NullAsAbsent && dec.PeekKind() == 'n' && slices.Contains(sh.OptionalKeys, k))
			return k, !drop
		})
		if err != nil {
			return err
		}
	}
	if err := json.Unmarshal(b, out); err != nil {
		return err
	}
	return sh.unshiftIDs(reflect.ValueOf(out))
}

// RenameKeys renames the keys of every JSON object in b that names maps.
func RenameKeys(b []byte, names map[string]string) ([]byte, error) {
	if len(names) == 0 {
		return b, nil
	}
	return rewriteKeys(b, func(_ *jsontext.Decoder, k string) (string, bool) {
		if to, ok := names[k]; ok {
			return to, true
		}
		return k, true
	})
}

// rewriteKeys copies the JSON b token by token, passing every key of its
// objects to f (with dec just past the key): f returns the key to write, or
// false to leave out the key and its value.
func rewriteKeys(b []byte, f func(dec *jsontext.Decoder, k string) (string, bool)) ([]byte, error) {
	dec := jsontext.NewDecoder(bytes.NewReader(b))
	var out bytes.Buffer
	enc := jsontext.NewEncoder(&out)
	for {
		// In an object, an even count of tokens read means a name comes next.
		kind, n := dec.StackIndex(dec.StackDepth())
		isName := kind == '{' && n%2 == 0
		tok, err := dec.ReadToken()
		if errors.Is(err, io.EOF) {
			break
		}
		if err != nil {
			return nil, err
		}
		if isName && tok.Kind() == '"' {
			k, keep := f(dec, tok.String())
			if !keep {
				if err := dec.SkipValue(); err != nil {
					return nil, err
				}
				continue
			}
			tok = jsontext.String(k)
		}
		if err := enc.WriteToken(tok); err != nil {
			return nil, err
		}
	}
	return bytes.TrimSpace(out.Bytes()), nil
}

// unshiftIDs moves every id inside v from the server's count to the spec's.
func (sh *RouteShape) unshiftIDs(v reflect.Value) error {
	if sh.IDBase == 0 || !v.IsValid() {
		return nil
	}
	if slices.Contains(sh.IDTypes, v.Type()) {
		if !v.CanSet() {
			return fmt.Errorf("an id the client cannot reach (in an entity's field): %v", v)
		}
		if v.Uint() < sh.IDBase {
			return fmt.Errorf("id %d is out of range (ids count from %d)", v.Uint(), sh.IDBase)
		}
		v.SetUint(v.Uint() - sh.IDBase)
		return nil
	}
	switch v.Kind() {
	case reflect.Pointer:
		if !v.IsNil() {
			return sh.unshiftIDs(v.Elem())
		}
	case reflect.Slice, reflect.Array:
		for i := range v.Len() {
			if err := sh.unshiftIDs(v.Index(i)); err != nil {
				return err
			}
		}
	case reflect.Struct:
		for i := range v.NumField() {
			if err := sh.unshiftIDs(v.Field(i)); err != nil {
				return err
			}
		}
	}
	return nil
}

// WriteShiftedID writes the spec's id v as the server counts it, from base.
func WriteShiftedID[T ~uint32](enc *jsontext.Encoder, v T, base uint64) error {
	return enc.WriteToken(jsontext.Uint(uint64(v) + base))
}

// RouteCase is one request of CheckRoute: an operation of the spec (tag and
// its arguments in the spec's JSON form) sent to its route.
type RouteCase struct {
	Tag    string
	Method string
	// Path is the route's path with its arguments in.
	Path string
	// PathArgs and Body are the arguments in the spec's JSON form; Body is what
	// goes in the request (maybe broken by Mutate), nil for a route without one.
	PathArgs map[string]any
	Body     any
	// IDKeys are the keys of Body that hold an id: the model reads them from 0,
	// the server from the Shape's IDBase.
	IDKeys []string
	OK     Statuses
}

// CheckRoute sends c to the server and the same operation to the model, and
// fails t unless they agree: a request the model rejects as malformed or as
// invalidInput gets the status of invalidInput, and a request it takes gets
// an answer the spec allows (compared with the model's when values, else
// checked as Observe does). It returns the server's answer and whether it was
// ok. The server's own routes, status codes and field names are tested this way,
// not only a generated HTTP layer.
func CheckRoute[E APIError, T any](t *rapid.T, m *Model, rc RouteClient, c RouteCase, values bool) (T, bool) {
	var zero T
	op := map[string]any{"$tag": c.Tag}
	maps.Copy(op, c.PathArgs)
	if obj, ok := c.Body.(map[string]any); ok {
		maps.Copy(op, obj)
	}
	if rc.Shape.NullAsAbsent {
		op = pruneKeys(op, func(k string, e any) bool {
			return e == nil && slices.Contains(rc.Shape.OptionalKeys, k)
		}).(map[string]any)
	}
	want, err := m.p.CallRaw(map[string]any{"$decode": op})
	if err != nil {
		t.Fatal(err)
	}
	modelSays := describe(want)
	resp, b, got, err := rc.do(t.Context(), c.Method, c.Path, rc.Shape.shiftKeys(c.Body, c.IDKeys))
	if err != nil {
		t.Fatal(err)
	}
	fail := func(why string) {
		t.Fatalf("%s %s %s: %s\nmodel: %s\nserver %d: %s", c.Method, c.Path, b, why, modelSays, resp.StatusCode, got)
	}
	rejected := want.ProtocolError != nil || (want.Error != nil && *want.Error == "invalidInput")
	switch {
	case rejected && rc.Shape.Errors[resp.StatusCode] != "invalidInput":
		fail("the model rejects the request, the server does not answer invalidInput's status")
	case rejected:
		return zero, false
	}
	// Past decoding: the server's answer, as the client reads it.
	var out map[string]any
	var answer T
	name, isErr := rc.Shape.Errors[resp.StatusCode]
	_, unit := any(zero).(struct{})
	switch {
	case c.OK.Empty != 0 && resp.StatusCode == c.OK.Empty:
		if len(got) != 0 {
			fail("the route's empty status has a body")
		}
		// none: the zero answer (a nil pointer).
		out = map[string]any{"ok": nil}
	case resp.StatusCode == c.OK.OK:
		// An operation without an answer (T is struct{}) has no body to read.
		if unit {
			out = map[string]any{"ok": nil}
			break
		}
		if c.OK.Empty != 0 && isNull(got) {
			fail(fmt.Sprintf("none answered as null, but the route answers it with %d", c.OK.Empty))
		}
		if err := rc.Shape.decode(got, &answer); err != nil {
			fail(err.Error())
		}
		raw, err := json.Marshal(answer)
		if err != nil {
			fail(err.Error())
		}
		out = map[string]any{"ok": jsontext.Value(raw)}
	case isErr:
		out = map[string]any{"error": name}
	default:
		fail("a status the routes do not name")
	}
	if !values {
		observe(t, m, op, out)
		return answer, !isErr
	}
	// The model's own answer, compared with the server's.
	r := call(t, m, op)
	modelSays = describe(r)
	if r.Error != nil || isErr {
		if r.Error == nil || !isErr || *r.Error != name {
			fail("the server and the model answer differently")
		}
		return zero, false
	}
	if unit {
		return zero, true
	}
	var w T
	if err := json.Unmarshal(r.OK, &w); err != nil {
		fail("decode the model's answer: " + err.Error())
	}
	if diff := cmp.Diff(w, answer, allFields, timeToSecond, cmpopts.EquateEmpty()); diff != "" {
		fail("answers differ (-model +server):\n" + diff)
	}
	return answer, true
}

// shiftKeys is body with the ids at keys counted from IDBase, as the server
// reads them.
func (sh *RouteShape) shiftKeys(body any, keys []string) any {
	obj, ok := body.(map[string]any)
	if !ok || sh.IDBase == 0 || len(keys) == 0 {
		return body
	}
	c := maps.Clone(obj)
	for _, k := range keys {
		if v, ok := c[k]; ok {
			c[k] = ShiftRaw(v, sh.IDBase)
		}
	}
	return c
}

// ShiftRaw is the raw id v (a drawn request value) counted from base, as a
// server that counts its ids from base reads it. A value that is not a whole
// number (null included) is left as it is, for the server to reject.
func ShiftRaw(v any, base uint64) any {
	b, err := json.Marshal(v)
	if err != nil || jsontext.Value(b).Kind() != '0' {
		return v
	}
	var n uint64
	if err := json.Unmarshal(b, &n); err != nil {
		return v
	}
	return n + base
}

// RawPathArg is the raw value v (a drawn request value) as it appears in a
// path, counted from shift if it is an id.
func RawPathArg(v any, shift uint64) string {
	if shift != 0 {
		v = ShiftRaw(v, shift)
	}
	b, err := json.Marshal(v)
	if err != nil {
		return url.PathEscape(fmt.Sprint(v))
	}
	return pathForm(b)
}

var baseURL = flag.String("base-url", "", "drive the server at this URL in the generated server tests, instead of newTestServer's")

// headerFlags are the -header flags: "Name: value", the value with $VAR
// expanded, so a secret stays in the environment.
type headerFlags http.Header

func (h headerFlags) String() string { return fmt.Sprint(http.Header(h)) }

func (h headerFlags) Set(v string) error {
	name, value, ok := strings.Cut(v, ":")
	name = strings.TrimSpace(name)
	if !ok || name == "" {
		return fmt.Errorf("-header %q: want \"Name: value\"", v)
	}
	// An unset variable would send an empty credential, and the server's 401
	// would not say why.
	var unset []string
	value = os.Expand(strings.TrimSpace(value), func(k string) string {
		s, ok := os.LookupEnv(k)
		if !ok {
			unset = append(unset, "$"+k)
		}
		return s
	})
	if len(unset) > 0 {
		return fmt.Errorf("-header %s: %s not set", name, strings.Join(unset, ", "))
	}
	http.Header(h).Add(name, value)
	return nil
}

var baseHeader = headerFlags{}

func init() {
	flag.Var(baseHeader, "header", "with -base-url, a header for every request (\"Authorization: Bearer $TOKEN\"); repeat for more")
}

// Server is a server a case drives: its base URL, and the headers every
// request carries (credentials). newTestServer returns one.
type Server struct {
	URL    string
	Header http.Header
}

// Case is a case of a generated server test: a rapid.T with what starting a
// server needs, such as a directory that is removed when the case ends.
type Case struct {
	*rapid.T
	clock *Clock
}

// NewCase wraps t.
// A spec without a clock leaves it at defaultNow, where drawn times are near.
func NewCase(t *rapid.T) *Case { return &Case{T: t, clock: &Clock{now: defaultNow}} }

// Clock is the case's clock, which the test moves: give its Now to the
// implementation in place of time.Now. For a spec with a clock it starts at
// the spec's time and moves as the spec's does.
func (c *Case) Clock() *Clock { return c.clock }

// TempDir is a new directory, removed when the case ends.
func (c *Case) TempDir() string {
	dir, err := os.MkdirTemp("", "lgs-case-")
	if err != nil {
		c.Fatal(err)
	}
	c.Cleanup(func() { _ = os.RemoveAll(dir) })
	return dir
}

// Rand is a random source seeded from the case: a server that picks at random
// (an item, a token) takes it in newTestServer, so that a failing case shrinks
// and runs again the same way.
func (c *Case) Rand() *rand.Rand {
	seed := rapid.Uint64().Draw(c.T, "rand.seed")
	return rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))
}

func addHeader(req *http.Request, h http.Header) {
	for name, values := range h {
		for _, v := range values {
			req.Header.Add(name, v)
		}
	}
}

// postJSON POSTs body as JSON to u with header, and fails t unless the answer
// is a 2xx; what names the endpoint in the failure.
func postJSON(t *rapid.T, u string, header http.Header, body any, what string) {
	b, err := json.Marshal(body)
	if err != nil {
		t.Fatal(err)
	}
	req, err := http.NewRequestWithContext(t.Context(), http.MethodPost, u, bytes.NewReader(b))
	if err != nil {
		t.Fatal(err)
	}
	req.Header.Set("Content-Type", "application/json")
	addHeader(req, header)
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	got, _ := io.ReadAll(resp.Body)
	_ = resp.Body.Close()
	if resp.StatusCode/100 != 2 {
		t.Fatalf("POST %s %s: %s answers %d: %s", u, b, what, resp.StatusCode, got)
	}
}

// ServerAt is the server a case drives: with -base-url, that server (with the
// -header flags), put back to the start by POSTing configRaw to resetPath
// (which the spec's routes declare); else a fresh one from start.
func ServerAt(t *rapid.T, resetPath string, configRaw any, start func() Server) Server {
	if *baseURL == "" {
		return start()
	}
	if resetPath == "" {
		t.Fatal("-base-url: the routes declare no reset path, so the server cannot be put back to the start before each case")
	}
	postJSON(t, strings.TrimSuffix(*baseURL, "/")+resetPath, http.Header(baseHeader), configRaw, "reset")
	return Server{URL: *baseURL, Header: http.Header(baseHeader).Clone()}
}
