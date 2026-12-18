package lgs

import (
	"reflect"
	"slices"
	"strconv"

	"pgregory.net/rapid"
)

// Refs tracks the rows each Ref type can point at, so generators pick existing
// ids (plus one that does not exist). Tables are named by the Lean row type.
type Refs struct {
	n map[string]uint32
	// strs are the strings drawn so far in this case, drawn again now and then.
	strs []string
	// configStrs are those of the config (drawn before SeenCounts): an
	// operation's string is compared with them (a tag the config excludes).
	configStrs  []string
	configDrawn bool
	// echoes are the Echo values answers showed, for Echo arguments.
	echoes []string
	// clock is the case's, for drawn times (DrawTime).
	clock *Clock
	// tables maps the generated id types to their tables, for SeenIn.
	tables map[reflect.Type]string
}

// NewRefs tracks the id types of tables. A zero Refs tracks no id but what
// Seen and SeenCounts tell it (SeenIn still records Echo values).
func NewRefs(tables map[reflect.Type]string) *Refs { return &Refs{tables: tables} }

// Seen records that id of table exists.
func (r *Refs) Seen(table string, id uint32) {
	if r.n == nil {
		r.n = map[string]uint32{}
	}
	r.n[table] = max(r.n[table], id+1)
}

// SeenCounts records the rows that exist from the start: the model's answer
// to a reset, for the rows a config creates.
// The generated tests call it right after drawing the config, so the strings
// drawn until then are the config's.
func (r *Refs) SeenCounts(counts map[string]uint32) {
	if !r.configDrawn {
		r.configDrawn = true
		r.configStrs = slices.Clone(r.strs)
	}
	for table, n := range counts {
		if n > 0 {
			r.Seen(table, n-1)
		}
	}
}

// SeenIn records every id inside v: an answer may carry ids in a view, a
// list or a structure, not only as the value it returns.
func (r *Refs) SeenIn(v any) {
	r.walk(reflect.ValueOf(v))
}

// echoer is the generated Echo type (LeanGoSpec.Echo).
var echoer = reflect.TypeFor[interface{ EchoValue() string }]()

func (r *Refs) walk(v reflect.Value) {
	if !v.IsValid() {
		return
	}
	if table, ok := r.tables[v.Type()]; ok {
		// Uint, not Interface: the id may sit in an unexported entity field.
		r.Seen(table, uint32(v.Uint()))
		return
	}
	if v.Kind() == reflect.String && v.Type().Implements(echoer) {
		if e := v.String(); !slices.Contains(r.echoes, e) {
			r.echoes = append(r.echoes, e)
		}
		return
	}
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if !v.IsNil() {
			r.walk(v.Elem())
		}
	case reflect.Slice, reflect.Array:
		for i := range v.Len() {
			r.walk(v.Index(i))
		}
	case reflect.Struct:
		for i := range v.NumField() {
			r.walk(v.Field(i))
		}
	}
}

// Draw picks an existing id of table, or the next one that does not exist yet.
func (r *Refs) Draw(t *rapid.T, table, label string) uint32 {
	return rapid.Uint32Range(0, r.n[table]).Draw(t, label)
}

// Count is how many rows of table the test has seen (ids 0..Count-1).
func (r *Refs) Count(table string) uint32 { return r.n[table] }

// The Draw* functions draw a value, its raw (JSON) form for the model, and
// whether its type can hold it: an entity that breaks its rules cannot, and
// then the model must answer invalidInput. Generated drawers have this shape.

// DrawRef draws an id of table as the id type T.
func DrawRef[T ~uint32](t *rapid.T, r *Refs, table, label string) (T, any, bool) {
	id := r.Draw(t, table, label)
	return T(id), id, true
}

// DrawEcho draws an Echo argument: seven times in eight one an answer showed
// (if any), else a string no answer showed (a stale or made-up value).
func DrawEcho[E ~string](t *rapid.T, r *Refs, label string) (E, any, bool) {
	// The last value picks a made-up one: rapid shrinks toward a seen value.
	if len(r.echoes) > 0 && rapid.IntRange(0, 7).Draw(t, label+".made") != 7 {
		e := rapid.SampledFrom(r.echoes).Draw(t, label)
		return E(e), e, true
	}
	e := r.DrawString(t, label, -1)
	return E(e), e, true
}

// maxList is how long a drawn list gets, as the Lean hunt's generator (0..2).
const maxList = 2

// DrawList draws a list of 0..2 elements. It is never nil, so its raw form
// encodes as [] like Lean's.
func DrawList[T any](t *rapid.T, label string, draw func(*rapid.T, string) (T, any, bool)) ([]T, any, bool) {
	n := rapid.IntRange(0, maxList).Draw(t, label+".len")
	xs := make([]T, 0, n)
	raw := make([]any, 0, n)
	ok := true
	for i := range n {
		x, xr, xok := draw(t, label+"["+strconv.Itoa(i)+"]")
		xs = append(xs, x)
		raw = append(raw, xr)
		ok = ok && xok
	}
	return xs, raw, ok
}

// DrawOption draws none (nil, raw null) or some value.
func DrawOption[T any](t *rapid.T, label string, draw func(*rapid.T, string) (T, any, bool)) (*T, any, bool) {
	if !rapid.Bool().Draw(t, label+".some") {
		return nil, nil, true
	}
	x, raw, ok := draw(t, label)
	return &x, raw, ok
}

// Value is a drawn value of a type that holds every value it is drawn from.
func Value[T any](v T) (T, any, bool) { return v, v, true }
