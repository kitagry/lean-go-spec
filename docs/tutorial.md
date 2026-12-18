# Tutorial: a booking service

This builds a small service from an empty directory: its spec in Lean, a hunt
for holes in the spec, the generated Go code, and an implementation the
generated tests check; then an operation whose answer the spec leaves to the
implementation, and tests against a server with routes of its own. It takes
about half an hour.

[日本語版](ja/tutorial.md)

You need [elan](https://github.com/leanprover/elan) (it installs the Lean
version a project asks for) and Go 1.27.

## 1. The project

One directory holds both the Lean package and the Go module. The Go package
`tickets` and the Lean library `Tickets` share the directory `tickets/`.

```
tickets-demo/
  lean-toolchain
  lakefile.toml
  go.mod
  .gitignore              .lake/ (lake's clones and builds)
  tickets/
    Tickets.lean          the spec
    Tickets/Main.lean     the spec as a reference model (a command the Go tests run)
    Tickets/Hunt.lean     the hole hunt
    gen.go                go:generate
    memory.go             your implementation
    handler_test.go       one line that hands the implementation to the tests
```

`lean-toolchain`:

```
leanprover/lean4:v4.36.0
```

`lakefile.toml`:

```toml
name = "tickets"
defaultTargets = ["Tickets", "tickets-model"]

[[require]]
name = "lean-go-spec"
git = "https://github.com/kitagry/lean-go-spec"
subDir = "lean"
rev = "main"

[[lean_lib]]
name = "Tickets"
srcDir = "tickets"

[[lean_exe]]
name = "tickets-model"
srcDir = "tickets"
root = "Tickets.Main"
```

(With a local clone of lean-go-spec, `path = "../lean-go-spec/lean"` (its path)
in place of `git`, `subDir` and `rev`.)

`.gitignore` keeps lake's clones and builds out of git:

```
.lake/
```

## 2. The spec

`tickets/Tickets.lean`. A venue has a capacity (the config a fresh service
starts with); a booking takes 1 to 4 seats; a booking can be cancelled. The
invariant: the free seats and the booked ones add up to the capacity.

The file has, in order: the types the API uses, the state, the errors, the
operations (`Op`) and their results (`Op.Resp`), how each operation changes
the state (`step`), the invariant (`seatsAddUp`), and the service that ties
them together.

```lean
import LeanGoSpec

namespace Tickets

open LeanGoSpec

/-- How many seats one booking takes. -/
structure Seats where
  val : Nat
  pos : 1 ≤ val
  max : val ≤ 4
  deriving Api

/-- How many seats the venue has. -/
structure Capacity where
  val : Nat
  max : val ≤ 100
  deriving Api

inductive Status where
  | booked
  | cancelled
  deriving Api, DecidableEq

structure Booking where
  seats : Seats
  status : Status

structure State where
  capacity : Capacity
  free : Nat
  bookings : Table Booking

inductive ApiError where
  | invalidInput
  | notFound
  | soldOut
  deriving Api

structure BookingView where
  id : Ref Booking
  seats : Seats
  status : Status
  deriving Api

inductive Op where
  | book (seats : Seats)
  | cancel (id : Ref Booking)
  | get (id : Ref Booking)
  deriving Api

abbrev Op.Resp : Op → Type
  | .book _ => Ref Booking
  | .cancel _ => Unit
  | .get _ => BookingView

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .book seats => do
    if seats.val > s.free then throw .soldOut
    let (t, id) := s.bookings.insert ⟨seats, .booked⟩
    return ({ s with free := s.free - seats.val, bookings := t }, id)
  | .cancel id => do
    let b ← (s.bookings.find id).orThrow .notFound
    return ({ s with free := s.free + b.seats.val,
                     bookings := s.bookings.set id { b with status := .cancelled } }, ())
  | .get id => do
    let b ← (s.bookings.find id).orThrow .notFound
    return (s, ⟨id, b.seats, b.status⟩)

/-- The free seats and the booked ones add up to the capacity. -/
def seatsAddUp (s : State) : Bool :=
  s.free + (s.bookings.rows.filter (·.status = .booked) |>.map (·.seats.val)).sum == s.capacity.val

@[api_service]
def service : Service where
  name := "tickets"
  Config := Capacity
  State := State
  init c := ⟨c, c.val, .empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  invariants := [inv "seatsAddUp" seatsAddUp]

end Tickets
```

The marks:

- `deriving Api` on every type the API mentions. A structure with `Prop` fields
  (rules, like `pos : 1 ≤ val` in `Seats`) is an *entity*: its rules become
  checks in Go (`NewSeats`) and in the JSON decoding of both Lean and Go.
- `Table Booking` holds the rows; `Ref Booking` points at one. Ids are positions,
  numbered from 0.
- `Op.Resp` gives each operation its result type. `Unit` becomes a Go method that
  returns only an `error`.
- The error type needs an `invalidInput` constructor: it is the answer to an
  argument that breaks an entity's rule.
- `@[api_service]` marks the service for the codegen. The state never reaches Go.

## 3. Hunt for holes

`#hunt` runs random sequences of operations on the spec and looks for one that
breaks an invariant. `tickets/Tickets/Hunt.lean`:

```lean
import Tickets
import LeanGoSpec.Hunt

derive_hunt_gens Tickets.service
#hunt Tickets.service
```

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: seatsAddUp breaks after 3 operation(s)
  config: 13
  book seats=1
  cancel id=0
  cancel id=0
```

Cancelling twice gives the seats back twice. Fix `step` in
`tickets/Tickets.lean`: cancelling a booking that is already cancelled succeeds
and changes nothing.

```lean
  | .cancel id => do
    let b ← (s.bookings.find id).orThrow .notFound
    if b.status = .cancelled then return (s, ())
    return ({ s with free := s.free + b.seats.val,
                     bookings := s.bookings.set id { b with status := .cancelled } }, ())
```

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: no invariant broke in 1000 scenarios
```

## 4. The reference model

The reference model is the spec run as a command. `tickets/Tickets/Main.lean`
serves it over stdin/stdout. The generated Go tests start it, send it the same
operations as your implementation, and compare the two results.

```lean
import Tickets
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Tickets.service (spec_hash% Tickets)
```

`spec_hash%` records which version of the spec the command was built from. When
it differs from the version the Go code was generated from, the generated tests
stop with "... was built from another version of the spec than the generated Go
code; run `go generate`".

## 5. Generate the Go code

The codegen writes the Go types, the `Handler` interface and the tests from the
spec. Set up the Go module first. `go.mod`:

```
module example.com/tickets

go 1.27
```

The generated tests use the library `github.com/kitagry/lean-go-spec/go` and
[rapid](https://github.com/flyingmutant/rapid), a property-based testing
library; `go mod tidy`, after generating, adds both. (With a local clone, add
`require github.com/kitagry/lean-go-spec/go v0.0.0` and
`replace github.com/kitagry/lean-go-spec/go => ../lean-go-spec/go`.)

`tickets/gen.go` (its `cd ..` goes up to the lake package, one directory above):

```go
// Package tickets is generated from Tickets.lean.
package tickets

//go:generate sh -c "cd .. && lake build Tickets tickets-model lean-go-spec && lake exe lean-go-spec gen Tickets --out tickets --go-package tickets"
```

```
$ go generate ./... && go mod tidy
wrote tickets/types_gen.go
wrote tickets/api_gen.go
wrote tickets/spec_gen_test.go
wrote tickets/http_gen.go
wrote tickets/http_gen_test.go
wrote tickets/ticketstest/model_gen.go
wrote tickets/ticketstest/faults_gen.go
```

`api_gen.go` has the interface to implement:

```go
type Handler interface {
	Book(ctx context.Context, seats Seats) (BookingID, error)
	Cancel(ctx context.Context, id BookingID) error
	Get(ctx context.Context, id BookingID) (BookingView, error)
}
```

`types_gen.go` has `Seats` (only `NewSeats` makes one, so a `Seats` always keeps
its rules), `BookingID`, `Status`, `BookingView` and `APIError` (`ErrSoldOut`, ...).

## 6. Implement it

Write an implementation of `Handler` that keeps everything in memory, and run
the generated tests on it. `tickets/memory.go`:

```go
package tickets

import (
	"context"
	"sync"
)

// Memory keeps the bookings in memory.
type Memory struct {
	mu       sync.Mutex
	free     uint32
	bookings []BookingView
}

func NewMemory(c Capacity) *Memory { return &Memory{free: c.Val()} }

func (m *Memory) Book(_ context.Context, seats Seats) (BookingID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if seats.Val() > m.free {
		return 0, ErrSoldOut
	}
	m.free -= seats.Val()
	id := BookingID(len(m.bookings))
	m.bookings = append(m.bookings, BookingView{ID: id, Seats: seats, Status: StatusBooked})
	return id, nil
}

func (m *Memory) Cancel(_ context.Context, id BookingID) error {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.bookings) {
		return ErrNotFound
	}
	b := &m.bookings[id]
	if b.Status == StatusCancelled {
		return nil
	}
	b.Status = StatusCancelled
	m.free += b.Seats.Val()
	return nil
}

func (m *Memory) Get(_ context.Context, id BookingID) (BookingView, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	if int(id) >= len(m.bookings) {
		return BookingView{}, ErrNotFound
	}
	return m.bookings[id], nil
}
```

The generated tests call `newTestHandler` to get a fresh implementation for each
case. It is given the case (`*lgs.Case`: a clock, a random source and a
temporary directory, for implementations that need them; not this one). Define
it in `tickets/handler_test.go`:

```go
package tickets

import "github.com/kitagry/lean-go-spec/go/lgs"

func newTestHandler(_ *lgs.Case, c Capacity) Handler { return NewMemory(c) }
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.186s
```

## 7. Catch a bug

Put a bug in on purpose, to see the tests catch it. Make `Book` refuse a
booking that takes exactly the free seats:

```go
	if seats.Val() >= m.free {
```

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.08s)
    spec_gen_test.go:24: [rapid] failed after 2 tests: map[$tag:book seats:2]: model answered 0, handler answered "soldOut"
        ...
    model.go:146: [rapid] draw config.val: 0x2
    spec_gen_test.go:62: [rapid] draw action: "book"
    spec_gen_test.go:73: [rapid] draw seats.val: 0x2
```

The counterexample is shrunk: a capacity of 2 and one booking of 2 seats.
`TestHTTP` finds it too, through the HTTP layer. Put `>` back before going on.

## 8. Serve it over HTTP

The generated `NewHTTPHandler` wraps a `Handler` as an HTTP server. Start one
and try it with `curl`:

```go
capacity, err := tickets.NewCapacity(10)
if err != nil {
	panic(err)
}
log.Fatal(http.ListenAndServe("127.0.0.1:8080", tickets.NewHTTPHandler(tickets.NewMemory(capacity))))
```

```
$ curl -s -X POST localhost:8080/book -d '{"seats":2}'
{"ok":0}
$ curl -s -X POST localhost:8080/book -d '{"seats":9}'
{"error":"invalidInput"}
$ curl -s -X POST localhost:8080/book -d '{"seat":2}'
{"protocolError":"json: cannot unmarshal JSON object into Go tickets.bookRequest: bookRequest: unknown key \"seat\""}
$ curl -s -X POST localhost:8080/book -d '{"seats":4}'
{"ok":1}
$ curl -s -X POST localhost:8080/book -d '{"seats":4}'
{"ok":2}
$ curl -s -i -X POST localhost:8080/book -d '{"seats":4}' | head -1
HTTP/1.1 422 Unprocessable Entity
```

Each operation is `POST /<operation>` with its arguments as a JSON object; the
statuses are in the [reference](reference.md#http).

## 9. Leave a choice to the implementation

A lucky draw: `draw` picks a winner among the bookings, and the spec does not
say which. Any booked booking may win, so the implementation may pick at
random, and the tests cannot compare its answer with one expected answer. The
spec lists the answers it allows instead, and the tests check the
implementation's answer against them.

Update `tickets/Tickets.lean`: add the winners (`winners`) to `State`, the
operation `draw` to `Op` and `Op.Resp`, and `drawable`, the bookings a draw may
pick:

```lean
structure State where
  capacity : Capacity
  free : Nat
  bookings : Table Booking
  winners : List (Ref Booking)
```

```lean
  | get (id : Ref Booking)
  /-- Draw a winner among the bookings: the implementation picks which. -/
  | draw
  deriving Api

abbrev Op.Resp : Op → Type
  | .book _ => Ref Booking
  | .cancel _ => Unit
  | .get _ => BookingView
  | .draw => Ref Booking

/-- The bookings a draw may pick. -/
def drawable (s : State) : List (Ref Booking) :=
  (List.range s.bookings.size).map (⟨·⟩) |>.filter fun id =>
    (s.bookings.find id).any (·.status = .booked)
```

Add a case to `step`: it still gives one answer (the first drawable booking).
Then `stepWith` gives every answer the spec allows. Given the `Choice` `some id`,
`id` wins; given the `Choice` `none`, `draw` answers `notFound` when there is no
booking to draw. For a `Choice` the spec does not allow, `stepWith` itself
returns `none`.

```lean
  | .draw => do
    let id ← (drawable s).head?.orThrow .notFound
    return ({ s with winners := id :: s.winners }, id)

/-- `draw` chooses a booking (`none` when there is none to choose); the other
operations choose nothing. -/
abbrev Op.Choice : Op → Type
  | .draw => Option (Ref Booking)
  | _ => Unit

/-- The answers the spec allows: `draw` may answer any drawable booking. -/
def stepWith (s : State) : (op : Op) → op.Choice → Option (Except ApiError (State × op.Resp))
  | .draw, some id =>
    if id ∈ drawable s then some (.ok ({ s with winners := id :: s.winners }, id)) else none
  | .draw, none => if drawable s = [] then some (.error .notFound) else none
  | .book seats, () => some (step s (.book seats))
  | .cancel id, () => some (step s (.cancel id))
  | .get id, () => some (step s (.get id))
```

Add the invariant `winOnce` and update `service`:

```lean
/-- No booking wins twice. -/
def winOnce (s : State) : Bool := s.winners.Nodup

@[api_service]
def service : Service where
  name := "tickets"
  Config := Capacity
  State := State
  init c := ⟨c, c.val, .empty, []⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  Choice := Op.Choice
  stepWith := some stepWith
  candidates s
    | .draw => none :: (drawable s).map some
    | .book _ => [()]
    | .cancel _ => [()]
    | .get _ => [()]
  reveal
    | .draw, id => some (some id)
    | _, _ => none
  invariants := [inv "seatsAddUp" seatsAddUp, inv "winOnce" winOnce]
```

- `candidates` lists the choices to try in a state. The tests check an answer by
  trying them.
- `reveal` reads the choice back from an answer: the winner is the answer.

The hunt now draws each operation's `Choice` too, not only the operations:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: winOnce breaks after 4 operation(s)
  config: 18
  book seats=1 [choice null]
  book seats=1 [choice null]
  draw [choice 0]
  draw [choice 0]
```

A booking can win twice. Fix `drawable`: a booking that has won is not drawn
again.

```lean
    (s.bookings.find id).any (·.status = .booked) && !s.winners.contains id
```

The tests will check an implementation's answer with `candidates` and `reveal`.
`#check_spec` tells whether that check is proved to agree with the spec
(`stepWith`). Add `#check_spec Tickets.service` to `tickets/Tickets/Hunt.lean`:

```
$ lake build Tickets.Hunt
info: tickets/Tickets/Hunt.lean:5:0: no invariant broke in 1000 scenarios
info: tickets/Tickets/Hunt.lean:6:0: Tickets.service: checked by the library (reveal, then the candidates); not proved to agree with the spec
```

The library's check accepts exactly the answers `stepWith` allows once the
candidates cover every allowed outcome. A theorem marked `@[check_iff]` proves
it (`Service.checkBuiltin_iff` does most of the work); the proof is optional, and
the codegen warns while there is none.

```
$ go generate ./...
lean-go-spec: warning: the check of Tickets.service is not proved to agree with its spec (no @[check_iff] theorem; see #check_spec)
wrote tickets/types_gen.go
...
```

The `Handler` gets `Draw(ctx context.Context) (BookingID, error)`. Implement it
at random in `tickets/memory.go`. Import `math/rand/v2`, add the winners to
`Memory`, and make the map in `NewMemory` (writing to a nil map panics):

```go
type Memory struct {
	mu       sync.Mutex
	free     uint32
	bookings []BookingView
	won      map[BookingID]bool
}

func NewMemory(c Capacity) *Memory {
	return &Memory{free: c.Val(), won: map[BookingID]bool{}}
}
```

Then `Draw`:

```go
// Draw picks a winner at random among the booked bookings that have not won.
func (m *Memory) Draw(context.Context) (BookingID, error) {
	m.mu.Lock()
	defer m.mu.Unlock()
	var drawable []BookingID
	for _, b := range m.bookings {
		if b.Status == StatusBooked && !m.won[b.ID] {
			drawable = append(drawable, b.ID)
		}
	}
	if len(drawable) == 0 {
		return 0, ErrNotFound
	}
	id := drawable[rand.IntN(len(drawable))]
	m.won[id] = true
	return id, nil
}
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.166s
```

The tests send each answer to the reference model, which checks it against the
spec and moves to the state it leads to. Forget `!m.won[b.ID]`, and a booking
wins twice:

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.15s)
    spec_gen_test.go:24: [rapid] failed after 0 tests: map[$tag:draw]: the spec does not allow the handler's answer {"ok":0}: no answer the spec allows; it allows [{"error":"notFound"}]
        ...
    model.go:146: [rapid] draw config.val: 0x1
    spec_gen_test.go:70: [rapid] draw action: "book"
    spec_gen_test.go:81: [rapid] draw seats.val: 0x1
    spec_gen_test.go:70: [rapid] draw action: "draw"
    spec_gen_test.go:70: [rapid] draw action: "draw"
```

## 10. Test a server that has its own routes

A service may already have an HTTP API of its own, with routes, statuses and ids
unlike `NewHTTPHandler`'s. Declare its routes next to the spec, and the tests
drive the real server through them. In `tickets/Tickets.lean`, before
`end Tickets`:

```lean
/-- The same API as a REST service of its own: ids from 1, a booking answered
with 201, and its own status for each error. -/
@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "book", path := "/bookings", ok := 201 },
    { op := "cancel", method := .delete, path := "/bookings/{id}" },
    { op := "get", method := .get, path := "/bookings/{id}" },
    { op := "draw", path := "/draws" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("soldOut", 409)]
  idBase := 1
  lenient := true
  alsoHandler := true
```

`{id}` in a path is the argument `id`; the other arguments are the JSON body.
`idBase := 1` says the server's ids count from 1, and `lenient := true` that it
ignores keys it does not know. With routes, the tests drive the server only;
`alsoHandler := true` keeps `TestSpec` and `TestHTTP` on `newTestHandler` too,
as this tutorial has one.

`tickets/server.go` is such a server:

```go
package tickets

import (
	"encoding/json/v2"
	"errors"
	"net/http"
	"strconv"
)

// NewServer serves h as a REST API: ids count from 1, a booking is answered
// with 201, and each error has a status of its own.
func NewServer(h Handler) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /bookings", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Seats uint32 `json:"seats"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		seats, err := NewSeats(req.Seats)
		if err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		id, err := h.Book(r.Context(), seats)
		if err != nil {
			writeError(w, err)
			return
		}
		w.WriteHeader(http.StatusCreated)
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	mux.HandleFunc("DELETE /bookings/{id}", func(w http.ResponseWriter, r *http.Request) {
		if id, ok := pathID(w, r); ok {
			if err := h.Cancel(r.Context(), id); err != nil {
				writeError(w, err)
			}
		}
	})
	mux.HandleFunc("GET /bookings/{id}", func(w http.ResponseWriter, r *http.Request) {
		if id, ok := pathID(w, r); ok {
			b, err := h.Get(r.Context(), id)
			if err != nil {
				writeError(w, err)
				return
			}
			_ = json.MarshalWrite(w, map[string]any{"id": uint64(b.ID) + 1, "seats": b.Seats.Val(), "status": b.Status})
		}
	})
	mux.HandleFunc("POST /draws", func(w http.ResponseWriter, r *http.Request) {
		id, err := h.Draw(r.Context())
		if err != nil {
			writeError(w, err)
			return
		}
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	return mux
}

func pathID(w http.ResponseWriter, r *http.Request) (BookingID, bool) {
	n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
	if err != nil || n == 0 {
		http.Error(w, "no such booking", http.StatusNotFound)
		return 0, false
	}
	return BookingID(n - 1), true
}

func writeError(w http.ResponseWriter, err error) {
	status := http.StatusInternalServerError
	switch {
	case errors.Is(err, ErrNotFound):
		status = http.StatusNotFound
	case errors.Is(err, ErrSoldOut):
		status = http.StatusConflict
	case errors.Is(err, ErrInvalidInput):
		status = http.StatusBadRequest
	}
	http.Error(w, err.Error(), status)
}
```

`tickets/server_test.go` starts a fresh one for each case, and returns its URL
(and the headers its requests need, such as credentials; none here):

```go
package tickets

import (
	"net/http/httptest"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestServer(t *lgs.Case, c Capacity) lgs.Server {
	srv := httptest.NewServer(NewServer(NewMemory(c)))
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL}
}
```

```
$ go generate ./...
...
wrote tickets/http_client_gen_test.go
wrote tickets/server_gen_test.go
$ go test -v -run 'TestServer' ./tickets/
--- PASS: TestServer (0.35s)
--- PASS: TestServerRequests (0.41s)
ok  	example.com/tickets/tickets	0.761s
```

`TestServer` runs `TestSpec`'s operations through the routes. `TestServerRequests`
sends requests, some broken on purpose, and checks the server answers 400
exactly when the model rejects the request.

Now forget the `ErrSoldOut` case in `writeError`, a bug `TestSpec` cannot see:

```
$ go test -run 'TestServer$' ./tickets/
--- FAIL: TestServer (1.00s)
    server_gen_test.go:25: [rapid] failed after 0 tests: handler returned an error outside the spec: POST /bookings: unexpected status 500: soldOut
        ...
    model.go:146: [rapid] draw config.val: 0x0
    server_gen_test.go:72: [rapid] draw action: "book"
    spec_gen_test.go:81: [rapid] draw seats.val: 0x1
```

`go test -run TestServer ./tickets/ -args -base-url=http://host:port` drives a
server that is already running, in any language, with `-header 'Authorization:
Bearer $TOKEN'` for its credentials; the routes then need a `reset` path (see
the [reference](reference.md#an-existing-http-api)).

## Next

- A service that calls other services: `examples/shop` (reservations calling a
  payment service) and `examples/store` (orders calling stock and payments).
  The [reference](reference.md#systems) explains `CallingService` and `System`.
- A spec whose answers cannot be listed: `examples/search` (a search API that
  may rank its hits in any order) checks an answer by hand (`checkWith`) and
  proves the check agrees with the spec, after
  https://www.m3tech.blog/entry/lean-api-verification.
- [Testing an existing service](existing-service.md): a running API, its
  database, credentials and CI.
- The [reference](reference.md) has the DSL rules and the codegen's options.
