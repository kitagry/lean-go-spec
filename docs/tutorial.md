# Tutorial: a booking service

This builds a small service from an empty directory: its spec in Lean, a hunt
for holes in the spec, the generated Go code, and an implementation the
generated tests check. It takes about fifteen minutes.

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

(With a local clone, `path = "../lean-go-spec/lean"` in place of `git`, `subDir`
and `rev`.)

## 2. The spec

`tickets/Tickets.lean`. A venue has a capacity (the config a fresh service
starts with); a booking takes 1 to 4 seats; a booking can be cancelled. The
invariant: the free seats and the booked ones add up to the capacity.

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
  is an *entity*: its rules become checks in Go (`NewSeats`) and in the JSON
  decoding of both sides.
- `Table Booking` holds the rows; `Ref Booking` points at one. Ids are positions,
  numbered from 0.
- `Op.Resp` gives each operation its result type. `Unit` becomes a Go method that
  returns only an `error`.
- The error type needs an `invalidInput` constructor: it is the answer to an
  argument that breaks an entity's rule.
- `@[api_service]` marks the service for the codegen. The state never reaches Go.

## 3. Hunt for holes

`tickets/Tickets/Hunt.lean`:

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

Cancelling twice gives the seats back twice. Fix the spec: a cancelled booking
stays as it is.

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

`tickets/Tickets/Main.lean` serves the spec over stdin/stdout. The generated Go
tests start it and send it the same operations as your implementation.

```lean
import Tickets
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Tickets.service (spec_hash% Tickets)
```

`spec_hash%` records which version of the spec the command was built from; the
generated tests stop with "run `go generate`" when the two differ.

## 5. Generate the Go code

`go.mod`:

```
module example.com/tickets

go 1.27.3
```

`go mod tidy`, after generating, adds the library the generated tests use
(`github.com/kitagry/lean-go-spec/go`) and rapid. (With a local clone, add
`require github.com/kitagry/lean-go-spec/go v0.0.0` and
`replace github.com/kitagry/lean-go-spec/go => ../lean-go-spec/go`.)

`tickets/gen.go`:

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

`tickets/memory.go`:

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

`tickets/handler_test.go` hands it to the generated tests:

```go
package tickets

func newTestHandler(c Capacity) Handler { return NewMemory(c) }
```

```
$ go test ./...
ok  	example.com/tickets/tickets	0.162s
```

## 7. Catch a bug

Make `Book` refuse a booking that takes exactly the free seats:

```go
	if seats.Val() >= m.free {
```

```
$ go test -run TestSpec ./tickets/
--- FAIL: TestSpec (0.02s)
    spec_gen_test.go:24: [rapid] failed after 0 tests: map[$tag:book seats:2]: model answered 0, handler answered "soldOut"
        ...
    model.go:141: [rapid] draw config.val: 0x2
    spec_gen_test.go:32: [rapid] draw action: "book"
    spec_gen_test.go:71: [rapid] draw seats.val: 0x2
```

The counterexample is shrunk: a capacity of 2 and one booking of 2 seats.
`TestHTTP` finds it too, through the HTTP layer.

## 8. Serve it over HTTP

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

## Next

- A service that calls other services: `examples/shop` (reservations calling a
  payment service) and `examples/store` (orders calling stock and payments).
  The [reference](reference.md#systems) explains `CallingService` and `System`.
- The [reference](reference.md) has the DSL rules and the codegen's options.
