# lean-go-spec

Write the spec of an API in Lean. lean-go-spec searches the spec for holes, then
generates Go types, a handler interface and tests that check your Go
implementation against the spec.

**Status: proof of concept.** See [Status and limitations](#status-and-limitations).

## The problem

An order service calls a payment service. When a charge times out, the order
service sends it again. If the retry uses a new idempotency key and the first
charge had gone through after all, the customer pays twice.

That bug is not in any line of Go. It is a **hole in the spec**: rules that each
look reasonable but together let a bad state happen. Unit tests rarely find it,
because they only try the cases their author thought of. Once the spec is right,
a second problem remains: the Go implementation can **drift from the spec**.

lean-go-spec targets both:

- **Holes in the spec.** You write the spec as a small Lean program. A *hunt*
  runs thousands of random scenarios through it (including lost, delayed and
  duplicated messages between services) and reports the shortest one that breaks
  an invariant.
- **Drift from the spec.** The same spec, compiled into a command (the
  *reference model*), is the expected answer in generated Go tests. The tests
  send the same random operations to your implementation and to the model, and
  compare every answer.

Both are random testing, not proof: they find what the invariants you write can
see, in the scenarios they try.

## How it works

```mermaid
flowchart LR
  spec["spec.lean<br/>(you write)"]
  hunt["#hunt<br/>random scenarios"]
  cex["counterexample:<br/>shortest operations<br/>that break an invariant"]
  gen["lake exe lean-go-spec gen"]
  gocode["Go: types, Handler interface,<br/>HTTP layer, tests"]
  impl["your Handler<br/>(you write)"]
  model["reference model<br/>(the spec as a command)"]
  spec --> hunt --> cex
  spec --> gen --> gocode
  spec --> model
  gocode -- "go test drives both<br/>with the same operations" --> impl
  gocode -- "JSON over stdin/stdout" --> model
```

| You write | You get |
|---|---|
| The spec in Lean: types and their rules, operations as a step function, invariants | A hunt for holes in the spec, with shrunk counterexamples |
| Your Go implementation of the generated `Handler` interface | Go types whose constructors check the rules (`NewSeats`), the `Handler` interface, an HTTP layer |
| One function in a `_test.go` file that hands your implementation to the tests: `func newTestHandler(t *lgs.Case, config Capacity) Handler` | A [rapid](https://github.com/flyingmutant/rapid) test that compares your implementation with the reference model, operation by operation; a test that sends broken requests to the HTTP layer and the model |
| For a service that calls others: in the Lean spec, which requests each operation sends and what each reply does | Tests that run your service against the other services' specs as mocks, with faults on every call (lost requests and replies, delays, duplicates), checking invariants over all of them |

Terms used below:

- **spec**: a Lean file describing the API: the data, the operations, the invariants.
- **entity**: a type with rules, such as "seats is between 1 and 10". In Go only
  its constructor makes a value, so a value always keeps its rules.
- **invariant**: a property that must hold after every operation, such as "the
  confirmed seats do not exceed the capacity". You name each one in the spec
  (`I1 seatsWithinCapacity`, `J1 atMostOneCharge`); the outputs below use those names.
- **hole**: a way for a sequence of operations allowed by the spec to break an invariant.
- **hunt**: the search for holes by random scenarios.
- **config**: the value a fresh service starts with (a capacity, the initial
  stock); the hunt and the tests draw it.
- **reference model**: the spec compiled into a command that answers operations
  in JSON. The Go tests use it as the expected answer, and as a mock of a
  service that another service calls.

## Why Lean

- **The spec runs.** A Lean spec is a program, so the same definition is
  searched for holes, used to generate the Go code, and run as the expected
  answer in the tests. There is one spec, not three copies that drift apart.
- **Rules are part of the types.** `1 ≤ val ∧ val ≤ 10` is a field of the
  `Seats` type; the codegen turns it into the checks of `NewSeats`.
- **Proofs are there if you want them.** When random scenarios are not enough,
  the same spec can be proved correct with ordinary Lean. Nothing here requires
  it.
- **A small part of Lean is enough.** A spec is structures, inductive types (enums
  whose cases can carry values) and functions with a few marks; no tactics or
  proofs. It still reads as Lean: the step function below uses Lean's `do`
  notation for errors, explained under [A taste](#a-taste). The
[tutorial](docs/tutorial.md) builds a spec from an empty file.

## A taste

A reservation service, from [`examples/reservation`](examples/reservation/Reservation.lean)
(helpers such as `find`, `update` and `confirmedSeats` are left out). Reading the
Lean as a Go programmer:

- `Except ApiError T` is a value or an error, like Go's `(T, error)`; inside `do`,
  `let r ← find s id` is "call `find`, return early if it failed".
- `.soldOut` is the `soldOut` case of the type expected there (here `ApiError`).
- `{ r with status := .confirmed }` is a copy of `r` with one field changed.
- `op.Resp` is the result type of the operation `op`, given per operation
  (`create` returns the new id, `confirm` returns nothing).
- `payments` is a counter only the spec keeps, so invariants can talk about
  money; it never reaches Go.

```lean
/-- Seats of one reservation. -/
structure Seats where
  val : Nat
  hpos : 1 ≤ val            -- a rule: Go's NewSeats checks it
  hmax : val ≤ maxSeats
  deriving Api              -- "generate the Go type and its JSON form"

inductive Op where          -- the operations of the API
  | create (seats : Seats)
  | confirm (id : Ref Reservation)   -- Ref: the id of an existing reservation
  | cancel (id : Ref Reservation)
  | refund (id : Ref Reservation)
  | get (id : Ref Reservation)
  deriving Api

-- The step function says what each operation does to the state.
def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .confirm id => do
    let r ← find s id
    match r.status with
    | .pending =>
      if confirmedSeats s + r.seats.val ≤ s.capacity.val then
        return (update s id { r with status := .confirmed, payments := r.payments + 1 }, ())
      else throw .soldOut
    | _ => throw .invalidTransition
  -- ...

-- An invariant.
def seatsWithinCapacity (s : State) : Bool := confirmedSeats s ≤ s.capacity.val
```

The generated Go (excerpt):

```go
func NewSeats(val uint32) (Seats, error) // fails with *ValidationError naming the rule

type Handler interface {
	// Hold seats. Nothing is paid yet.
	Create(ctx context.Context, seats Seats) (ReservationID, error)
	// Pay for a pending reservation, if the seats still fit in the capacity.
	Confirm(ctx context.Context, id ReservationID) error
	Cancel(ctx context.Context, id ReservationID) error
	Refund(ctx context.Context, id ReservationID) error
	Get(ctx context.Context, id ReservationID) (ReservationView, error)
}
```

A hunt on a version of the spec with a hole (a refunded reservation may be
confirmed again "since its seats were already held once"). `config` is the
capacity the scenario started with:

```
I1 seatsWithinCapacity breaks after 6 operation(s)
  config: 14
  create seats=9
  create seats=6
  confirm id=1
  refund id=1
  confirm id=0
  confirm id=1
```

A Go implementation with a bug (a confirm that fills the capacity exactly is
refused), caught by the generated test against the reference model:

```
--- FAIL: TestSpec (0.30s)
    spec_gen_test.go:24: [rapid] failed after 2 tests: map[$tag:confirm id:0]: model answered null, handler answered "soldOut"
    ...
    model.go:141: [rapid] draw config.val: 0x1
    spec_gen_test.go:32: [rapid] draw action: "create"
    spec_gen_test.go:81: [rapid] draw seats.val: 0x1
    spec_gen_test.go:32: [rapid] draw action: "confirm"
```

The failing case is shrunk: a capacity of 1, one reservation of 1 seat, confirm
it. `model answered null` means the spec says the confirm succeeds (it returns
nothing); the handler answered the error `soldOut`. `spec_gen_test.go` is one of
the generated files in your package; `model.go` is in the library.

## Quickstart

This runs the bundled examples: the double charge from [The problem](#the-problem),
found in the spec and in a Go implementation. You need git, curl and
[Go](https://go.dev/dl/) 1.27. The first `lake build` downloads Lean and
[Plausible](https://github.com/leanprover-community/plausible) and builds the
library and the examples (under a minute on a fast connection, more on a slow one).

**1. Install elan**, Lean's version manager (it installs the Lean version a
project asks for):

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

**2. Get the code and build the examples:**

```sh
git clone https://github.com/kitagry/lean-go-spec
cd lean-go-spec/examples
lake build
```

The last line is `Build completed successfully (137 jobs).`

**3. Hunt for holes in the shop spec.** [`shop`](examples/shop) is a
reservation service that calls a payment service.
[`Shop/Demo.lean`](examples/shop/Shop/Demo.lean) holds two `#hunt` commands
(a hunt is a Lean command that runs when Lean checks the file): one with a hole
open (a timed-out charge is resent with a new idempotency key), one on the fixed
spec.

```sh
lake env lean shop/Shop/Demo.lean
```

```
J1 atMostOneCharge breaks after 5 operation(s)
  config: [null,[null,null]]
  create amount=16
  confirm id=0
  timeout call=0
  deliver call=1 dir="req"
  deliver call=0 dir="req"

no invariant broke in 1000 scenarios
```

Read the counterexample as: create a reservation for 16; confirm it, which sends
charge call 0; `timeout call=0`: the reservation service stops waiting for call 0
and, as the spec with the hole says, sends the charge again as call 1 with a new
key; the network delivers call 1, then the late call 0. Two charges for one
reservation break invariant J1. (`config` lists each service's config; `null`
means none, and neither service has one.)

**4. Test the Go implementation of the shop against the specs:**

```sh
go test ./shop/
```

```
ok  	github.com/kitagry/lean-go-spec/examples/shop	0.403s
```

(The time varies.) The test runs the reservation service against the payment
service's reference model, with a fault picked on every call, and checks the
invariants after every operation. The Go tests start the reference models that
`lake build` built, so running them needs the Lean toolchain too (in CI as well).

The generated Go files are committed. `go generate ./...` reruns the codegen
(`lake exe lean-go-spec gen`, called from each example's `gen.go`) after a spec
changes.

**5. Plant the double-charge bug in the Go implementation and test again:**

```sh
RESERVATION_BUG=newKeyPerRetry go test ./shop/ -run TestSystem -rapid.seed=1
```

```
--- FAIL: TestSystem (0.22s)
    system_gen_test.go:28: [rapid] failed after 3 tests: invariants broken: [J1 atMostOneCharge]
        observed: {"reservations":[{"id":0,"amount":1,"status":"confirmed"}],"ledger":[{"key":{"res":0,"attempt":0},"amount":1,"status":"charged"},{"key":{"res":0,"attempt":1},"amount":1,"status":"charged"}]}
        ...
    system_gen_test.go:51: [rapid] draw action: "create"
    ...
    system_gen_test.go:51: [rapid] draw action: "confirm"
    refs.go:76: [rapid] draw id: 0x0
    fault.go:51: [rapid] draw fault: "lostAfterApply"
    fault.go:51: [rapid] draw fault: "none"
    ...
FAIL
```

The first charge went through but its reply was lost (`lostAfterApply`); the
retry used a new key (`attempt: 1`) and charged again. (rapid also prints lines
the README leaves out, among them how to reproduce the case with a seed of its own.) `-rapid.seed=1` makes
the run repeatable; without it rapid picks a seed and finds the bug too. rapid
saves the failing case under `shop/testdata/rapid/` and replays it first next
time, so a second run says `failed after 0 tests`.

To build a service of your own from an empty directory, follow the
[tutorial](docs/tutorial.md).

## Compared to

| Tool | What it does | Difference |
|---|---|---|
| TLA+, Quint | Model checking of designs | Find holes in a design, but generate no code and no tests for the implementation. lean-go-spec's hunt is random, not exhaustive |
| rapid (or other property-based testing) alone | Random tests of Go code | You write the model and the generators by hand, and nothing checks the model itself. Here both come from the spec, and the spec is hunted for holes against the invariants you write |
| Pact | Contract tests from recorded examples | Checks the examples you recorded. Here the other service's whole spec is the mock, which needs that spec written in Lean too |
| OpenAPI code generators | Types and servers from a schema | The shape of requests only. Here the behavior is specified and tested too |
| Dafny, Gobra | Verify the code itself | Prove the implementation correct, with more effort. Here the implementation is tested against the spec, not proved |

The approach (a spec in Lean, the implementation in another language, and
differential tests between them) follows [AWS Cedar](https://github.com/cedar-policy/cedar-spec).

## Status and limitations

A proof of concept: the DSL and the generated code may change, and no real
service uses it yet. It is pinned to Lean v4.36.0 and Go 1.27.

Checked so far, on the bundled examples (five services, two of them systems of
services that call each other):

- 10 holes planted in the specs: the hunt finds each one in all 50 seeds it
  was run with, at 1000 scenarios per seed. The fixed specs break no invariant
  (1000 scenarios per seed; 10000 for the stock service and the two systems).
- 16 bugs planted in the Go implementations: the generated tests find each one
  in all 20 seeds tried (100 cases per seed; 1000 for the two systems).

Not supported:

- Asynchronous calls between services (queues). Calls are request and reply.
- Models of a database or of concurrency. The state is a Lean value (time is
  part of it: [reference](docs/reference.md#time)).
- A generated HTTP layer (`NewHTTPHandler`) with routes other than
  `POST /<operation>`. A server with routes of its own is tested through them
  ([Testing an existing service](docs/existing-service.md)).
- Restarting a service in the Go tests (the hunt in Lean does restart it).
- JSON objects with a key twice (Lean keeps the last one, Go rejects them).

## Learn more

- [Tutorial](docs/tutorial.md): a service from an empty directory
  ([日本語版](docs/ja/tutorial.md)).
- [Testing an existing service](docs/existing-service.md): a running API, its
  database, credentials and CI.
- [Reference](docs/reference.md): the DSL rules, the types in Go, JSON, the hunt,
  the codegen, systems of services, HTTP.
- [Contributing](CONTRIBUTING.md): the repository layout, building and testing.
- [docs/notes-ja](docs/notes-ja/): the development notes (Japanese).

## License

MIT. See [LICENSE](LICENSE).
