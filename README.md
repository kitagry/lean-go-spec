# lean-go-spec

Write the spec of an API in Lean, hunt for holes in the spec, and generate the
Go types, the handler interface and the tests that hold a Go implementation to
the spec.

**Status: proof of concept.** The DSL and the generated code may change. It is
pinned to Lean v4.36.0 and Go 1.27.

## What it does

You write the spec in plain Lean, with a few marks: the entities and their
rules, the state, the operations as a step function, and the invariants.

```lean
structure Seats where
  val : Nat
  pos : 1 ≤ val
  max : val ≤ 4
  deriving Api

inductive Op where
  | book (seats : Seats)
  | cancel (id : Ref Booking)
  | get (id : Ref Booking)
  deriving Api
```

From the spec:

- **Hunt for holes in the spec** (Lean, `#hunt`). Random scenarios run through
  the spec and every invariant is checked after every step. The generators
  come from the spec (entity bounds, references to rows that exist), so they
  reach deep holes that type-driven generators miss. A counterexample is
  shrunk to the shortest sequence:

  ```
  seatsAddUp breaks after 3 operation(s)
    config: 13
    book seats=1
    cancel id=0
    cancel id=0
  ```

- **Generate Go** (`lake exe lean-go-spec gen`): the types, with constructors
  that check the entity rules (`NewSeats`); a `Handler` interface, one method
  per operation; an HTTP layer (`NewHTTPHandler`) that reads JSON as the spec
  does.
- **Test the Go implementation against the spec**: a generated
  [rapid](https://github.com/flyingmutant/rapid) test drives your `Handler` and
  the spec (run as a reference model) with the same operations and compares
  every answer. Another sends broken requests to the HTTP layer and the model.
- **Compose services**: a service that calls others is tested against the
  callees' specs (as mocks that behave as the spec says), with faults on every
  call (lost requests, lost replies, delays, duplicates), and the invariants of
  the whole system are checked on what the tests can observe. The same system
  is hunted for distributed holes in Lean (double charges, compensation that
  runs twice).
- Proofs are optional: the spec is plain Lean, so the invariants can be proved
  with ordinary Lean when the hunt is not enough.

## Getting started

Read the [tutorial](docs/tutorial.md): it builds a small booking service from
an empty directory, finds a hole in its spec, generates the Go code and
catches a bug in the Go implementation.

The [reference](docs/reference.md) has the DSL rules, how Lean types become Go
types, the JSON form, the HTTP layer and the codegen's options.

## Repository layout

| Path | What |
|---|---|
| `lean/` | The Lean library `LeanGoSpec` (the DSL, the hole hunt, the reference model CLI) and the codegen (`lean-go-spec`), a lake package |
| `go/lgs/` | The Go library the generated tests use (model processes, faults, generators) |
| `examples/` | Specs with their Go implementations and planted bugs: a reservation service, a payment service, a stock service, and two systems (`shop`: reservations calling payments; `store`: orders calling stock and payments) |
| `docs/` | The tutorial and the reference. `docs/notes-ja/` keeps the development notes (Japanese) |

## Building and testing

```sh
(cd lean && lake build)               # the library and its checks
(cd examples && lake build)           # the examples and their checks
(cd examples && go generate ./... && go test ./...)
(cd go && go test ./...)
```

`scripts/ci.sh` runs all of it, as CI does.

## Dependencies

- Lean 4 (v4.36.0) and [Plausible](https://github.com/leanprover-community/plausible) (Apache-2.0)
- Go 1.27, [rapid](https://github.com/flyingmutant/rapid) (MPL-2.0), [go-cmp](https://github.com/google/go-cmp) (BSD-3-Clause)

## License

MIT. See [LICENSE](LICENSE).
