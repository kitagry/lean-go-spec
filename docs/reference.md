# Reference

The DSL, the hole hunt, the reference model, the codegen and the generated Go
code. The [tutorial](tutorial.md) walks through a first service.

- [A service](#a-service)
- [Rules](#rules)
- [Types in Go](#types-in-go)
- [JSON](#json)
- [The hole hunt](#the-hole-hunt)
- [The reference model](#the-reference-model)
- [The codegen](#the-codegen)
- [Systems](#systems)
- [HTTP](#http)
- [Values the server makes](#values-the-server-makes)
- [An existing HTTP API](#an-existing-http-api)
- [Limitations](#limitations)
- [Renaming](#renaming)

## A service

A `Service` (in `LeanGoSpec.Core`) bundles a spec:

| Field | Meaning |
|---|---|
| `name` | The service's name: the Go names of its model (`<name>-model`) and of its client in a caller |
| `Config` | What a fresh service starts with. The tests draw it. `Unit` for none |
| `State` | The state. Never reaches Go |
| `Op`, `Resp : Op → Type` | The operations and the result type of each. A `Unit` result is a Go method that returns only an `error` |
| `Error` | The errors of the spec. Needs an `invalidInput` constructor |
| `init : Config → State`, `step : State → (op : Op) → Except Error (State × Resp op)` | The model. An error leaves the state unchanged |
| `invariants : List (Inv State)` | Checked by the hole hunt after every step; `inv "name" (fun s => ...)`. `inv ... (huntOnly := true)` is left to the hunt: the Go tests do not check it (a known behaviour the hunt should keep showing) |
| `tables` | The size of each `Table` field of the state. Derived; you do not write it |

Mark the service with `@[api_service]` for the codegen. Every type that `Config`,
`Op`, `Resp` and `Error` reach needs `deriving Api`; the codegen follows them,
so types they do not reach (the state, counters only the spec keeps) stay out of
Go.

A structure with `Prop` fields is an **entity**: its data fields are checked
against its rules when decoded, on both sides, and in Go only `New<Entity>`
makes one. A rule may use `≤ < = ≠ ∧ ∨ ¬`, number literals, constants defined
as numbers (they become Go constants), `String.length` and `List.length`; the
codegen rejects any other rule and names the field.

## Rules

1. **References.** An argument or a result that points at an existing row is a
   `Ref α`. The generators draw it from the rows that exist and one that does
   not. In Go it is `<α>ID` (a `uint32`).
2. **Tables.** Rows live in a `Table α` field of the state: `insert` appends and
   returns the `Ref`, `find`, `set`, `rows`. There is no delete: a removed row is
   a row in a final status. One `Table` per row type in a state.
3. **Arguments are entities.** An operation takes entities, references,
   structures and inductives with `deriving Api`, `String`, `Bool`, and `List` /
   `Option` / `Optional` of those. A raw `Nat` or `Int` is an error: give the number its range
   as an entity, or wrap a number without a range (an idempotency key's attempt)
   in a plain structure.
4. **Read operations.** A table that operations refer to should have an
   operation that reads a row (it takes the `Ref` and returns a view); the codegen
   warns otherwise. The tests can only see what read operations show.
5. **Ledgers.** Keep money (or stock) moving as rows of a `Table` that a read
   operation shows, not as counters. Then the invariants of a system can be
   stated on what the tests observe.
6. **Persistence.** A calling service's state survives a restart, unless its
   `restart : State → State` says otherwise.
7. **Messages have ids.** In a system, each request has a call id, and its reply
   the same one. Faults name messages by call id and direction.
8. **Send, then take the reply.** A service that calls others returns the
   requests it sends from its user operations, and takes each reply, or timeout,
   in a link per callee. See [Systems](#systems).
9. **Synchronous calls only**, for now (`Channel.rpc`). Queues would go there.

## Types in Go

| Lean | Go |
|---|---|
| `Nat` in an entity, with an upper bound below 2^32 | `uint32` |
| any other `Nat` | `uint64` |
| `Int` | `int64` |
| `String`, `Bool` | `string`, `bool` |
| `List α`, `Option α` | `[]T`, `*T` |
| `Optional α` | `Optional[T]` (`Val`, `Set`), generated in the package that uses it |
| `Ref α` | `<α>ID` (`uint32`) |
| `Echo` | `Echo` (a `string` type), generated in the package that uses it (a caller takes its callee's, if the callee has one) |
| entity | a struct with unexported fields, `New<T>(...) (T, error)`, a getter per field |
| inductive whose constructors take no arguments | a `string` type with a constant per constructor |
| other structure | a struct |
| the `Error` type | a `string` type that implements `error`; constants `Err<Constructor>` |

A rule broken in `New<T>` is a `*ValidationError` naming the field and the rule
as written in Lean (`hpos: 1 ≤ val`).

A rule is a comparison (`≤ < ≥ > = ≠`), `∧ ∨ ¬`, number literals, constants
that evaluate to a number, `String.length`, `List.length`, and two string
functions that mean the same in Go:

| Lean | Go |
|---|---|
| `Str.trim s` (spaces at either end dropped, Unicode's as Go's) | `strings.TrimSpace(s)` |
| `Str.NoneOf s ","` (none of the characters of a literal) | `!strings.ContainsAny(s, ",")` |

```lean
structure Tag where
  val : String
  notBlank : 1 ≤ (Str.trim val).length
  noComma : Str.NoneOf val ","
  deriving Api
```

## JSON

Both sides use the same form, made by `deriving Api` in Lean and by the codegen
in Go:

- an inductive whose constructors take no arguments: a string (`"pending"`)
- any other inductive (operations): an object tagged by `$tag`, with the
  arguments by name: `{"$tag":"charge","key":{"res":0,"attempt":0},"amount":3}`
- a structure: an object of its fields; an entity with one data field is that
  value (`3`)
- `Ref α`: a number; `Option`: `null` or the value; `List`: an array
- `Optional α`, as a field or an argument: the key left out, or the value

Decoding is strict, the same way on both sides: every key is required (but an
`Optional`'s), an unknown key is an error, `null` only stands for an `Option`
(an `Optional` is left out, never `null`), and a number is an
integer only if its decimal digits do not outnumber its exponent (`1e2` and
`1.5e1` are integers, `1.0` is not). A value Go cannot hold (a `Nat` past
`uint64`, an `Int` past `int64`, an id past `uint32`) breaks a rule. A decoding
error is *malformed* (shape) or a *broken rule* (invalid); the reference model
answers the first with a protocol error and the second with `invalidInput`.

## The hole hunt

```lean
import LeanGoSpec.Hunt

derive_hunt_gens My.service     -- generators for every type the config and operations reach
#hunt My.service                -- 1000 scenarios; prints the shrunk counterexample
```

`#hunt svc with gens` takes generators of your own, `#hunt svc cases n` runs
`n` scenarios in place of 1000; `hunt_gens% svc` gives the
derived ones as a value. In code, `huntSeed svc gens invariants cases seed`
returns the first violation, shrunk.

A scenario is a config and a list of operations, with lengths growing like
Plausible's. Values come from small domains: an entity's `Nat` from
`0..min(bound + 1, 20)` (one past the bound, so its rule is tested), and now and
then the bound itself when it is larger; a `String` from `"" "a" "あ" " " " a"
"a,b"` (few, so two are often equal, with the spaces a trim drops and a comma);
a list of 0 to 2 elements, and now and then as long as its length rule allows
or one more; a `Ref` into a table the config filled
with `n` rows mostly from those rows, otherwise from `0..3` and the rows the
operations make. Shrinking drops operations and renumbers the references after
a dropped one. `#hunt` fails, rather than reporting nothing, when no config
could be drawn.

A system: `system_gens% sys` (after `derive_hunt_gens` on the caller and every
callee), then `huntSeed sys.toService ...`. Its events are the caller's
operations and the network's: deliver, drop or duplicate a message in flight,
a timeout, a restart.

The Go tests draw alike: a string from `a`, `あ`, spaces (ASCII, a tab, U+3000)
and a comma; one time in three a string drawn before in the same case, so two
strings are often equal; mostly short, now and then up to its length bound and
one past it (past 20 runes, a short string repeated). A list whose length a rule
bounds (up to 20) is drawn at the bound and one past it now and then, with
elements that keep their own rules.

## The reference model

```lean
def main : IO UInt32 := LeanGoSpec.serve My.service (spec_hash% My)
```

JSON Lines on stdin and stdout:

| Request | Answer |
|---|---|
| `{"$hello":{}}` | `{"ok":{"specHash":"..."}}` |
| `{"$reset":<Config>}` | `{"ok":{"<row type>":<rows>,...}}`: the rows the config made |
| an operation | `{"ok":<Resp>}` or `{"error":"<Error>"}` |
| `{"$decode":<Op>}` | what the operation would answer to decoding (`{"ok":null}`, `invalidInput` or a protocol error), without running it |
| `{"$observe":<Op>,"out":{"ok":<Resp>}}` (or `"out":{"error":"<Error>"}`) | `{"ok":{"broken":[...]}}` when the spec allows the answer (the state moves to the one it leads to; the invariants it breaks), else `{"rejected":"..."}` |
| anything malformed | `{"protocolError":"..."}` |

`spec_hash% M` hashes the compiled modules of `M`'s lake package that `M`
imports. The generated tests embed the hash they were generated from and stop
when the model's differs (run `go generate`).

A system's model, `LeanGoSpec.serveSystem sys (spec_hash% M)`, answers
`{"$check":<Obs>}` with the names of the invariants `Obs` breaks.

## The codegen

```
lake exe lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>] [--model-exe <exe>]
lake exe lean-go-spec gen <Module> --out <dir> --go-package <pkg> --callee <name>=<dir> ...
```

Run it from the lake package of the spec. The first form generates a service
(`@[api_service]` in the module); the second the caller of the module's
`@[api_system]`, with one `--callee` per callee (its service name and the
directory of its generated Go package, whose last element is the package name).

| File | What |
|---|---|
| `types_gen.go` | The types, `New<Entity>`, the strict JSON decoding |
| `api_gen.go` | `Handler`, and `<Callee>Client` for each callee of a caller |
| `spec_gen_test.go` | `TestSpec`: your Handler and the reference model, operation by operation (with routes, only what the server tests share, unless `alsoHandler`) |
| `http_gen.go` | `NewHTTPHandler(h Handler) http.Handler` |
| `http_gen_test.go` | `TestHTTP`: the HTTP layer and the model, with broken requests (not with routes, unless `alsoHandler`) |
| `<pkg>test/model_gen.go` | The model as a `Handler`: a callee for a caller's tests |
| `<pkg>test/faults_gen.go` | `Faulty(h, net)`: a `Handler` that sends every call through faults |
| `system_gen_test.go` (caller) | `TestSystem`: the caller against the callees' models with faults; the system's invariants after every operation |
| `http_client_gen_test.go` (with `@[api_routes]`) | `newHTTPClient(baseURL) Handler`: the service through a server's own routes |
| `server_gen_test.go` (with `@[api_routes]`) | `TestServer` and `TestServerRequests`: a running server and the model; see [An existing HTTP API](#an-existing-http-api) |

You write the implementation and one function in a `_test.go` file:

```go
func newTestHandler(config Capacity) Handler                         // a service with a config
func newTestHandler() Handler                                       // without
func newTestHandler(inventory InventoryClient, payment PaymentClient) Handler  // a caller
```

The tests find a model in the lake package's `.lake/build/bin`, by its path
from the generated file; `<NAME>_MODEL` (the service name in capitals) points
them elsewhere. Without a built model (a CI job with Go only) the tests skip;
`LGS_REQUIRE_MODEL=1` makes them fail instead.

## Systems

A service that calls others is one `CallingService`:

```lean
abbrev Callees : List Sig := [Inventory.service.sig, Payment.service.sig]

def service : CallingService where
  name := "order"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  callees := Callees
  send := send          -- State → (op : Op) → Except ApiError (State × op.Resp × List (Out Callees))
  links := .cons ⟨onStock, onStockTimeout⟩ (.cons ⟨onPay, onPayTimeout⟩ .nil)
```

`Out Callees` is a request to one of the callees; make one with
`Out.to Payment.service (.charge key amount)`. Each link takes one callee's
replies, typed by that callee's API (`onReply : State → (op : Payment.Op) →
Except Payment.ApiError op.Resp → State × List (Out Callees)`), and its timeouts.
The service's `step` is `send` without the requests, so the two cannot disagree.

A `System` puts the caller with its callees and states invariants on what the
tests observe:

```lean
@[api_system]
def store : System where
  name := "store"
  caller := Order.service
  callees := .cons Inventory.service (.cons Payment.service .nil)
  Obs := Obs
  sources := [("orders", .caller "list"), ("holds", .callee "inventory" "holds"),
              ("ledger", .callee "payment" "ledger")]
  invariants := [inv "K1 settledIsConsistent" settledIsConsistent]
```

`callees` are services whose API matches `caller.callees`, so a callee with a
hole opened fits. Each field of `Obs` comes from a read operation: `.caller op`
(no argument), `.callerEach op arg` (every row of the table its `Ref` argument
points at), `.callee name op`. The hole hunt and the Go test read the same
operations; a source that names an operation or a callee that does not exist is
an error when the system is declared.

## HTTP

`NewHTTPHandler(h)` serves `POST /<operation>`; the body is the arguments as a
JSON object keyed by their Lean names, decoded as in [JSON](#json).

| Answer | Status |
|---|---|
| `{"ok":<Resp>}` | 200 |
| `{"error":"invalidInput"}` | 400 |
| `{"error":"<another error of the spec>"}` | 422 |
| `{"protocolError":"..."}`: a malformed request | 400 (413 for a body over 1 MiB) |
| `{"internalError":"..."}`: the Handler failed outside the spec | 500 |

## Values the server makes

A version, a token or an ETag is made by the server, and a client sends it back
as it got it. The spec cannot predict it, so it is an `Echo` (a string on the
wire) that the spec learns from an answer:

- the operation that answers it takes it as its choice (`Choice`), and
  `reveal` reads it from the answer; `stepWith` says which values are allowed
  (any the row has not had, say) and keeps the value in the state;
- an argument of type `Echo` is compared with what the state keeps;
- `candidates` names a value the spec makes up (`v0`, `v1`, ...) for the hunt,
  whose `Echo` arguments are drawn from `v0`, `v1`, `v2` and `""`.

The Go tests draw an `Echo` argument, seven times in eight, from the values
answers showed in the same case, else a string none showed (a stale or made-up
value). `lean/LeanGoSpecTest/Notes.lean` has a version that `get` shows and
`edit` takes back, failing with `conflict` unless it is the current one.

## An existing HTTP API

A service that already has an HTTP API declares its routes next to the spec,
and the tests drive the real server through them:

```lean
@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "create", path := "/reservations", ok := 201 },
    { op := "confirm", path := "/reservations/{id}/confirm" },
    { op := "get", method := .get, path := "/reservations/{id}" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("soldOut", 409)]
  idBase := 1                          -- the server's ids count from 1
  renames := [("id", "reservation_id")] -- JSON keys named otherwise on the wire
  lenient := true                      -- the server ignores unknown keys
  reset := some "/reset"               -- for -base-url
```

A route of an `Option` answer may declare `empty := some 204`: that status,
with no body, answers `none`.

Two more settings fit the server's JSON to the spec's:

- `ignoreKeys := ["self"]`: keys of its answers the spec does not have (a link,
  a field that never varies), dropped at any depth before an answer is read.
- `nullAsAbsent := true`: the server reads a `null` as a key that is not there
  (as Go's `encoding/json` does with a pointer), and may answer one so. The
  tests then read a `null` under the key of an `Optional` as absent, on both
  sides; an `Option`'s `null` still means `none` (keys are told apart by name,
  so one name should not be an `Optional` in one place and an `Option` in another).

`{arg}` in a path is that argument; the others are the JSON body (a `GET` or a
`DELETE` takes none). A success answers `ok` (200 by default) with the answer as
its body; each error of the spec has its own status. You write, in a `_test.go`
file, a function that starts a fresh server for each case and returns its URL
and the headers every request needs (credentials):

```go
func newTestServer(t *lgs.Case, config Capacity) lgs.Server {
	srv := httptest.NewServer(newServer(key))   // t.TempDir() for a database file
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL, Header: http.Header{"Authorization": {"Bearer " + key}}}
}
```

`lgs.Case` is the case's `rapid.T`, with `TempDir` (removed when the case ends).

With routes, the tests drive the server only: there is no `TestSpec`,
`TestHTTP` or `newTestHandler`. `alsoHandler := true` keeps them, for a package
that has a `Handler` of its own too.

`TestServer` runs the spec's operations through the server's routes.
`TestServerRequests` sends requests, some broken on purpose (as `TestHTTP`
breaks them, without unknown keys for a `lenient` server), and checks the
server answers the `invalidInput` status exactly when the model rejects the
request. Path arguments are not broken.

`go test -run 'TestServer' -args -base-url=http://host:port` drives a server
that is already running, in any language, instead of `newTestServer`'s.
`-header 'Authorization: Bearer $TOKEN'` (repeatable; `$VAR` is read from the
environment, so a secret stays out of the command line) adds a header to every
request. Before each case it `POST`s the config (in the spec's JSON form) to
the `reset` path, which must put the server back to the start.

Other languages can use the reference model alone: start it, `$reset` it and
send each operation and the server's answer as `$observe` (see
[The reference model](#the-reference-model)); the reply says whether the spec
allows the answer and which invariants the next state breaks.

## Limitations

- Lean v4.36.0 only; Go 1.27.
- Calls between services are synchronous; no queues.
- A Go test does not restart the caller (the hole hunt does).
- A Go caller test checks the system's invariants; it does not compare the
  caller's answers with a model of the whole system.
- Inductives whose constructors take arguments do not reach Go, except the
  operations.
- A rule comparing fields of different widths may not compile in Go.
- A JSON object with a key twice: Lean keeps the last one, Go rejects it.
- Routes are for a single service, not a caller. An id inside a struct of a
  request body is left out of `TestServerRequests` when `idBase` is not 0
  (`TestServer` covers it). An answer with an id inside an entity cannot be
  counted back from `idBase` (an entity's fields are unexported), so
  `TestServer` fails on it when `idBase` is not 0.
- `callerEach` reads every row of the table in Lean and the rows it has seen in
  Go; a caller whose config makes rows reads more in Lean.

## Renaming

The names a rename touches, all of them:

| Name | Where |
|---|---|
| The tool and the Go library's import path | `lean/LeanGoSpec/Gen/Names.lean` (`toolName`, `lgsPath`) — the generated code and the codegen's messages take them from there |
| The lake packages | `lean/lakefile.toml` (`name`, the `lean-go-spec` executable), `examples/lakefile.toml` (`name`, `require`); the `lake-manifest.json` beside each, which `lake update` rewrites |
| The Go module | `go/go.mod`, `examples/go.mod` (`require`, `replace`), the import paths in the examples' hand-written Go files and `go/internal/notes/server_test.go`, the package doc of `go/lgs/proc.go` |
| The Lean library | the `LeanGoSpec` directory and module names, `import LeanGoSpec...` in specs |
| The codegen command | `examples/gen.sh`, `go/internal/fixture/gen.go`, `go/internal/pick/gen.go`, `go/internal/notes/gen.go`, the doc comment of `lean/LeanGoSpecGen.lean` |
| Generated Go files (`*_gen.go`, `*_gen_test.go`) | none to edit: `go generate` rewrites them from `Names.lean` |
| Documents | `README.md`, `CONTRIBUTING.md`, `docs/tutorial.md`, `docs/ja/tutorial.md`, this file. `docs/notes-ja/` is a record and keeps the old names |

`scripts/ci.sh` checks that the tool's name (`lean-go-spec`) appears nowhere else; the Lean
library's name (`LeanGoSpec`) is in every spec's imports and is not checked.
