# Reference

The DSL, the hole hunt, the reference model, the codegen and the generated Go
code. The [tutorial](tutorial.md) walks through a first service;
[Testing an existing service](existing-service.md) fits it to a running API.

- [A service](#a-service)
- [Answers the spec does not fix](#answers-the-spec-does-not-fix)
- [Rules](#rules)
- [Types in Go](#types-in-go)
- [JSON](#json)
- [The hole hunt](#the-hole-hunt)
- [The reference model](#the-reference-model)
- [The codegen](#the-codegen)
- [Systems](#systems)
- [HTTP](#http)
- [Values the server makes](#values-the-server-makes)
- [Time](#time)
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
| `clock : Option (Clock State)` | For a spec whose answers depend on time: `{ now, advance, steps }`, the time the state is at, the state some seconds later, and the steps (seconds) the tests and the hunt move the clock by (default a minute, ten, an hour, a day). See [Time](#time) |
| `invariants : List (Inv State)` | Checked by the hole hunt after every step; `inv "name" (fun s => ...)`. `inv ... (huntOnly := true)` is left to the hunt: the Go tests do not check it (a known behaviour the hunt should keep showing) |
| `tables` | The size of each `Table` field of the state. Derived; you do not write it |

Mark the service with `@[api_service]` for the codegen. Every type that `Config`,
`Op`, `Resp` and `Error` reach needs `deriving Api`; the codegen follows them,
so types they do not reach (the state, counters only the spec keeps) stay out of
Go.

A structure with `Prop` fields is an **entity**: its data fields are checked
against its rules when decoded, on both sides, and in Go only `New<Entity>`
makes one. A rule may use `≤ < = ≠ ∧ ∨ ¬`, number literals, constants defined
as numbers (they become Go constants), `String.length`, `List.length`,
`Str.trim` and `Str.NoneOf` (see [Types in Go](#types-in-go)); the codegen
rejects any other rule and names the field.

With `open LeanGoSpec`, write the type of an invariant as `LeanGoSpec.Inv State`:
Lean's core has an `Inv` too, and the short name is ambiguous. `inv "name" f`
needs no type.

## Answers the spec does not fix

Some answers are the implementation's to choose: which of the due items comes
next, a time after now, the order of search hits, a version the server makes.
The tests cannot compare them with one expected answer. The spec says which
answers it allows instead, and the tests check the implementation's answer
against that.

| Field of `Service` | Meaning |
|---|---|
| `Choice : Op → Type` | What each operation chooses (`Unit` for none: the default) |
| `stepWith : Option (State → (op : Op) → Choice op → Option (Except Error (State × Resp op)))` | `some f`: the outcome of each choice, or `none` for a choice the spec does not allow |
| `candidates : State → (op : Op) → List (Choice op)` | Choices to try in a state: the hunt draws among them, and the check tries them |
| `reveal : (op : Op) → Resp op → Option (Choice op)` | The choice an answer shows (the item it names, the time it gives), tried first |
| `answerEq`, `errorEq` | When an answer is the one an outcome gives. Default: equal JSON |
| `checkWith` | A check written by hand, for choices that can neither be listed nor read from the answer (a ranking): the state the answer leads to, or `none` |

`step` stays: it is the spec's own answer (one of the allowed ones), which the
reference model gives when run as a `Handler` (`<pkg>test.Model`) and the hunt
uses for an operation whose candidates are empty. Either can be written from
the other: `stepWith` from `step` for the operations without a choice (`|
.add x, () => some (step s (.add x))`, as the tutorial does), and `step` from
`stepWith` with one choice picked for the operations with one (as
`lean/LeanGoSpecTest/Pick.lean` does).

The hunt shows a counterexample's choices as `[choice ...]`; an operation
without a choice shows `[choice null]` (its `()`).

A server that picks at random (an item, a token) makes a Go failure hard to
shrink and to replay: the next run picks otherwise. Give it `t.Rand()` in
`newTestServer` (a `*rand.Rand` seeded from the case), so a failing case
shrinks and runs again the same way.

```lean
abbrev Op.Choice : Op → Type
  | .next => Ref Item          -- next shows any item that can be shown
  | _ => Unit

def stepWith (s : State) : (op : Op) → op.Choice → Option (Except Err (State × op.Resp))
  | .next, id => if showable s id then some (.ok (show s id, id)) else none
  | .add hidden, () => some (step s (.add hidden))
  ...

  Choice := Op.Choice
  stepWith := some stepWith
  candidates s | .next => ids s | _ => [()]
  reveal | .next, id => some id | _, _ => none
```

The three ways an answer is checked. `Service.check` runs `checkWith` when the
spec has one, and none of the others; without it, it reads the choice with
`reveal`, then tries the candidates:

| The choice | How | Example |
|---|---|---|
| Written in the answer | `reveal` reads it, `stepWith` says if it is allowed | the item `next` shows; a time after now; a version (`Echo`, see [Values the server makes](#values-the-server-makes)) |
| One of a few | `candidates` lists them, each is tried | an error a choice gives |
| Neither | `checkWith` | the order of search hits (`examples/search`) |

The Go tests of a service with choices or a `checkWith` send the
implementation's answer to the model (`$observe`), which checks it, moves to
the state it leads to, and reports the invariants that state breaks.

**Proving the check.** `Allowed s op out s'` is what the spec allows; the
library's check (`checkBuiltin`) is proved to accept exactly that, given one
fact about the spec (all of this comes with `import LeanGoSpec`). Mark your
theorem `@[check_iff]`, and `#check_spec svc`
names it (the codegen warns while a service with choices has none):

| The fact | The theorem |
|---|---|
| `CandidatesCover`: every allowed outcome is a candidate's | `Service.checkBuiltin_iff` |
| `RevealCovers`: every allowed outcome is a candidate's, or an answer whose choice `reveal` reads back | `Service.checkBuiltin_iff_of_reveal` |

For a choice the server makes (a version), the candidates cannot list it, but
the answer shows it. `RevealCovers` says, for every choice `c` the spec allows
and the outcome `o` it gives (`f s op c = some o`): a candidate gives `o` too,
or `o` is an answer `r` and every answer `answerEq` takes for `r` shows `c`:

```lean
def RevealCovers (svc : Service) : Prop :=
  match svc.stepWith with
  | none => True
  | some f => ∀ s op c o, f s op c = some o →
      (∃ c' ∈ svc.candidates s op, f s op c' = some o) ∨
      match o with
      | .ok (_, r) => ∀ r', svc.answerEq op r r' = true → svc.reveal op r' = some c
      | .error _ => False
```

With `answerEq _ a b := decide (a = b)` (it needs `instance (op : Op) :
DecidableEq op.Resp := by cases op <;> exact inferInstance`, and `deriving DecidableEq` on
the answers' types), `r'` is `r`, and the proof is a case per operation: the
operation with a reveal shows `c` in its answer; the others have one choice,
`()`, their only candidate. `lean/LeanGoSpecTest/Notes.lean` proves it
(`revealCovers`) and states the theorem:

```lean
@[check_iff] theorem check_iff (s : service.State) (op : service.Op)
    (out : Except service.Error (service.Resp op)) :
    (service.checkBuiltin s op out).isSome ↔ ∃ s', service.Allowed s op out s' :=
  Service.checkBuiltin_iff_of_reveal service revealCovers s op out
```

A check written by hand (`checkWith`) states and proves its own `check_iff`
(`examples/search/Search.lean`). Proofs are optional: an unproved check still
runs.

## Rules

1. **References.** An argument or a result that points at an existing row is a
   `Ref α`. The generators draw it from the rows that exist and one that does
   not. In Go it is `<α>ID` (a `uint32`).
2. **Tables.** Rows live in a `Table α` field of the state: `insert` appends and
   returns the `Ref`, `find`, `set`, `rows`. There is no delete: a removed row is
   a row in a final status. One `Table` per row type in a state.
3. **Arguments are entities.** An operation takes entities, references,
   structures and inductives with `deriving Api`, `String`, `Bool`, and `List` /
   `Option` / `Optional` of those. A raw `Nat` or `Int` argument is an error (a
   result is fine: a `uint64` or an `int64` in Go): give the number its range
   as an entity, or wrap a number without a range (an idempotency key's attempt)
   in a plain structure.
4. **Read operations.** A table that operations refer to should have an
   operation that takes its `Ref` and shows something of the row (a view, a
   count); the codegen warns otherwise. The tests can only see what read operations show.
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
"a,b" "ab"` (few, so two are often equal, with the spaces a trim drops, a comma
and a word of two letters);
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
and a comma; half the time a string drawn before in the same case, so two
strings are often equal, and mostly one of the config's (an operation's string
is often compared with them: a tag the config excludes); mostly short, now and
then up to its length bound and one past it (past 20 runes, a short string
repeated). A list whose length a rule bounds (up to 20) is drawn at the bound
and one past it now and then, with elements that keep their own rules (an
element that cannot be drawn valid repeats a valid one of the list).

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
func newTestHandler(t *lgs.Case, config Capacity) Handler                         // a service with a config
func newTestHandler(t *lgs.Case) Handler                                          // without
func newTestHandler(t *lgs.Case, inventory InventoryClient, payment PaymentClient) Handler  // a caller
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
- `candidates` names the value a row gets next. Name it `v0`, `v1`, ...
  (`⟨s!"v{n}"⟩`, `n` counting the values answers have shown): the hunt draws
  `Echo` arguments from `v0` to `v5` and `""` only, so a value named
  otherwise, or past `v5`, is never sent back, and the hunt silently misses
  what follows.

```lean
structure Job where
  token : Option Echo := none     -- the current one, once an answer showed it
  used : List Echo := []          -- every one it had: a new one is none of them
structure State where
  jobs : Table Job
  issued : Nat := 0               -- values shown so far, to name the next one

-- take shows token c: allowed if the job's current one, or, when no answer
-- showed it yet, any it has not had; the state keeps it.
  | .take id, c => ...
      match j.token with
      | some t => if c = t then some (.ok (s, ⟨id, c⟩)) else none
      | none => if j.used.contains c then none else
          some (.ok ({ s with jobs := s.jobs.set id { j with token := some c, used := c :: j.used },
                              issued := s.issued + 1 }, ⟨id, c⟩))

  candidates s | .take id => [match (s.jobs.find id).bind (·.token) with
                               | some t => t | none => ⟨s!"v{s.issued}"⟩] | ...
  reveal | .take _, lease => some lease.token | _, _ => none
```

**A value shared by rows.** Keep a value by what decides it. The pattern above
keeps one per row and allows a new row any value it has not had, which is right
when the server makes a fresh value per row (a random token). When the value
follows from something else (a token made of a review count and the last
review's time, the same for every row never reviewed), two rows show the same
value, and the second answer would be rejected. Key it by what decides it
instead:

```lean
structure State where
  ...
  tokens : List (Nat × Echo) := []  -- the token of each review count, once shown

-- take shows token c for a card with `reps` reviews: the one kept for `reps`,
-- or, when none is kept yet, any, which is then kept.
  | .take id, c => ...
      match s.tokens.lookup card.reps with
      | some t => if c = t then some (.ok (s, ⟨id, c⟩)) else none
      | none => some (.ok ({ s with tokens := (card.reps, c) :: s.tokens,
                                    issued := s.issued + 1 }, ⟨id, c⟩))

  candidates s | .take id => ...
      [match s.tokens.lookup card.reps with | some t => t | none => ⟨s!"v{s.issued}"⟩]
```

An argument that matches no kept value is then stale: say so only if the tests
cannot make up a value the server would take (the Go tests' made-up values are
drawn from letters, spaces and commas).

The Go tests draw an `Echo` argument, seven times in eight, from the values
answers showed in the same case, else a string none showed (a stale or made-up
value). `lean/LeanGoSpecTest/Notes.lean` has a version that `get` shows and
`edit` takes back, failing with `conflict` unless it is the current one.

## Time

A spec whose answers depend on time keeps the time in its state and says how
the state moves when the clock does:

```lean
structure State where
  now : Time                 -- seconds since 1970; RFC 3339 on the wire
  ...

  init c := { now := ⟨1798812000⟩, ... }   -- 2027-01-01T14:00:00Z
  clock := some {
    now := (·.now)
    advance := fun s d => { s with now := s.now + d }
    steps := [60, 600, 3600, 86400]        -- the default: a minute, ten, an hour, a day
  }
```

- `Time` has `<`, `≤`, `t + seconds`, `addMinutes`, `addHours`, `addDays`, and
  `t.dayIndex (offset := 9 * 3600) (dayStart := 4 * 3600) : Int`: the day (from
  1970-01-01) a time falls in, days beginning `dayStart` seconds after midnight
  in a zone `offset` seconds east of UTC (both 0 by default: UTC days).
- On the wire it is RFC 3339: written in UTC to the second
  (`2027-01-01T14:00:00Z`), read with a fraction (dropped) and an offset
  (`+09:00`), as Go's `time.Time` JSON decoding reads it. A time before 1970
  breaks a rule (`invalidInput`).
- The clock moves only between operations, by one of `steps`, in the hunt
  (a counterexample shows `advance seconds=3600`) and in the Go tests (an
  action `advance`). An operation does not move it.
- Start the clock where the behaviour is: shortly before a day begins, and
  before the boundary a wrong spec would use too (an hour before midnight when
  days should begin at 04:00), so a hole that moves the boundary is reached in a
  few steps. The hunt reaches what its steps reach from there in a few
  operations; a start a day before both works too.
- Write an invariant with the rule you mean, not with what `step` is given: a
  hole there would change the invariant with it, and nothing would break.
  `lean/LeanGoSpecTest/Clock.lean` gives `step` the time days begin at
  (`dayStart`) and writes `4 * 3600` in its invariant on purpose. The helper
  both call (`dayOf`) is shared, so a hole in it would go unseen.
- A time the implementation computes (a due time) is a choice, read back by
  `reveal`, allowed "after now" (see
  [Answers the spec does not fix](#answers-the-spec-does-not-fix)); the spec
  keeps it and can say what happens once the clock passes it.

In Go, `Time` is `time.Time`, compared to the second. The case's clock is
`t.Clock()` (an `*lgs.Clock`): the tests set it to the spec's time after each
reset and move it with the spec's. Give its `Now` to the implementation in
place of `time.Now`:

```go
func newTestServer(t *lgs.Case, config Prefs) lgs.Server {
	srv := httptest.NewServer(newServer(config, t.Clock().Now))
	...
}
```

A `Time` argument is drawn near the case's now: the same second, or a second,
a minute, an hour or a day either side. The hunt draws one near 1970, which is
rarely useful: take a duration (minutes) as the argument instead, as
`snooze (minutes : Minutes)` in `lean/LeanGoSpecTest/Notes.lean` does.

The model takes `{"$now":{}}` (the time) and `{"$advance":<seconds>}` (the
invariants the new state breaks). `lean/LeanGoSpecTest/Clock.lean` has a daily
limit whose days begin at 04:00, and the hole of beginning them at midnight,
which the hunt finds only with the clock moving.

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

| `Route` field | Meaning |
|---|---|
| `op` | The operation's constructor name |
| `method` | `.get`, `.post` (default), `.put`, `.patch`, `.delete` |
| `path` | `{arg}` stands for the argument `arg`; the others are the JSON body (a `GET` or a `DELETE` takes none) |
| `ok` | The status of a success (200). Its body is the answer's value as in [JSON](#json) (not wrapped in `{"ok": ...}`); for a `Unit` answer, empty or `null` |
| `empty` | For an `Option` answer: the status, with no body, that answers `none` (`some 204`) |

| `Routes` field | Meaning |
|---|---|
| `service` | The service |
| `routes` | One `Route` per operation |
| `errors` | The status of each error of the spec, by constructor name; one error per status |
| `idBase` | The server's ids count from this (1 for database rows; 0) |
| `renames` | JSON keys named otherwise on the wire: (the spec's, the server's) |
| `lenient` | The server ignores unknown keys: broken requests do not add any (false) |
| `ignoreKeys` | Keys of the server's answers the spec does not have (a link, a field that never varies), dropped at any depth |
| `nullAsAbsent` | The server reads a `null` as a key that is not there (as Go's `encoding/json` does with a pointer), and may answer one so: a `null` under the key of an `Optional` is absent, on both sides; an `Option`'s `null` still means `none` (keys are told apart by name, so one name should not be an `Optional` in one place and an `Option` in another) (false) |
| `reset` | A path that puts the server back to the start, for `-base-url` (none) |
| `alsoHandler` | Also generate `TestSpec` and `TestHTTP` on the package's `newTestHandler` (false) |
| `advance` | For a spec with a clock and `-base-url`: a path that sets the server's clock (`POST {"now": "<RFC 3339>"}`, after each reset) and moves it (`POST {"seconds": n}`); without one, the clock stands still (none) |

You write, in a `_test.go` file, a function that starts a fresh server for
each case and returns its URL and the headers every request needs
(credentials):

```go
func newTestServer(t *lgs.Case, config Capacity) lgs.Server {
	srv := httptest.NewServer(newServer(key))   // t.TempDir() for a database file
	t.Cleanup(srv.Close)
	return lgs.Server{URL: srv.URL, Header: http.Header{"Authorization": {"Bearer " + key}}}
}
```

For a service without a config, `func newTestServer(t *lgs.Case) lgs.Server`.
`lgs.Case` is the case's `rapid.T`, with `TempDir` (removed when the case ends),
`Rand` (a `*rand.Rand` seeded from the case) and `Clock` (give its `Now` to the
server in place of `time.Now`: for a spec with a clock, it is at the spec's time
and moves as the spec's does).

With routes, the tests drive the server only: there is no `TestSpec`,
`TestHTTP` or `newTestHandler` (`spec_gen_test.go` stays, with what the server
tests share: the drawers and the spec's hash). `alsoHandler := true` keeps them, for a package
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
| The Go module | `go/go.mod`, `examples/go.mod` (`require`, `replace`), the import paths in the examples' hand-written Go files and the fixtures' `_test.go` files (`go/internal/notes/server_test.go`, `go/internal/{fixture,pick}/handler_test.go`), the package doc of `go/lgs/proc.go` |
| The Lean library | the `LeanGoSpec` directory and module names, `import LeanGoSpec...` in specs |
| The codegen command | `examples/gen.sh`, `go/internal/fixture/gen.go`, `go/internal/pick/gen.go`, `go/internal/notes/gen.go`, the doc comment of `lean/LeanGoSpecGen.lean` |
| Generated Go files (`*_gen.go`, `*_gen_test.go`) | none to edit: `go generate` rewrites them from `Names.lean` |
| Documents | `README.md`, `CONTRIBUTING.md`, `docs/tutorial.md`, `docs/ja/tutorial.md`, `docs/existing-service.md`, this file. `docs/notes-ja/` is a record and keeps the old names |

`scripts/ci.sh` checks that the tool's name (`lean-go-spec`) appears nowhere else; the Lean
library's name (`LeanGoSpec`) is in every spec's imports and is not checked.
