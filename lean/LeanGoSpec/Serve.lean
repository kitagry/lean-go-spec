import Lean
import LeanGoSpec.Core
import LeanGoSpec.Check

/-!
The reference model CLI of a service, as a library function.

JSON Lines on stdin/stdout, one reply per request:
- `{"$hello":{}}` → `{"ok":{"specHash":"..."}}`. The generated Go code embeds
  the hash it was generated from and stops when the two differ, so a spec
  edited without rebuilding the CLI (or regenerating Go) is caught.
- `{"$observe":<Op>,"out":...}` / `{"$decode":<Op>}`: see `handleObserve` and
  `handleDecode`, for answers the spec does not fix.
- `{"$reset":<Config>}` → `{"ok":{<table>:<rows>,...}}`: start a new run. The
  answer is how many rows of each table the config created.
- `{"$now":{}}` → `{"ok":"<RFC 3339>"}`: the time of a spec with a clock
- `{"$advance":<seconds>}` → `{"ok":{"broken":[...]}}`, the invariants the new
  state breaks: the clock of a spec with one
  (`Service.clock`) moves that many seconds; a protocol error without one.
- an `Op` → `{"ok":<Resp op>}` or `{"error":<Error>}`. An argument that breaks
  an entity's rule is answered with the spec's `invalidInput`.
- anything malformed → `{"protocolError":"..."}`.

`spec_hash% M` is the hash of the compiled `M` and of the modules of the same
package it imports, taken when the CLI is compiled. The codegen computes
the same hash when it writes the Go code.
-/

namespace LeanGoSpec

open Lean

def protocolError (msg : String) : Json := Json.mkObj [("protocolError", toJson msg)]

/-- The operation `j`, or the reply to a request that does not decode: a
protocol error, or `invalidInput` for an argument that breaks a rule. -/
def Service.decodeOp (svc : Service) (j : Json) : Except Json svc.Op :=
  let _ := svc.opApi
  let _ := svc.errorApi
  match (Api.dec j : Except DecodeError svc.Op) with
  | .error (.shape m) => .error (protocolError m)
  | .error (.invalid _) =>
    match (Api.dec (Json.str "invalidInput") : Except DecodeError svc.Error) with
    | .ok e => .error (Json.mkObj [("error", Api.enc e)])
    | .error _ => .error (protocolError "the Error type has no invalidInput")
  | .ok op => .ok op

def handleOp (svc : Service) (st : svc.State) (j : Json) : Option svc.State × Json :=
  let _ := svc.errorApi
  match svc.decodeOp j with
  | .error r => (none, r)
  | .ok op =>
    match svc.step st op with
    | .ok (st', r) => (some st', Json.mkObj [("ok", @Api.enc _ (svc.respApi op) r)])
    | .error e => (none, Json.mkObj [("error", Api.enc e)])

/-- The answers the spec allows for `op` in `s`, for a rejection's message: the
step's answer, or the answers of the candidates (a few of them). -/
def Service.allowedAnswers (svc : Service) (s : svc.State) (op : svc.Op) : List String :=
  let _ := svc.errorApi
  let _ := svc.respApi op
  let describe : Except svc.Error (svc.State × svc.Resp op) → String
    | .ok (_, r) => (Json.mkObj [("ok", Api.enc r)]).compress
    | .error e => (Json.mkObj [("error", Api.enc e)]).compress
  let all := match svc.stepWith with
    | none => [describe (svc.step s op)]
    | some f => (svc.candidates s op).filterMap fun c => (f s op c).map describe
  (all.eraseDups.take 5)

/-- `{"$observe":<Op>,"out":{"ok":<Resp>}|{"error":<Error>}}`: an implementation's
answer, checked against the spec (`Service.check`). Accepted: the state moves to
the one the answer leads to, and the reply names the invariants that state
breaks (`{"ok":{"broken":[...]}}`). Rejected: `{"rejected":"..."}` with the
answers the spec would allow. -/
def handleObserve (svc : Service) (st : svc.State) (j : Json) : Option svc.State × Json :=
  let _ := svc.opApi
  let _ := svc.errorApi
  match j.getObjVal? "$observe", j.getObjVal? "out" with
  | .ok opJ, .ok outJ =>
    match (Api.dec opJ : Except DecodeError svc.Op) with
    | .error (.shape m) | .error (.invalid m) => (none, protocolError s!"$observe: {m}")
    | .ok op =>
      let _ := svc.respApi op
      let out : Except String (Except svc.Error (svc.Resp op)) :=
        match outJ.getObjVal? "ok", outJ.getObjVal? "error" with
        | .ok r, _ => (Api.dec r).map Except.ok |>.mapError (s!"{repr ·}")
        | _, .ok e => (Api.dec e).map Except.error |>.mapError (s!"{repr ·}")
        | _, _ => .error "out is neither {\"ok\":...} nor {\"error\":...}"
      match out with
      | .error m => (none, Json.mkObj [("rejected", toJson s!"the answer does not decode: {m}")])
      | .ok out =>
        match svc.check st op out with
        | some s' =>
          -- A hunt-only invariant is the hole hunt's alone.
          let broken := svc.invariants.filter (fun i => !i.huntOnly && !i.holds s') |>.map (·.name)
          (some s', Json.mkObj [("ok", Json.mkObj [("broken", toJson broken)])])
        | none =>
          -- A spec with choices that lists no candidates for this operation
          -- cannot accept any answer to it: say so rather than "allows []".
          let why := if svc.stepWith.isSome && svc.checkWith.isNone && (svc.candidates st op).isEmpty
            then "the spec lists no candidate choices for this operation (Service.candidates), so \
              its check accepts no answer"
            else s!"no answer the spec allows; it allows {svc.allowedAnswers st op}"
          (none, Json.mkObj [("rejected", toJson why)])
  | _, _ => (none, protocolError "$observe needs out")

/-- `{"$decode":<Op>}`: what the model makes of a request without running it:
`{"ok":null}`, `{"error":"invalidInput"}` or a protocol error, as an operation
would answer. For answers the spec does not fix, the tests decode with this and
then observe the implementation's answer. -/
def handleDecode (svc : Service) (j : Json) : Json :=
  match svc.decodeOp j with
  | .error r => r
  | .ok _ => Json.mkObj [("ok", .null)]

/-- One request. The state is `none` until the first reset. -/
def handleLine (svc : Service) (hash : String) (st : Option svc.State) (line : String) :
    Option svc.State × Json :=
  let _ := svc.configApi
  match Json.parse line with
  | .error m => (st, protocolError m)
  | .ok j =>
    if (j.getObjVal? "$hello").isOk then
      (st, Json.mkObj [("ok", Json.mkObj [("specHash", toJson hash)])])
    else match j.getObjVal? "$reset" with
    | .ok c =>
      match (Api.dec c : Except DecodeError svc.Config) with
      | .ok c =>
        let st := svc.init c
        let counts := (svc.tables st).map fun (t, n) => (t, toJson n)
        (some st, Json.mkObj [("ok", Json.mkObj counts)])
      | .error (.shape m) | .error (.invalid m) => (st, protocolError s!"$reset: {m}")
    | .error _ =>
      match st with
      | none => (st, protocolError "send $reset before the first operation")
      | some s =>
        if (j.getObjVal? "$observe").isOk then
          let (s', r) := handleObserve svc s j
          (some (s'.getD s), r)
        else if let .ok d := j.getObjVal? "$decode" then (st, handleDecode svc d)
        else if (j.getObjVal? "$now").isOk then
          match svc.clock with
          | some c => (st, Json.mkObj [("ok", Json.str (c.now s).toRFC3339)])
          | none => (st, protocolError "$now: the spec has no clock")
        -- `{"$advance": n}`: the clock moves n seconds.
        else if let .ok d := j.getObjVal? "$advance" then
          match svc.clock, (fromJson? d : Except String Nat) with
          | some c, .ok n =>
            let s' := c.advance s n
            -- Time alone may break an invariant (an item left overdue).
            let broken := svc.invariants.filter (fun i => !i.huntOnly && !i.holds s') |>.map (·.name)
            (some s', Json.mkObj [("ok", Json.mkObj [("broken", toJson broken)])])
          | none, _ => (st, protocolError "$advance: the spec has no clock")
          | _, .error m => (st, protocolError s!"$advance: {m}")
        else
          let (s', r) := handleOp svc s j
          (some (s'.getD s), r)

def serve (svc : Service) (hash : String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : Option svc.State := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    let (st', r) := handleLine svc hash st line
    st := st'
    stdout.putStrLn r.compress
    stdout.flush
  return 0

/-- The directory that holds the `.olean` files of `m`'s package (lake builds
each package into its own `.lake/build/lib/lean`). -/
def oleanRoot (m : Name) : IO System.FilePath := do
  let mut dir := (← findOLean m).parent.getD "."
  for _ in [1:m.components.length] do dir := dir.parent.getD dir
  return dir

/-- The modules whose sources make up the spec `mod`: itself and what it
imports from the same lake package. For a user's spec the libraries LeanGoSpec
and Plausible are other packages; a spec inside this package (the fixture)
counts the LeanGoSpec modules it imports too, so a library change asks for its
Go to be regenerated. A spec split across libraries of one package, such as a
system and the services it calls, is one spec. -/
def specModules (env : Environment) (mod : Name) : IO (Array Name) := do
  let root ← oleanRoot mod
  let mut todo := #[mod]
  let mut seen : Array Name := #[]
  while h : todo.size > 0 do
    let m := todo.back
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.push m
    if let some idx := env.getModuleIdx? m then
      for i in env.header.moduleData[idx.toNat]!.imports do
        if (← oleanRoot i.module) == root then todo := todo.push i.module
  return seen.qsort (·.toString < ·.toString)

/-- Hashes the compiled `.olean`s: lake puts only build outputs on the search
path, and an `.olean` changes whenever its spec does. -/
def specHash (env : Environment) (mod : Name) : IO String := do
  let mut h : UInt64 := 7
  for m in ← specModules env mod do
    h := mixHash h (hash (← IO.FS.readBinFile (← findOLean m)))
  return s!"{h}"

/-- `spec_hash% M`: `specHash` of `M`, as a string literal at compile time. -/
elab "spec_hash% " mod:ident : term => do
  let h ← specHash (← getEnv) mod.getId
  return mkStrLit h

end LeanGoSpec
