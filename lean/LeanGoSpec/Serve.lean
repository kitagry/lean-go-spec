import Lean
import LeanGoSpec.Core

/-!
The reference model CLI of a service, as a library function.

JSON Lines on stdin/stdout, one reply per request:
- `{"$hello":{}}` → `{"ok":{"specHash":"..."}}`. The generated Go code embeds
  the hash it was generated from and stops when the two differ, so a spec
  edited without rebuilding the CLI (or regenerating Go) is caught.
- `{"$reset":<Config>}` → `{"ok":{<table>:<rows>,...}}`: start a new run. The
  answer is how many rows of each table the config created.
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

def handleOp (svc : Service) (st : svc.State) (j : Json) : Option svc.State × Json :=
  let _ := svc.opApi
  let _ := svc.errorApi
  match (Api.dec j : Except DecodeError svc.Op) with
  | .error (.shape m) => (none, protocolError m)
  | .error (.invalid _) =>
    match (Api.dec (Json.str "invalidInput") : Except DecodeError svc.Error) with
    | .ok e => (none, Json.mkObj [("error", Api.enc e)])
    | .error _ => (none, protocolError "the Error type has no invalidInput")
  | .ok op =>
    match svc.step st op with
    | .ok (st', r) => (some st', Json.mkObj [("ok", @Api.enc _ (svc.respApi op) r)])
    | .error e => (none, Json.mkObj [("error", Api.enc e)])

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
