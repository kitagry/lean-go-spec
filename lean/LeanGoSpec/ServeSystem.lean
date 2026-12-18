import LeanGoSpec.Serve
import LeanGoSpec.System

/-!
The CLI of a `System`, for the Go tests of its caller (docs/reference.md, "Systems"): the
test collects `Obs` from what it can observe (the caller's read operations and
the callee's model) and asks which of the system's invariants it breaks. The
invariants are evaluated by their Lean definitions, so the hole hunt and the Go
test check the same thing and nothing is translated to Go.

- `{"$hello":{}}` → `{"ok":{"specHash":"..."}}`
- `{"$check":<Obs>}` → `{"ok":["<name of a broken invariant>", ...]}`
-/

namespace LeanGoSpec

open Lean

def handleSystemLine (sys : System) (hash : String) (line : String) : Json :=
  let _ := sys.obsApi
  match Json.parse line with
  | .error m => protocolError m
  | .ok j =>
    if (j.getObjVal? "$hello").isOk then
      Json.mkObj [("ok", Json.mkObj [("specHash", toJson hash)])]
    else match j.getObjVal? "$check" with
    | .error _ => protocolError "expected $hello or $check"
    | .ok o =>
      match (Api.dec o : Except DecodeError sys.Obs) with
      | .error (.shape m) | .error (.invalid m) => protocolError s!"$check: {m}"
      | .ok obs =>
        -- A hunt-only invariant is the hole hunt's alone.
        let broken := sys.invariants.filter (fun i => !i.huntOnly && !i.holds obs) |>.map (·.name)
        Json.mkObj [("ok", toJson broken)]

def serveSystem (sys : System) (hash : String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    stdout.putStrLn (handleSystemLine sys hash line).compress
    stdout.flush
  return 0

end LeanGoSpec
