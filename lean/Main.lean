import Reservation

/-!
Reference model CLI for differential testing.

Reads JSON Lines from stdin, one request per line, and writes one JSON line per
request to stdout. A request is either an `Op` as derived by `ToJson`, e.g.
`{"create":{"seats":3}}`, or `{"reset":{"capacity":5}}` to start a new run.
Replies are `{"ok":<Response>}` or `{"error":"<ApiError>"}`.

One process serves a whole test session, so process start-up is paid once.
-/

open Lean Reservation

inductive Request where
  | reset (capacity : Nat)
  | op (op : Op)

def parseRequest (j : Json) : Except String Request :=
  match j.getObjVal? "reset" with
  | .ok r => .reset <$> r.getObjValAs? Nat "capacity"
  | .error _ => .op <$> fromJson? j

def reply : Except ApiError Response → Json
  | .ok r => Json.mkObj [("ok", toJson r)]
  | .error e => Json.mkObj [("error", toJson e)]

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state : Option State := none
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    let out ← match Json.parse line >>= parseRequest with
      | .error msg => pure (Json.mkObj [("protocolError", toJson msg)])
      | .ok (.reset c) =>
        match Capacity.mk? c with
        | some cap => state := some (State.init cap); pure (reply (.ok .ok))
        | none => state := none; pure (reply (.error .invalidInput))
      | .ok (.op op) =>
        match state with
        | none => pure (Json.mkObj [("protocolError", toJson "no reset before op")])
        | some s =>
          let (s', r) := runStep Spec.step s op
          state := some s'
          pure (reply r)
    stdout.putStrLn out.compress
    stdout.flush
  return 0
