import Compose

/-!
Reference model CLI of the composed system (reservation + payment + network),
fixed spec (`Holes.none`). The Go reservation tests send it the events that
match what their fault injector did, and compare the replies.

Requests: an `Event` as derived by `ToJson` (e.g. `{"user":{"op":{"get":{"id":0}}}}`,
`{"deliver":{"i":0}}`), `{"reset":{}}`, or `{"inspect":{}}` which returns the
whole state. Replies: `{"ok":<Response>}` / `{"error":"<ApiError>"}`, or
`{"state":<State>}` for `inspect`.
-/

open Lean Compose

def reply : Except ApiError Response → Json
  | .ok r => Json.mkObj [("ok", toJson r)]
  | .error e => Json.mkObj [("error", toJson e)]

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state := State.init
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    if line.isEmpty then continue
    let out ← match Json.parse line with
      | .error msg => pure (Json.mkObj [("protocolError", toJson msg)])
      | .ok j =>
        if (j.getObjVal? "reset").isOk then
          state := State.init
          pure (Json.mkObj [("ok", "reset")])
        else if (j.getObjVal? "inspect").isOk then
          pure (Json.mkObj [("state", toJson state)])
        else match (fromJson? j : Except String Event) with
          | .error msg => pure (Json.mkObj [("protocolError", toJson msg)])
          | .ok ev =>
            let (s', r) := step Holes.none state ev
            state := s'
            pure (reply r)
    stdout.putStrLn out.compress
    stdout.flush
  return 0
