import Payment

/-!
Reference model CLI of the payment service, used both for the differential test
of the Go payment package and as the payment service the Go reservation tests
talk to (instead of a hand-written mock).

Same protocol as the phase 0 CLI (`Main.lean`): JSON Lines, a request is an
`Op` as derived by `ToJson` or `{"reset":{}}`, and a reply is `{"ok":<Response>}`
or `{"error":"<ApiError>"}`.
-/

open Lean Payment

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
        else match (fromJson? j : Except String Op) with
          | .error msg => pure (Json.mkObj [("protocolError", toJson msg)])
          | .ok op =>
            let (s', r) := runStep step state op
            state := s'
            pure (reply r)
    stdout.putStrLn out.compress
    stdout.flush
  return 0
