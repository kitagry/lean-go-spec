import Examples.Reservation
import LeanGoSpec.Serve

open LeanGoSpec

namespace ServeTest

def svc := Examples.Reservation.service

/-- Feed lines to a fresh session and collect the replies. -/
def replies (lines : List String) : List String :=
  (lines.foldl (fun (st, out) l =>
    let (st', r) := handleLine svc "h1" st l
    (st', out ++ [r.compress])) ((none : Option svc.State), [])).2

#guard replies ["{\"$hello\":{}}"] == ["{\"ok\":{\"specHash\":\"h1\"}}"]
#guard replies [
    "{\"$reset\":1}",
    "{\"$tag\":\"create\",\"seats\":1}",
    "{\"$tag\":\"confirm\",\"id\":0}",
    "{\"$tag\":\"create\",\"seats\":1}",
    "{\"$tag\":\"confirm\",\"id\":1}",
    "{\"$tag\":\"get\",\"id\":0}"] ==
  ["{\"ok\":{\"Examples.Reservation.Reservation\":0}}", "{\"ok\":0}", "{\"ok\":null}", "{\"ok\":1}", "{\"error\":\"soldOut\"}",
   "{\"ok\":{\"id\":0,\"seats\":1,\"status\":\"confirmed\"}}"]
-- An argument that breaks an entity's rule is the spec's invalidInput.
#guard replies ["{\"$reset\":1}", "{\"$tag\":\"create\",\"seats\":11}"] ==
  ["{\"ok\":{\"Examples.Reservation.Reservation\":0}}", "{\"error\":\"invalidInput\"}"]
-- Malformed messages and a missing reset are protocol errors.
#guard (replies ["{\"$tag\":\"create\",\"seats\":1}"]).all (·.startsWith "{\"protocolError\"")
#guard (replies ["{\"$reset\":1}", "{\"$tag\":\"nope\"}"]).getLast!.startsWith "{\"protocolError\""
#guard (replies ["{\"$reset\":1001}"]).all (·.startsWith "{\"protocolError\"")
#guard (replies ["not json"]).all (·.startsWith "{\"protocolError\"")

end ServeTest
