import LeanGoSpecTest.Booking
import LeanGoSpecTest.Shelf
import LeanGoSpecTest.Pick
import LeanGoSpec.Serve

/-! The reference model CLI (`handleLine`), on the library's fixtures. -/

open LeanGoSpec

namespace ServeTest

/-- Feed lines to a fresh session and collect the replies. -/
def replies (svc : Service) (lines : List String) : List String :=
  (lines.foldl (fun (st, out) l =>
    let (st', r) := handleLine svc "h1" st l
    (st', out ++ [r.compress])) ((none : Option svc.State), [])).2

#guard replies Booking.service ["{\"$hello\":{}}"] == ["{\"ok\":{\"specHash\":\"h1\"}}"]
-- The reset answers the rows of each table; operations answer by `Op.Resp`.
#guard replies Booking.service [
    "{\"$reset\":3}",
    "{\"$tag\":\"add\",\"seats\":2}",
    "{\"$tag\":\"take\",\"id\":0}",
    "{\"$tag\":\"add\",\"seats\":2}",
    "{\"$tag\":\"take\",\"id\":1}",
    "{\"$tag\":\"get\",\"id\":0}"] ==
  ["{\"ok\":{\"Booking.Slot\":0}}", "{\"ok\":0}", "{\"ok\":null}", "{\"ok\":1}", "{\"error\":\"full\"}",
   "{\"ok\":{\"id\":0,\"seats\":2,\"taken\":true}}"]
-- An argument that breaks an entity's rule is the spec's invalidInput.
#guard replies Booking.service ["{\"$reset\":3}", "{\"$tag\":\"add\",\"seats\":6}"] ==
  ["{\"ok\":{\"Booking.Slot\":0}}", "{\"error\":\"invalidInput\"}"]
-- Malformed messages and a missing reset are protocol errors.
#guard (replies Booking.service ["{\"$tag\":\"add\",\"seats\":1}"]).all (·.startsWith "{\"protocolError\"")
#guard (replies Booking.service ["{\"$reset\":3}", "{\"$tag\":\"nope\"}"]).getLast!.startsWith "{\"protocolError\""
#guard (replies Booking.service ["{\"$reset\":21}"]).all (·.startsWith "{\"protocolError\"")
#guard (replies Booking.service ["not json"]).all (·.startsWith "{\"protocolError\"")
-- Rows a config makes are counted in the reset answer.
#guard replies Shelf.service ["{\"$reset\":[2,3]}"] ==
  ["{\"ok\":{\"Shelf.Pick\":0,\"Shelf.Row\":2}}"]

end ServeTest

namespace ServeTest

/-! `$observe` and `$decode`, on a service whose answer is not unique. -/

-- Either showable item is a fine answer to `next`; a shown or hidden one is not.
#guard (replies Pick.service [
    "{\"$reset\":null}",
    "{\"$tag\":\"add\",\"hidden\":false}",
    "{\"$tag\":\"add\",\"hidden\":false}",
    "{\"$tag\":\"add\",\"hidden\":true}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":1}}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":1}}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":2}}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":0}}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"error\":\"empty\"}}"]).drop 4 ==
  ["{\"ok\":{\"broken\":[]}}",
   "{\"rejected\":\"no answer the spec allows; it allows [{\\\"ok\\\":0}]\"}",
   "{\"rejected\":\"no answer the spec allows; it allows [{\\\"ok\\\":0}]\"}",
   "{\"ok\":{\"broken\":[]}}",
   "{\"ok\":{\"broken\":[]}}"]
-- Decoding only: the state does not move.
def decodeReplies : List String := (replies Pick.service [
    "{\"$reset\":null}",
    "{\"$decode\":{\"$tag\":\"add\",\"hidden\":true}}",
    "{\"$decode\":{\"$tag\":\"add\"}}",
    "{\"$tag\":\"get\",\"id\":0}"]).drop 1
#guard decodeReplies[0]! == "{\"ok\":null}"
#guard decodeReplies[1]!.startsWith "{\"protocolError\""
#guard decodeReplies[2]! == "{\"error\":\"notFound\"}"

end ServeTest

namespace ServeTest

/-! A hunt-only invariant: the hunt looks for it, the Go tests do not see it. -/

-- The holey spec breaks it, and $observe does not report it.
#guard (replies { Pick.withHoles { showHidden := true } with
      invariants := [inv "P1 noHiddenShown" Pick.noHiddenShown (huntOnly := true)] } [
    "{\"$reset\":null}",
    "{\"$tag\":\"add\",\"hidden\":true}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":0}}"]).getLast! ==
  "{\"ok\":{\"broken\":[]}}"
-- Without huntOnly, the same answer is reported.
#guard (replies (Pick.withHoles { showHidden := true }) [
    "{\"$reset\":null}",
    "{\"$tag\":\"add\",\"hidden\":true}",
    "{\"$observe\":{\"$tag\":\"next\"},\"out\":{\"ok\":0}}"]).getLast! ==
  "{\"ok\":{\"broken\":[\"P1 noHiddenShown\"]}}"

end ServeTest
