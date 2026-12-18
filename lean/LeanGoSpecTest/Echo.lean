import LeanGoSpecTest.Notes
import LeanGoSpecTest.Serve
import LeanGoSpec.Hunt

/-! `Echo`: a value the server makes, which the spec learns from an answer and
an argument sends back. -/

namespace EchoTest

open LeanGoSpec LeanGoSpec.Hunt

derive_hunt_gens Notes.service

/-- Breaks once an edit succeeds: its version is then forgotten until a `get`. -/
def neverEdited (s : Notes.State) : Bool :=
  s.notes.rows.all fun n => n.version.isSome || n.used.isEmpty

/-- Breaks once an edit succeeds with the fourth version shown (`v3`). -/
def neverEditedAtV3 (s : Notes.State) : Bool :=
  s.notes.rows.all fun n => !(n.version.isNone && n.used.head? == some ⟨"v3"⟩)

-- The hunt sends back versions past the third too.
#guard (huntSeed Notes.service.chooser (withChoices (hunt_gens% Notes.service))
  [inv "neverEditedAtV3" neverEditedAtV3] 1000 1).isSome

-- The hunt sends back the versions `candidates` named (v0, v1, ...), so an edit succeeds.
#guard (huntSeed Notes.service.chooser (withChoices (hunt_gens% Notes.service))
  [inv "neverEdited" neverEdited] 1000 1).isSome

-- The model learns the server's version from get, takes it back in edit, and
-- refuses a stale one; a new version must be one the note has not had.
#guard (ServeTest.replies Notes.service [
    "{\"$reset\":{\"muted\":[],\"perDay\":5}}",
    "{\"$tag\":\"add\",\"text\":\"a\"}",
    "{\"$observe\":{\"$tag\":\"get\",\"id\":0},\"out\":{\"ok\":{\"id\":0,\"text\":\"a\",\"tags\":[],\"read\":false,\"version\":\"x1\"}}}",
    "{\"$tag\":\"edit\",\"id\":0,\"text\":\"b\",\"version\":\"x0\"}",
    "{\"$tag\":\"edit\",\"id\":0,\"text\":\"b\",\"version\":\"x1\"}",
    "{\"$observe\":{\"$tag\":\"get\",\"id\":0},\"out\":{\"ok\":{\"id\":0,\"text\":\"b\",\"tags\":[],\"read\":false,\"version\":\"x1\"}}}"
  ]).drop 2 ==
  ["{\"ok\":{\"broken\":[]}}", "{\"error\":\"conflict\"}", "{\"ok\":null}",
   "{\"rejected\":\"no answer the spec allows; it allows [{\\\"ok\\\":{\\\"id\\\":0,\\\"read\\\":false,\\\"tags\\\":[],\\\"text\\\":\\\"b\\\",\\\"version\\\":\\\"v1\\\"}}]\"}"]

-- The model run as a Handler (plain operations) answers a version of its own and
-- keeps it, so an edit that sends it back succeeds, and a second one conflicts.
#guard (ServeTest.replies Notes.service [
    "{\"$reset\":{\"muted\":[],\"perDay\":5}}",
    "{\"$tag\":\"add\",\"text\":\"a\"}",
    "{\"$tag\":\"get\",\"id\":0}",
    "{\"$tag\":\"edit\",\"id\":0,\"text\":\"b\",\"version\":\"v0\"}",
    "{\"$tag\":\"edit\",\"id\":0,\"text\":\"c\",\"version\":\"v0\"}",
    "{\"$tag\":\"get\",\"id\":0}"
  ]).drop 2 ==
  ["{\"ok\":{\"id\":0,\"read\":false,\"tags\":[],\"text\":\"a\",\"version\":\"v0\"}}", "{\"ok\":null}",
   "{\"error\":\"conflict\"}",
   "{\"ok\":{\"id\":0,\"read\":false,\"tags\":[],\"text\":\"b\",\"version\":\"v1\"}}"]

/-- info: Notes.service: checked by the library (reveal, then the candidates); proved by [Notes.check_iff] -/
#guard_msgs in
#check_spec Notes.service

end EchoTest
