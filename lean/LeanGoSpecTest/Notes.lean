import LeanGoSpec

/-!
A small notes service with a REST API of its own, for the tests of an existing
HTTP API (`@[api_routes]`): `next` answers the oldest unread note, or nothing
(a 204 on the wire) when every note is read. A note's title and tags may be
left out of a request, and an absent title is left out of the answer.
-/

namespace Notes

open LeanGoSpec

structure Note where
  text : String
  title : Optional String
  tags : List String
  read : Bool

structure State where
  notes : Table Note

inductive Err where
  | invalidInput
  | notFound
  deriving Api

structure NoteView where
  id : Ref Note
  text : String
  title : Optional String
  tags : List String
  read : Bool
  deriving Api

inductive Op where
  | add (text : String) (title : Optional String) (tags : Optional (List String))
  | get (id : Ref Note)
  /-- The oldest unread note, now read; none when every note is read. -/
  | next
  deriving Api

abbrev Op.Resp : Op → Type
  | .add .. => Ref Note
  | .get _ => NoteView
  | .next => Option (Ref Note)

def ids (s : State) : List (Ref Note) := (List.range s.notes.size).map (⟨·⟩)

def step (s : State) : (op : Op) → Except Err (State × op.Resp)
  | .add text title tags => do
    let (t, id) := s.notes.insert ⟨text, title, tags.val.getD [], false⟩
    return (⟨t⟩, id)
  | .get id => do
    let n ← (s.notes.find id).orThrow .notFound
    return (s, ⟨id, n.text, n.title, n.tags, n.read⟩)
  | .next =>
    match (ids s).findSome? (fun id => (s.notes.find id).filter (!·.read) |>.map (id, ·)) with
    | some (id, n) => .ok (⟨s.notes.set id { n with read := true }⟩, some id)
    | none => .ok (s, none)

@[api_service]
def service : Service where
  name := "notes"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step

@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "add", path := "/notes", ok := 201 },
    { op := "get", method := .get, path := "/notes/{id}" },
    { op := "next", path := "/notes/next", empty := some 204 } ]
  errors := [("invalidInput", 400), ("notFound", 404)]
  idBase := 1
  lenient := true
  ignoreKeys := ["self"]
  nullAsAbsent := true

end Notes
