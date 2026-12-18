import LeanGoSpec

/-!
A small notes service with a REST API of its own, for the tests of an existing
HTTP API (`@[api_routes]`): `next` answers the oldest unread note, or nothing
(a 204 on the wire) when every note is read. A note's title and tags may be
left out of a request, and an absent title is left out of the answer. The text
is stored trimmed and must not be blank; a tag has no comma, and a note has at
most ten.
-/

namespace Notes

open LeanGoSpec

/-- A note's text: not blank once trimmed. -/
structure Text where
  val : String
  notBlank : 1 ≤ (Str.trim val).length
  max : val.length ≤ 200
  deriving Api

structure Tag where
  val : String
  min : 1 ≤ val.length
  max : val.length ≤ 20
  noComma : Str.NoneOf val ","
  deriving Api

structure Tags where
  val : List Tag
  max : val.length ≤ 10
  deriving Api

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
  | add (text : Text) (title : Optional String) (tags : Optional Tags)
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
    let tags := (tags.val.map (·.val.map (·.val))).getD []
    let (t, id) := s.notes.insert ⟨Str.trim text.val, title, tags, false⟩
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
