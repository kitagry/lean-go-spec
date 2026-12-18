import LeanGoSpec

/-!
A small notes service with a REST API of its own, for the tests of an existing
HTTP API (`@[api_routes]`): `next` answers the oldest unread note, or nothing
(a 204 on the wire) when every note is read. A note's title and tags may be
left out of a request, and an absent title is left out of the answer. The text
is stored trimmed and must not be blank; a tag has no comma, and a note has at
most ten. A note has a version the server makes (an `Echo`): `get` shows it,
and `edit` takes it back, failing with `conflict` unless it is the current one;
an edit makes a new version, unlike any the note had.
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
  /-- The current version, once an answer showed it. -/
  version : Option Echo := none
  /-- Every version the note has had: a new one is none of them. -/
  used : List Echo := []

structure State where
  notes : Table Note
  /-- How many versions answers have shown, to name a new one in `candidates`. -/
  issued : Nat := 0

inductive Err where
  | invalidInput
  | notFound
  | conflict
  deriving Api

structure NoteView where
  id : Ref Note
  text : String
  title : Optional String
  tags : List String
  read : Bool
  version : Echo
  deriving Api

inductive Op where
  | add (text : Text) (title : Optional String) (tags : Optional Tags)
  | get (id : Ref Note)
  /-- The oldest unread note, now read; none when every note is read. -/
  | next
  /-- Replace the text, if `version` is the note's current one. -/
  | edit (id : Ref Note) (text : Text) (version : Echo)
  deriving Api

abbrev Op.Resp : Op → Type
  | .add .. => Ref Note
  | .get _ => NoteView
  | .next => Option (Ref Note)
  | .edit .. => Unit

/-- `get` shows the note's version, which the server makes: the choice is it. -/
abbrev Op.Choice : Op → Type
  | .get _ => Echo
  | _ => Unit

def ids (s : State) : List (Ref Note) := (List.range s.notes.size).map (⟨·⟩)

/-- The version a `get` would show: the current one, or a new one, `v<n>`. -/
def nextVersion (s : State) (id : Ref Note) : Echo :=
  match (s.notes.find id).bind (·.version) with
  | some v => v
  | none => ⟨s!"v{s.issued}"⟩

/-- `get` of note `n` showing version `c`: a note whose version no answer showed
yet takes `c` unless it had it, and the state keeps it. `none` when the spec
does not allow `c`. -/
def showVersion (s : State) (id : Ref Note) (n : Note) (c : Echo) : Option (State × NoteView) :=
  let view : NoteView := ⟨id, n.text, n.title, n.tags, n.read, c⟩
  match n.version with
  | some v => if c == v then some (s, view) else none
  | none =>
    if n.used.contains c then none
    else
      let n' := { n with version := some c, used := c :: n.used }
      some ({ s with notes := s.notes.set id n', issued := s.issued + 1 }, view)

def step (s : State) : (op : Op) → Except Err (State × op.Resp)
  | .add text title tags => do
    let tags := (tags.val.map (·.val.map (·.val))).getD []
    let (t, id) := s.notes.insert { text := Str.trim text.val, title, tags, read := false }
    return ({ s with notes := t }, id)
  | .get id => do
    let n ← (s.notes.find id).orThrow .notFound
    -- The spec's own answer (a model run as a Handler) shows the version
    -- `candidates` names, so a later edit can send it back.
    let v := nextVersion s id
    return (showVersion s id n v).getD (s, ⟨id, n.text, n.title, n.tags, n.read, v⟩)
  | .next =>
    match (ids s).findSome? (fun id => (s.notes.find id).filter (!·.read) |>.map (id, ·)) with
    | some (id, n) => .ok ({ s with notes := s.notes.set id { n with read := true } }, some id)
    | none => .ok (s, none)
  | .edit id text version => do
    let n ← (s.notes.find id).orThrow .notFound
    -- A version no answer showed cannot be the current one: the client has not seen it.
    unless n.version == some version do throw .conflict
    return ({ s with notes := s.notes.set id { n with text := Str.trim text.val, version := none } }, ())

/-- The answers the spec allows: `get` of a note whose version no answer showed
yet may show any version the note has not had, and the state keeps it. -/
def stepWith (s : State) : (op : Op) → op.Choice → Option (Except Err (State × op.Resp))
  | .get id, c =>
    match s.notes.find id with
    | none => some (.error .notFound)
    | some n => (showVersion s id n c).map .ok
  | .add text title tags, () => some (step s (.add text title tags))
  | .next, () => some (step s .next)
  | .edit id text version, () => some (step s (.edit id text version))

@[api_service]
def service : Service where
  name := "notes"
  Config := Unit
  State := State
  init _ := { notes := .empty }
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step
  Choice := Op.Choice
  stepWith := some stepWith
  candidates s
    | .get id => [nextVersion s id]
    | .add .. | .next | .edit .. => [()]
  reveal
    | .get _, view => some view.version
    | _, _ => none

@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "add", path := "/notes", ok := 201 },
    { op := "get", method := .get, path := "/notes/{id}" },
    { op := "next", path := "/notes/next", empty := some 204 },
    { op := "edit", method := .put, path := "/notes/{id}" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("conflict", 409)]
  idBase := 1
  lenient := true
  ignoreKeys := ["self"]
  nullAsAbsent := true
  reset := some "/reset"

end Notes
