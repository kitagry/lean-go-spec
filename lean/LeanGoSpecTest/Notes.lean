import LeanGoSpec

/-!
A small notes service with a REST API of its own, for the tests of an existing
HTTP API (`@[api_routes]`): `next` answers the oldest unread note without a
muted tag (the config's), or nothing (a 204 on the wire) when there is none. A
note's title and tags may be left out of a request, and an absent title is left
out of the answer. The text is stored trimmed and must not be blank; a tag is
one word of 2 to 20 letters (no comma, no space), and a note has at most ten. A note has a version the server makes (an `Echo`): `get` shows it,
and `edit` takes it back, failing with `conflict` unless it is the current one;
an edit makes a new version, unlike any the note had.

The notes keep time (`Service.clock`): `snooze` hides a note from `next` for some
minutes, and `next` answers at most `perDay` notes a day, days beginning at
04:00 in Tokyo.
-/

namespace Notes

open LeanGoSpec

/-- A note's text: not blank once trimmed. -/
structure Text where
  val : String
  notBlank : 1 ≤ (Str.trim val).length
  max : (Str.trim val).length ≤ 200
  deriving Api

/-- One word: no comma, no space. -/
structure Tag where
  val : String
  min : 2 ≤ val.length
  max : val.length ≤ 20
  noComma : Str.NoneOf val ","
  noSpace : Str.NoneOf val " \t　"
  deriving Api

structure Tags where
  val : List Tag
  max : val.length ≤ 10
  deriving Api

/-- How long a snooze lasts. -/
structure Minutes where
  val : Nat
  min : 1 ≤ val
  max : val ≤ 1440
  deriving Api

/-- How many notes `next` answers in a day. -/
structure PerDay where
  val : Nat
  min : 1 ≤ val
  max : val ≤ 5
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
  /-- Until when a snooze hides it from `next`. -/
  remindAt : Option Time := none

/-- The config: notes with one of these tags never come up in `next`. -/
structure Prefs where
  muted : List Tag
  perDay : PerDay
  deriving Api

structure State where
  notes : Table Note
  muted : List String := []
  /-- How many versions answers have shown, to name a new one in `candidates`. -/
  issued : Nat := 0
  now : Time
  perDay : Nat
  /-- Notes `next` answered on the day `day`. -/
  shown : Nat := 0
  day : Int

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
  remindAt : Optional Time
  deriving Api, DecidableEq

inductive Op where
  | add (text : Text) (title : Optional String) (tags : Optional Tags)
  | get (id : Ref Note)
  /-- The oldest unread note without a muted tag, now read; none when there is none. -/
  | next
  /-- Replace the text, if `version` is the note's current one. -/
  | edit (id : Ref Note) (text : Text) (version : Echo)
  /-- Hide the note from `next` for `minutes`, unread again. -/
  | snooze (id : Ref Note) (minutes : Minutes)
  deriving Api

abbrev Op.Resp : Op → Type
  | .add .. => Ref Note
  | .get _ => NoteView
  | .next => Option (Ref Note)
  | .edit .. => Unit
  | .snooze .. => Unit

instance (op : Op) : DecidableEq op.Resp := by cases op <;> exact inferInstance

/-- `get` shows the note's version, which the server makes: the choice is it. -/
abbrev Op.Choice : Op → Type
  | .get _ => Echo
  | _ => Unit

def ids (s : State) : List (Ref Note) := (List.range s.notes.size).map (⟨·⟩)

/-- The day `t` falls in: days begin at 04:00 in Tokyo. -/
def dayOf (t : Time) : Int := t.dayIndex (offset := 9 * 3600) (dayStart := 4 * 3600)

/-- 2027-01-01T14:00:00Z, 23:00 in Tokyo: the notes start an hour before midnight there. -/
def start : Time := ⟨1798761600 + 14 * 3600⟩

/-- The version a `get` would show: the current one, or a new one, `v<n>`. -/
def nextVersion (s : State) (id : Ref Note) : Echo :=
  match (s.notes.find id).bind (·.version) with
  | some v => v
  | none => ⟨s!"v{s.issued}"⟩

/-- `get` of note `n` showing version `c`: a note whose version no answer showed
yet takes `c` unless it had it, and the state keeps it. `none` when the spec
does not allow `c`. -/
def showVersion (s : State) (id : Ref Note) (n : Note) (c : Echo) : Option (State × NoteView) :=
  let view : NoteView := ⟨id, n.text, n.title, n.tags, n.read, c, ⟨n.remindAt⟩⟩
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
    return (showVersion s id n v).getD (s, ⟨id, n.text, n.title, n.tags, n.read, v, ⟨n.remindAt⟩⟩)
  | .next =>
    let d := dayOf s.now
    let shown := if d = s.day then s.shown else 0
    let due (n : Note) := n.remindAt.all (· ≤ s.now)
    if shown ≥ s.perDay then .ok (s, none) else
    match (ids s).findSome? (fun id => (s.notes.find id).filter (fun n => !n.read && due n && !n.tags.any s.muted.contains) |>.map (id, ·)) with
    | some (id, n) =>
      .ok ({ s with notes := s.notes.set id { n with read := true }, shown := shown + 1, day := d }, some id)
    | none => .ok (s, none)
  | .snooze id m => do
    let n ← (s.notes.find id).orThrow .notFound
    return ({ s with notes := s.notes.set id { n with read := false, remindAt := some (s.now.addMinutes m.val) } }, ())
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
  | .snooze id m, () => some (step s (.snooze id m))

@[api_service]
def service : Service where
  name := "notes"
  Config := Prefs
  State := State
  init c := { notes := .empty, muted := c.muted.map (·.val), now := start, perDay := c.perDay.val,
               day := dayOf start }
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step
  Choice := Op.Choice
  stepWith := some stepWith
  candidates s
    | .get id => [nextVersion s id]
    | .add .. | .next | .edit .. | .snooze .. => [()]
  reveal
    | .get _, view => some view.version
    | _, _ => none
  answerEq _ a b := decide (a = b)
  clock := some { now := (·.now), advance := fun s d => { s with now := s.now + d } }

/-- A version `get` shows is its choice. -/
theorem showVersion_version {s : State} {id : Ref Note} {n : Note} {c : Echo} {t : State}
    {v : NoteView} (h : showVersion s id n c = some (t, v)) : v.version = c := by
  unfold showVersion at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- `get`'s version cannot be listed (the server makes it), but the answer
shows it; the other operations' one choice is listed. -/
theorem revealCovers : service.RevealCovers := by
  unfold Service.RevealCovers
  simp only [service]
  intro s op c o h
  cases op with
  | get id =>
    simp only [stepWith] at h
    split at h
    · -- Not found: whatever the choice, as the candidate's.
      left
      refine ⟨nextVersion s id, List.mem_singleton.mpr rfl, ?_⟩
      simp only [stepWith, *]
    · rename_i n _
      right
      cases hv : showVersion s id n c with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨t, v⟩ := p
        simp only [hv, Option.map_some, Option.some.injEq] at h
        subst h
        intro r' heq
        have : v = r' := of_decide_eq_true heq
        subst this
        exact congrArg some (showVersion_version hv)
  | add text title tags => cases c; exact .inl ⟨(), List.mem_singleton.mpr rfl, h⟩
  | next => cases c; exact .inl ⟨(), List.mem_singleton.mpr rfl, h⟩
  | edit id text version => cases c; exact .inl ⟨(), List.mem_singleton.mpr rfl, h⟩
  | snooze id m => cases c; exact .inl ⟨(), List.mem_singleton.mpr rfl, h⟩

@[check_iff] theorem check_iff (s : service.State) (op : service.Op)
    (out : Except service.Error (service.Resp op)) :
    (service.checkBuiltin s op out).isSome ↔ ∃ s', service.Allowed s op out s' :=
  Service.checkBuiltin_iff_of_reveal service revealCovers s op out

@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "add", path := "/notes", ok := 201 },
    { op := "get", method := .get, path := "/notes/{id}" },
    { op := "next", path := "/notes/next", empty := some 204 },
    { op := "edit", method := .put, path := "/notes/{id}" },
    { op := "snooze", path := "/notes/{id}/snooze" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("conflict", 409)]
  idBase := 1
  lenient := true
  ignoreKeys := ["self"]
  nullAsAbsent := true
  reset := some "/reset"
  advance := some "/test/clock"

end Notes
