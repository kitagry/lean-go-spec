import Lean.Data.Json

/-!
The JSON form shared by the Lean reference model and the generated Go code.

It is not Lean's derived `ToJson` form: that one mixes strings and objects in
one type and spells out argument names (`{"reservation":{"r":{...}}}`), which
Go's `encoding/json` cannot read without hand-written decoders. Here
- an inductive whose constructors take no arguments is a string,
- any other inductive is an object tagged by `"$tag"` with its arguments by name,
- a structure is an object of its fields, and an entity with one data field is
  that field's value.

Decoding tells a malformed message (`shape`) from a well-formed value that
breaks an entity's invariant (`invalid`): the reference CLI answers the first
with a protocol error and the second with the spec's `invalidInput`.
-/

namespace LeanGoSpec

open Lean

inductive DecodeError where
  | shape (msg : String)
  | invalid (msg : String)
  deriving Repr, BEq

class Api (α : Type) where
  enc : α → Json
  dec : Json → Except DecodeError α
  /-- The value of a key that is not there: `none` makes the key required. -/
  missing : Option α := none
  /-- Leave the key out of an object for this value (an absent `Optional`). -/
  absent : α → Bool := fun _ => false

def tagKey : String := "$tag"

def liftShape (r : Except String α) : Except DecodeError α :=
  r.mapError .shape

/-- Decode the member `k` of an object. A key that is not there is the type's
`missing` value, if it has one (an `Optional`). -/
def field [Api α] (j : Json) (k : String) : Except DecodeError α := do
  let v ← match j.getObjVal? k, (Api.missing : Option α) with
    | .ok v, _ => pure v
    | .error _, some a => return a
    | .error e, none => throw (.shape e)
  match Api.dec v with
  | .ok a => .ok a
  | .error (.shape m) => .error (.shape s!"{k}: {m}")
  | .error (.invalid m) => .error (.invalid s!"{k}: {m}")

def getTag (j : Json) : Except DecodeError String :=
  liftShape (j.getObjValAs? String tagKey)

/-- The object `j` has no key outside `keys`: a misspelled key is an error, not
silently ignored. The Go side rejects the same keys. -/
def onlyKeys (j : Json) (keys : List String) : Except DecodeError Unit := do
  let kvs ← liftShape j.getObj?
  for (k, _) in kvs.toArray do
    unless keys.contains k do throw (.shape s!"unknown key {k}")

/-- Numbers past what the Go side holds (`uint64` for `Nat`, `int64` for `Int`)
break a rule of the value rather than its shape: Lean would take them, Go
cannot, and the two answer `invalidInput` alike. -/
def natLimit : Nat := 2 ^ 64

instance : Api Nat where
  enc n := toJson n
  dec j := do
    let n : Nat ← liftShape (fromJson? j)
    if n < natLimit then return n else throw (.invalid s!"{n} does not fit Go's uint64")

instance : Api Int where
  enc n := toJson n
  dec j := do
    let n : Int ← liftShape (fromJson? j)
    if -(2 ^ 63 : Int) ≤ n && n < 2 ^ 63 then return n
    else throw (.invalid s!"{n} does not fit Go's int64")

instance : Api String where
  enc s := toJson s
  dec j := liftShape (fromJson? j)

instance : Api Bool where
  enc b := toJson b
  dec j := liftShape (fromJson? j)

instance : Api Unit where
  enc _ := .null
  dec
    | .null => .ok ()
    | j => .error (.shape s!"expected null, got {j.compress}")

instance [Api α] : Api (List α) where
  enc xs := .arr (xs.map Api.enc).toArray
  dec j := do
    let arr ← liftShape j.getArr?
    arr.toList.mapM Api.dec

instance [Api α] : Api (Option α) where
  enc
    | none => .null
    | some a => Api.enc a
  dec
    | .null => .ok none
    | j => some <$> Api.dec j

/-- The member `k` of an object for `a`, unless `a` is left out (`Api.absent`). -/
def member [Api α] (k : String) (a : α) : Option (String × Json) :=
  if Api.absent a then none else some (k, Api.enc a)

/-- An object of the members that are not left out. -/
def objOf (ms : List (Option (String × Json))) : Json := Json.mkObj ms.reduceOption

/-- A value whose key may be left out of a JSON object: `none` is the key not
there. `null` is not `none` (it is malformed, unless `α` takes it); an
`Option α` is the other way round, a key that must be there and may be `null`. -/
structure Optional (α : Type) where
  val : Option α
  deriving Repr, BEq, DecidableEq, Inhabited

instance [Api α] : Api (Optional α) where
  enc o := match o.val with
    | some a => Api.enc a
    | none => .null
  dec
    | .null => .error (.shape "null for a key that may only be left out")
    | j => (⟨some ·⟩) <$> Api.dec j
  missing := some ⟨none⟩
  absent o := o.val.isNone

/-- A pair is a two-element array (a system's config: the caller's and the callees'). -/
instance [Api α] [Api β] : Api (α × β) where
  enc p := .arr #[Api.enc p.1, Api.enc p.2]
  dec j := do
    let arr ← liftShape j.getArr?
    match arr.toList with
    | [a, b] => return (← Api.dec a, ← Api.dec b)
    | _ => .error (.shape "expected a pair")

end LeanGoSpec
