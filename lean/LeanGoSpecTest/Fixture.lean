import LeanGoSpec

/-! A service that exercises the codegen paths the examples do not. -/

namespace Fixture

open LeanGoSpec

def maxName : Nat := 5

/-- A range given by two fields. -/
structure Window where
  lo : Nat
  hi : Nat
  ordered : lo ≤ hi
  bounded : hi < 100
  deriving Api

structure Name where
  s : String
  nonEmpty : s.length ≠ 0
  short : s.length ≤ maxName
  deriving Api

structure Item where
  name : Name
  window : Window
  total : Nat
  tags : List String
  note : Option String
  deriving Api

inductive Err | invalidInput
  deriving Api

inductive Op
  | put (name : Name) (window : Window)
  | list
  /-- The names of the items `ids` and `one` point at that exist, in order. -/
  | pick (ids : List (Ref Item)) (one : Option (Ref Item))
  /-- How many items there are, under a name Go does not allow (`size'`). -/
  | size' (verbose? : Bool)
  deriving Api

abbrev Op.Resp : Op → Type
  | .put .. => Ref Item
  | .list => List Item
  | .pick .. => List Name
  | .size' _ => Nat

def step (s : List Item) : (op : Op) → Except Err (List Item × op.Resp)
  | .put name window => return (s ++ [⟨name, window, 0, [], none⟩], ⟨s.length⟩)
  | .list => return (s, s)
  | .size' _ => return (s, s.length)
  | .pick ids one => return (s, (ids ++ one.toList).filterMap fun r => (s[r.idx]?).map (·.name))

@[api_service]
def service : Service where
  name := "fixture"
  Config := Unit
  State := List Item
  init _ := []
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step

end Fixture
