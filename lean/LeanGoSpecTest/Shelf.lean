import LeanGoSpec

/-!
A service whose rows exist from the start: the config lists the stock of each
row, and nothing creates rows later. The library's checks use it for the reset
answer (`$reset` tells how many rows the config made) and for drawing `Ref`s
into such a table. `Holes.overdraw` opens a hole.
-/

namespace Shelf

open LeanGoSpec

structure Count where
  val : Nat
  h : val ≤ 3
  deriving Api

structure Row where
  initial : Nat
  left : Nat

/-- A pick, by key, so that a caller can retry one (`System` checks). -/
structure Key where
  n : Nat
  deriving Api, DecidableEq

inductive PickStatus where
  | picked
  | empty
  deriving Api, DecidableEq

structure Pick where
  key : Key
  row : Ref Row
  status : PickStatus
  deriving Api

structure State where
  rows : Table Row
  picks : Table Pick

inductive Err where
  | invalidInput
  | notFound
  deriving Api

structure RowView where
  id : Ref Row
  initial : Nat
  left : Nat
  deriving Api

inductive Op where
  /-- Take one from a row, once per key. -/
  | pick (key : Key) (row : Ref Row)
  | rows
  deriving Api

abbrev Op.Resp : Op → Type
  | .pick .. => PickStatus
  | .rows => List RowView

structure Holes where
  /-- A pick of an empty row goes through. -/
  overdraw : Bool := false

def step (h : Holes) (s : State) : (op : Op) → Except Err (State × op.Resp)
  | .pick k r =>
    match s.picks.rows.find? (·.key = k) with
    | some p => return (s, p.status)
    | none => do
      let row ← (s.rows.find r).orThrow .notFound
      if row.left == 0 && !h.overdraw then
        return ({ s with picks := (s.picks.insert ⟨k, r, .empty⟩).1 }, .empty)
      else
        return ({ s with rows := s.rows.set r { row with left := row.left - 1 },
                         picks := (s.picks.insert ⟨k, r, .picked⟩).1 }, .picked)
  | .rows => return (s, s.rows.rows.zipIdx.map fun (row, i) => ⟨⟨i⟩, row.initial, row.left⟩)

/-- S1: a row gave out no more than it had. -/
def noOverdraw (s : State) : Bool :=
  (List.range s.rows.size).all fun i =>
    match s.rows.rows[i]? with
    | some row => (s.picks.rows.filter fun p => p.row.idx == i && p.status == .picked).length ≤ row.initial
    | none => true

def withHoles (h : Holes) : Service where
  name := "shelf"
  Config := List Count
  State := State
  init cs := ⟨⟨cs.map fun c => ⟨c.val, c.val⟩⟩, .empty⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step h
  invariants := [inv "S1 noOverdraw" noOverdraw]

@[api_service] def service : Service := withHoles {}

end Shelf
