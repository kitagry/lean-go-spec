import LeanGoSpec

/-!
A small single service for the library's own checks: a table whose rows the
operations create, `Ref`s to them, an entity with rules, a plain structure
argument and a config. `Holes.retake` opens a hole the hunt must find.
-/

namespace Booking

open LeanGoSpec

def maxSeats : Nat := 5

structure Seats where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxSeats
  deriving Api

structure Capacity where
  val : Nat
  h : val ≤ 20
  deriving Api

structure Slot where
  seats : Seats
  taken : Bool

/-- A plain structure argument (no rules). -/
structure Note where
  n : Nat
  deriving Api

structure State where
  capacity : Capacity
  slots : Table Slot
  /-- Seats taken so far, kept apart from the slots (and so able to disagree). -/
  used : Nat

inductive Err where
  | invalidInput
  | notFound
  | full
  | taken
  deriving Api

structure SlotView where
  id : Ref Slot
  seats : Seats
  taken : Bool
  deriving Api

inductive Op where
  | add (seats : Seats)
  | take (id : Ref Slot)
  | get (id : Ref Slot)
  | note (n : Note)
  deriving Api

abbrev Op.Resp : Op → Type
  | .add _ => Ref Slot
  | .get _ => SlotView
  | _ => Unit

structure Holes where
  /-- A taken slot can be taken again, and its seats count twice. -/
  retake : Bool := false

def step (h : Holes) (s : State) : (op : Op) → Except Err (State × op.Resp)
  | .add seats =>
    let (t, id) := s.slots.insert ⟨seats, false⟩
    return ({ s with slots := t }, id)
  | .take id => do
    let sl ← (s.slots.find id).orThrow .notFound
    if sl.taken && !h.retake then throw .taken
    if s.used + sl.seats.val > s.capacity.val then throw .full
    return ({ s with slots := s.slots.set id { sl with taken := true },
                     used := s.used + sl.seats.val }, ())
  | .get id => do
    let sl ← (s.slots.find id).orThrow .notFound
    return (s, ⟨id, sl.seats, sl.taken⟩)
  | .note _ => return (s, ())

/-- B1: the seats counted as used are the seats of the taken slots. -/
def usedMatches (s : State) : Bool :=
  s.used == s.slots.rows.foldl (fun n sl => if sl.taken then n + sl.seats.val else n) 0

def withHoles (h : Holes) : Service where
  name := "booking"
  Config := Capacity
  State := State
  init c := ⟨c, .empty, 0⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step h
  invariants := [inv "B1 usedMatches" usedMatches]

@[api_service] def service : Service := withHoles {}

end Booking
