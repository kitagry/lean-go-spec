import Reservation
import HoleHunt.Holey
import Plausible
open Reservation Plausible

/-! Plausible instances live here so the reference model does not depend on Plausible. -/

deriving instance Arbitrary for Op

instance : Shrinkable Op where
  shrink
    | .create n => (Shrinkable.shrink n).map .create
    | .confirm n => (Shrinkable.shrink n).map .confirm
    | .cancel n => (Shrinkable.shrink n).map .cancel
    | .refund n => (Shrinkable.shrink n).map .refund
    | .get n => (Shrinkable.shrink n).map .get

instance : SampleableExt Op := SampleableExt.selfContained

/-- True when every state along the run satisfies `p`. -/
def holdsAlong (p : State → Bool) (step : Step) (cap : Nat) (ops : List Op) : Bool :=
  match Capacity.mk? cap with
  | none => true
  | some c => (trace step (State.init c) ops).all p

/-- True when every state along the run satisfies the invariant. -/
def allInv : Step → Nat → List Op → Bool := holdsAlong fun s => decide (Inv s)

/-- Ops whose arguments stay in the domain that matters: seats within the
`Seats` bounds (plus one invalid value on each side) and ids of the first few
reservations. This is what a generator derived from the spec would have to know. -/
structure TunedOps where
  ops : List Op
  deriving Repr

def genTunedOp : Gen Op := do
  let seats ← Gen.choose Nat 0 (maxSeatsPerReservation + 1) (by decide)
  let id ← Gen.choose Nat 0 3 (by decide)
  let kind ← Gen.choose Nat 0 4 (by decide)
  return match kind.val with
    | 0 => .create seats.val
    | 1 => .confirm id.val
    | 2 => .cancel id.val
    | 3 => .refund id.val
    | _ => .get id.val

instance : Shrinkable TunedOps where
  shrink t := (Shrinkable.shrink t.ops).map TunedOps.mk

instance : Arbitrary TunedOps where
  arbitrary := return ⟨← Gen.listOf genTunedOp⟩

/-- Small capacities make overbooking reachable with few creates. -/
structure SmallCap where
  val : Nat
  deriving Repr

def genSmallCap : Gen Nat := return (← Gen.choose Nat 0 20 (by decide)).val

instance : Shrinkable SmallCap where
  shrink c := (Shrinkable.shrink c.val).map SmallCap.mk

instance : Arbitrary SmallCap where
  arbitrary := return ⟨← genSmallCap⟩

/-- Capacity and ops as one value, so shrinking works on both together. With two
nested `∀`s Plausible regenerates the inner ops while shrinking the outer cap. -/
structure Scenario where
  cap : Nat
  ops : List Op
  deriving Repr

instance : Shrinkable Scenario where
  shrink sc :=
    (Shrinkable.shrink sc.ops).map (⟨sc.cap, ·⟩) ++ (Shrinkable.shrink sc.cap).map (⟨·, sc.ops⟩)

instance : Arbitrary Scenario where
  arbitrary := return ⟨← genSmallCap, ← Gen.listOf genTunedOp⟩
