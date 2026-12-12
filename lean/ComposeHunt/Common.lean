import Compose
import Plausible
open Compose Plausible

/-! Plausible instances live here so the reference model does not depend on Plausible. -/

deriving instance Arbitrary for Op
deriving instance Arbitrary for Event

instance : Shrinkable Op where
  shrink
    | .create n => (Shrinkable.shrink n).map .create
    | .confirm n => (Shrinkable.shrink n).map .confirm
    | .cancel n => (Shrinkable.shrink n).map .cancel
    | .refund n => (Shrinkable.shrink n).map .refund
    | .get n => (Shrinkable.shrink n).map .get

instance : Shrinkable Event where
  shrink
    | .user op => (Shrinkable.shrink op).map .user
    | .deliver i => (Shrinkable.shrink i).map .deliver
    | .drop i => (Shrinkable.shrink i).map .drop
    | .dup i => (Shrinkable.shrink i).map .dup
    | .retry i => (Shrinkable.shrink i).map .retry
    | .crash i => (Shrinkable.shrink i).map .crash

instance : SampleableExt Event := SampleableExt.selfContained

/-- Which invariant to check: 1..3 for J1..J3, anything else for all of them. -/
def invHolds (i : Nat) (s : State) : Bool :=
  match i with
  | 1 => decide (atMostOneCharge s)
  | 2 => decide (chargedOnlyIfPaid s)
  | 3 => decide (confirmedIsCharged s)
  | _ => decide (Inv s)

def holdsAlong (p : State → Bool) (h : Holes) (evs : List Event) : Bool :=
  (trace h .init evs).all p

/-- Weights per event kind for the tuned generator. -/
structure Mix where
  user : Nat := 4
  deliver : Nat := 4
  drop : Nat := 1
  dup : Nat := 1
  retry : Nat := 1
  crash : Nat := 1
  deriving Repr

/-- The domain that matters, as a spec-derived generator would know it: amounts
around the valid range, reservation ids that exist (references), message
indices within a small network. -/
def genEvent (m : Mix) : Gen Event := do
  let id := (← Gen.choose Nat 0 2 (by decide)).val
  let i := (← Gen.choose Nat 0 3 (by decide)).val
  let amount := (← Gen.choose Nat 0 2 (by decide)).val
  let total := m.user + m.deliver + m.drop + m.dup + m.retry + m.crash
  let k := (← Gen.choose Nat 0 (total - 1) (by omega)).val
  let user : Gen Event := do
    let op := (← Gen.choose Nat 0 4 (by decide)).val
    return .user <| match op with
      | 0 => .create amount
      | 1 => .confirm id
      | 2 => .cancel id
      | 3 => .refund id
      | _ => .get id
  if k < m.user then user
  else if k < m.user + m.deliver then return .deliver i
  else if k < m.user + m.deliver + m.drop then return .drop i
  else if k < m.user + m.deliver + m.drop + m.dup then return .dup i
  else if k < m.user + m.deliver + m.drop + m.dup + m.retry then return .retry id
  else return .crash id

/-- The whole run as one value (phase 0: nested `∀`s break shrinking). -/
structure Scenario (m : Mix) where
  evs : List Event
  deriving Repr

instance : Shrinkable (Scenario m) where
  shrink sc := (Shrinkable.shrink sc.evs).map Scenario.mk

instance : Arbitrary (Scenario m) where
  arbitrary := return ⟨← Gen.listOf (genEvent m)⟩

abbrev Tuned := Scenario {}
