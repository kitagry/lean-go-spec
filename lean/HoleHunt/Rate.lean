import HoleHunt.Common
open Reservation Plausible

/-- Checks one invariant (by index) along the whole run. -/
def invHolds (i : Nat) (s : State) : Bool :=
  match i with
  | 1 => decide (seatsWithinCapacity s)
  | 2 => decide (refundOnlyPaid s)
  | 3 => decide (refundAtMostOnce s)
  | 4 => decide (cancelledNeverPaid s)
  | _ => decide (Inv s)

-- `NamedBinder` is what the `plausible` tactic inserts; `checkIO` needs it written out.
abbrev naiveProp (step : Step) (i : Nat) : Prop :=
  NamedBinder "cap" <| ∀ (cap : Nat), NamedBinder "ops" <| ∀ (ops : List Op),
    holdsAlong (invHolds i) step cap ops = true

abbrev tunedProp (step : Step) (i : Nat) : Prop :=
  NamedBinder "cap" <| ∀ (cap : SmallCap), NamedBinder "ops" <| ∀ (ops : TunedOps),
    holdsAlong (invHolds i) step cap.val ops.ops = true

/-- Runs `runs` seeds; returns (#found, total ms). -/
def rate (p : Prop) [Testable p] (cfg : Configuration) (runs : Nat) : IO (Nat × Nat) := do
  let mut found := 0
  let t0 ← IO.monoMsNow
  for seed in [0:runs] do
    let r ← Testable.checkIO p { cfg with randomSeed := some (seed + 1), quiet := true }
    if r.isFailure then found := found + 1
  let t1 ← IO.monoMsNow
  return (found, t1 - t0)
