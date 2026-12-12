import ComposeHunt.Common
open Compose Plausible

-- `NamedBinder` is what the `plausible` tactic inserts; `checkIO` needs it written out.
abbrev naiveProp (h : Holes) (i : Nat) : Prop :=
  NamedBinder "evs" <| ∀ (evs : List Event), holdsAlong (invHolds i) h evs = true

abbrev tunedProp (m : Mix) (h : Holes) (i : Nat) : Prop :=
  NamedBinder "sc" <| ∀ (sc : Scenario m), holdsAlong (invHolds i) h sc.evs = true

/-- Runs `runs` seeds; returns (#found, total ms). -/
def rate (p : Prop) [Testable p] (cfg : Configuration) (runs : Nat) : IO (Nat × Nat) := do
  let mut found := 0
  let t0 ← IO.monoMsNow
  for seed in [0:runs] do
    let r ← Testable.checkIO p { cfg with randomSeed := some (seed + 1), quiet := true }
    if r.isFailure then found := found + 1
  let t1 ← IO.monoMsNow
  return (found, t1 - t0)
