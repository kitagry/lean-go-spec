import HoleHunt.Common
open Reservation Plausible

-- P6: all holes, one Scenario value (joint shrinking).
example : ∀ (sc : Scenario), allInv Holey.step sc.cap sc.ops = true := by
  plausible

-- P7: only H3 left open.
example : ∀ (sc : Scenario),
    allInv (Holey.stepWith { h1 := false, h2 := false }) sc.cap sc.ops = true := by
  plausible
