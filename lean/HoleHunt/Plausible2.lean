import HoleHunt.Common
open Reservation Plausible

-- P3: domain-tuned generators, 100 instances.
example : ∀ (cap : SmallCap) (ops : TunedOps), allInv Holey.step cap.val ops.ops = true := by
  plausible

-- P4: only H3 left open (after fixing H1 and H2), domain-tuned generators.
example : ∀ (cap : SmallCap) (ops : TunedOps),
    allInv (Holey.stepWith { h1 := false, h2 := false }) cap.val ops.ops = true := by
  plausible

-- P5: the fixed spec. Expected: no counterexample.
example : ∀ (cap : SmallCap) (ops : TunedOps), allInv Spec.step cap.val ops.ops = true := by
  plausible (config := { numInst := 1000 })
