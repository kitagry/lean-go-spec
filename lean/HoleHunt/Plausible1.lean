import HoleHunt.Common
open Reservation Plausible

-- P1: Plausible's default generators for Nat and List Op, 100 instances.
example : ∀ (cap : Nat) (ops : List Op), allInv Holey.step cap ops = true := by
  plausible

-- P2: same generators, 10000 instances.
example : ∀ (cap : Nat) (ops : List Op), allInv Holey.step cap ops = true := by
  plausible (config := { numInst := 10000 })
