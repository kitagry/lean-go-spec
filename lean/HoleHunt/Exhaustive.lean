import HoleHunt.Common
open Reservation

/-! Bounded exhaustive search: every op sequence up to length `k` over a tiny
argument domain. `get` is left out because it never changes the state. -/

def smallOps : List Op :=
  [.create 1, .create 2] ++ ([0, 1].flatMap fun i => [.confirm i, .cancel i, .refund i])

/-- Sequences of exactly length `k`. -/
def seqs : Nat → List (List Op)
  | 0 => [[]]
  | k + 1 => let rest := seqs k; smallOps.flatMap fun op => rest.map (op :: ·)

/-- Shortest violating sequence, searching lengths 0..k in order. -/
def shortestViolation (step : Step) (caps : List Nat) (k : Nat) : Option (Nat × List Op × List String) := Id.run do
  for len in [0:k+1] do
    let candidates := seqs len
    for cap in caps do
      let some c := Capacity.mk? cap | continue
      for ops in candidates do
        -- Only the final state: a violation at an earlier state would already
        -- have been found as a shorter sequence.
        let s := run step (State.init c) ops
        if !decide (Inv s) then
          return some (cap, ops, violations s)
  return none

-- 1. #eval a scenario written by hand (needs you to already suspect the hole).
#eval
  let c : Capacity := ⟨1, by decide⟩
  let s := run Holey.step (State.init c) [.create 1, .confirm 0, .cancel 0, .refund 0]
  violations s

-- 2. #eval exhaustive search up to length 6, capacities 0..2.
#eval shortestViolation Holey.step [0, 1, 2] 6
#eval shortestViolation (Holey.stepWith { h1 := false, h2 := false }) [0, 1, 2] 6
#eval shortestViolation Spec.step [0, 1, 2] 6
