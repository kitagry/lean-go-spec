import HoleHunt.Exhaustive
open Reservation

/-! The same bounded search as `Exhaustive.lean`, stated as a proposition and
closed by `decide`. Run with `lake env lean HoleHunt/Decide.lean`.
Timings in the comments are from docs/phase0-report.md (Lean v4.36.0). -/

/-- All sequences of length at most `k`. -/
def seqsUpTo (k : Nat) : List (List Op) := (List.range (k + 1)).flatMap seqs

-- Holey spec, length ≤ 3: `decide` reports "proved that the proposition is false"
-- (0.3s) but names no sequence. Uncomment to see it fail.
-- example : (seqsUpTo 3).all (fun ops => allInv Holey.step 1 ops) = true := by decide

-- Fixed spec, length ≤ 3: plain `decide` hits maxRecDepth.
-- example : (seqsUpTo 3).all (fun ops => allInv Spec.step 1 ops) = true := by decide

-- Fixed spec, length ≤ 4 in the kernel: 3.4s, 1.6GB. Length 5 takes 31s and 8GB.
example : (seqsUpTo 4).all (fun ops => allInv Spec.step 1 ops) = true := by decide +kernel

-- Fixed spec, length ≤ 6 compiled: 3.5s. Length 7 takes about 31s.
example : (seqsUpTo 6).all (fun ops => allInv Spec.step 1 ops) = true := by native_decide
