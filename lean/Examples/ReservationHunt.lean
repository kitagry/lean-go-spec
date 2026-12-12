import Examples.ReservationHoles
import LeanGoSpec.Hunt

/-!
Phase 0's detection table, with the generators `derive_hunt_gens` makes from
the spec instead of the hand-tuned one: for each set of open holes and each
invariant, in how many of 50 seeds the hunt finds a counterexample.
-/

open LeanGoSpec LeanGoSpec.Hunt Examples.Reservation

derive_hunt_gens Examples.Reservation.service

def gens : service.Gens := hunt_gens% Examples.Reservation.service

def rows : List (String × Holes.Holes × String) := [
  ("H1+H2+H3", Holes.all, "I1 seatsWithinCapacity"),
  ("H1+H2+H3", Holes.all, "I2 refundOnlyPaid"),
  ("H1+H2+H3", Holes.all, "I3 refundAtMostOnce"),
  ("H1+H2+H3", Holes.all, "I4 cancelledNeverPaid"),
  ("H1", { h1 := true }, "I4 cancelledNeverPaid"),
  ("H2", { h2 := true }, "I2 refundOnlyPaid"),
  ("H3", { h3 := true }, "I1 seatsWithinCapacity"),
  ("H3", { h3 := true }, "I2 refundOnlyPaid"),
  ("H3", { h3 := true }, "I3 refundAtMostOnce"),
  ("fixed", {}, "") ]

def rate (hs : Holes.Holes) (inv : String) (cases : Nat) : IO (Nat × Nat) := do
  let svc := Holes.service hs
  let invs := if inv.isEmpty then svc.invariants else svc.invariants.filter (·.name == inv)
  let t0 ← IO.monoMsNow
  let mut found := 0
  for seed in [1:51] do
    if (huntSeed svc gens invs cases seed).isSome then found := found + 1
  return (found, (← IO.monoMsNow) - t0)

def main : IO Unit := do
  IO.println "| holes | invariant | 100 | 1000 |\n|---|---|---|---|"
  for (label, hs, inv) in rows do
    let (f1, t1) ← rate hs inv 100
    let (f2, t2) ← rate hs inv 1000
    let invLabel := if inv.isEmpty then "I1..I4" else inv
    IO.println s!"| {label} | {invLabel} | {f1} ({t1 / 50}) | {f2} ({t2 / 50}) |"
