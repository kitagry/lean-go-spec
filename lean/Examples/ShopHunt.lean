import Examples.Shop
import LeanGoSpec.HuntSystem

/-!
compose's detection table for the reservation + payment system, with the
generators derived from the specs: for each planted hole and invariant, in how
many of 50 seeds the hunt finds a counterexample. Then one shrunk
counterexample per hole.
-/

open LeanGoSpec LeanGoSpec.Hunt Examples

derive_hunt_gens Examples.Shop.Reservation.service
derive_hunt_gens Examples.Payment.service

def gens (h : Shop.Holes) : (Shop.system h).toService.Gens :=
  systemGens (Shop.system h) (hunt_gens% Examples.Shop.Reservation.service)
    (hunt_gens% Examples.Payment.service)

def rows : List (String × Shop.Holes × String) := [
  ("(a)", { a := true }, "J1 atMostOneCharge"),
  ("(a)", { a := true }, "J2 chargedOnlyIfPaid"),
  ("(b)", { b := true }, "J1 atMostOneCharge"),
  ("(b)", { b := true }, "J2 chargedOnlyIfPaid"),
  ("(c)", { c := true }, "J2 chargedOnlyIfPaid"),
  ("(a)+(b)+(c)", ⟨true, true, true⟩, "J1 atMostOneCharge"),
  ("(a)+(b)+(c)", ⟨true, true, true⟩, "J2 chargedOnlyIfPaid"),
  ("fixed", {}, "") ]

def rate (h : Shop.Holes) (inv : String) (cases : Nat) : IO (Nat × Nat) := do
  let svc := (Shop.system h).toService
  let invs := if inv.isEmpty then svc.invariants else svc.invariants.filter (·.name == inv)
  let t0 ← IO.monoMsNow
  let mut found := 0
  for seed in [1:51] do
    if (huntSeed svc (gens h) invs cases seed).isSome then found := found + 1
  return (found, (← IO.monoMsNow) - t0)

def main : IO Unit := do
  IO.println "| holes | invariant | 100 | 1000 | 10000 |\n|---|---|---|---|---|"
  for (label, h, inv) in rows do
    let mut cells := #[]
    for cases in [100, 1000, 10000] do
      let (f, t) ← rate h inv cases
      cells := cells.push s!"{f} ({t / 50})"
    let invLabel := if inv.isEmpty then "all" else inv
    IO.println s!"| {label} | {invLabel} | {" | ".intercalate cells.toList} |"
  for (label, h) in [("(a)", ({ a := true } : Shop.Holes)), ("(b)", { b := true }), ("(c)", { c := true })] do
    IO.println s!"\n{label}: {← IO.ofExcept (huntText (Shop.system h).toService (gens h) 1000)}"
