import Examples.Inventory
import LeanGoSpec.Hunt

/-!
The stock service's detection table: in how many of 50 seeds the hunt finds a
counterexample, with the generators `derive_hunt_gens` makes from the spec.
The stock side of hole H2 alone breaks V1 when a release is sent twice, which a
single service's scenarios do; the order service makes it happen (phase 2's P2).
-/

open LeanGoSpec LeanGoSpec.Hunt Examples.Inventory

derive_hunt_gens Examples.Inventory.service

def gens : service.Gens := hunt_gens% Examples.Inventory.service

def rows : List (String × Holes × String) := [
  ("H2 (stock side)", { releaseTwice := true }, "V1 stockConserved"),
  ("fixed", {}, "") ]

def rate (h : Holes) (inv : String) (cases : Nat) : IO (Nat × Nat) := do
  let svc := withHoles h
  let invs := if inv.isEmpty then svc.invariants else svc.invariants.filter (·.name == inv)
  let t0 ← IO.monoMsNow
  let mut found := 0
  for seed in [1:51] do
    if (huntSeed svc gens invs cases seed).isSome then found := found + 1
  return (found, (← IO.monoMsNow) - t0)

def main : IO Unit := do
  IO.println "| holes | invariant | 100 | 1000 | 10000 |\n|---|---|---|---|---|"
  for (label, h, inv) in rows do
    let mut cells := #[]
    for cases in [100, 1000, 10000] do
      let (f, t) ← rate h inv cases
      cells := cells.push s!"{f} ({t / 50})"
    let invLabel := if inv.isEmpty then "V1, V2" else inv
    IO.println s!"| {label} | {invLabel} | {" | ".intercalate cells.toList} |"
  IO.println s!"\n{← IO.ofExcept (huntText (withHoles { releaseTwice := true }) gens 1000)}"
