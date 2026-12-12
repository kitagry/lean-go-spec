import Examples.Store
import LeanGoSpec.HuntSystem

/-!
Phase 2's detection table for the order + stock + payment system: for each
planted hole and invariant, in how many of 50 seeds the hunt finds a
counterexample, with the generators derived from the specs and, to compare,
with naive ones that name messages blindly (call ids `0..5`, either direction)
instead of picking one in flight. Then one shrunk counterexample per hole.
-/

open LeanGoSpec LeanGoSpec.Hunt LeanGoSpec.System Examples Plausible

derive_hunt_gens Examples.Order.service
derive_hunt_gens Examples.Inventory.service
derive_hunt_gens Examples.Payment.service

def gens (h : Store.Holes) : (Store.system h).toService.Gens := system_gens% (Store.system h)

/-- Events drawn without looking at the network, with the same weights. -/
def naiveEvent (sys : System) (op : HuntGen sys.caller.Op) (rows : Rows) : Gen (Event sys) := do
  let call ← genNatUpTo 5
  let dir := if (← genNatUpTo 1) == 0 then Dir.req else Dir.resp
  let k ← genNatUpTo 11
  if k < 4 then return .user (← op.genWith rows)
  else if k < 8 then return .deliver call dir
  else if k < 9 then return .drop call dir
  else if k < 10 then return .dup call dir
  else if k < 11 then return .timeout call
  else return .restart

def naive (h : Store.Holes) : (Store.system h).toService.Gens :=
  let g := gens h
  { g with ops := fun rows _ =>
      Gen.listOf (naiveEvent (Store.system h) (inferInstanceAs (HuntGen Order.Op)) rows) }

def rows : List (String × Store.Holes × String) := [
  ("H1", { h1 := true }, "K1 settledIsConsistent"),
  ("H1", { h1 := true }, "K4 noOrphan"),
  ("H2", { h2 := true }, "K3 stockConserved"),
  ("H2", { h2 := true }, "V1 stockConserved"),
  ("H3", { h3 := true }, "K1 settledIsConsistent"),
  ("H3", { h3 := true }, "K4 noOrphan"),
  ("H1+H2+H3", Store.all, "K1 settledIsConsistent"),
  ("H1+H2+H3", Store.all, "K3 stockConserved"),
  ("fixed", {}, "") ]

def rate (g : (h : Store.Holes) → (Store.system h).toService.Gens) (h : Store.Holes) (inv : String)
    (cases : Nat) : IO (Nat × Nat) := do
  let svc := (Store.system h).toService
  let invs := if inv.isEmpty then svc.invariants else svc.invariants.filter (·.name == inv)
  let t0 ← IO.monoMsNow
  let mut found := 0
  for seed in [1:51] do
    if (huntSeed svc (g h) invs cases seed).isSome then found := found + 1
  return (found, (← IO.monoMsNow) - t0)

def table (title : String) (g : (h : Store.Holes) → (Store.system h).toService.Gens) : IO Unit := do
  IO.println s!"\n{title}\n\n| holes | invariant | 100 | 1000 | 10000 |\n|---|---|---|---|---|"
  for (label, h, inv) in rows do
    let mut cells := #[]
    for cases in [100, 1000, 10000] do
      let (f, t) ← rate g h inv cases
      cells := cells.push s!"{f} ({t / 50})"
    let invLabel := if inv.isEmpty then "all" else inv
    IO.println s!"| {label} | {invLabel} | {" | ".intercalate cells.toList} |"

def main (args : List String) : IO Unit := do
  table "derived" gens
  if args.contains "--naive" then table "naive" naive
  for (label, h) in [("H1", ({ h1 := true } : Store.Holes)), ("H2", { h2 := true }), ("H3", { h3 := true })] do
    IO.println s!"\n{label}: {← IO.ofExcept (huntText (Store.system h).toService (gens h) 1000)}"
