import HoleHunt.Rate
open Reservation Plausible

def holeSets : List (String × Step) := [
  ("H1+H2+H3", Holey.step),
  ("H1 only", Holey.stepWith { h1 := true, h2 := false, h3 := false }),
  ("H2 only", Holey.stepWith { h1 := false, h2 := true, h3 := false }),
  ("H3 only", Holey.stepWith { h1 := false, h2 := false, h3 := true }),
  ("fixed", Spec.step)]

/-- Prints a markdown table: rows are hole sets x invariants, columns generator settings. -/
def main : IO Unit := do
  let runs := 50
  IO.println s!"found / {runs} seeds (avg ms per seed)"
  IO.println "| holes | inv | naive 100 | naive 1000 | naive 10000 | tuned 100 | tuned 1000 |"
  IO.println "|---|---|---|---|---|---|---|"
  for (name, step) in holeSets do
    for i in [1, 2, 3, 4] do
      let mut cells : Array String := #[]
      for n in [100, 1000, 10000] do
        let (f, ms) ← rate (naiveProp step i) { numInst := n } runs
        cells := cells.push s!"{f} ({ms / runs})"
      for n in [100, 1000] do
        let (f, ms) ← rate (tunedProp step i) { numInst := n } runs
        cells := cells.push s!"{f} ({ms / runs})"
      IO.println s!"| {name} | I{i} | {" | ".intercalate cells.toList} |"
