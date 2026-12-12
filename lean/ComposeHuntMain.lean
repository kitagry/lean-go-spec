import ComposeHunt.Rate
import ComposeHunt.Exhaustive
import ComposeHunt.Strengthen
open Compose Plausible

def holeSets : List (String × Holes) := [
  ("a", { a := true }), ("b", { b := true }), ("c", { c := true }),
  ("a+b+c", { a := true, b := true, c := true }), ("fixed", Holes.none)]

def mixes : List (String × Mix) := [
  ("tuned", {}),
  ("user-heavy", { user := 8, deliver := 2 }),
  ("no-crash", { crash := 0 })]

def rateTable (runs : Nat) : IO Unit := do
  IO.println s!"found / {runs} seeds (avg ms per seed)"
  IO.println "| holes | inv | naive 100 | naive 1000 | naive 10000 | tuned 100 | tuned 1000 | tuned 10000 |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for (name, h) in holeSets do
    for i in [1, 2, 3] do
      let mut cells : Array String := #[]
      for n in [100, 1000, 10000] do
        let (f, ms) ← rate (naiveProp h i) { numInst := n } runs
        cells := cells.push s!"{f} ({ms / runs})"
      for n in [100, 1000, 10000] do
        let (f, ms) ← rate (tunedProp {} h i) { numInst := n } runs
        cells := cells.push s!"{f} ({ms / runs})"
      IO.println s!"| {name} | J{i} | {" | ".intercalate cells.toList} |"

def mixTable (runs : Nat) : IO Unit := do
  IO.println s!"\nmix of event kinds, any invariant, found / {runs} seeds (avg ms per seed)"
  IO.println "| holes | mix | 100 | 1000 |"
  IO.println "|---|---|---|---|"
  for (name, h) in holeSets do
    for (mname, m) in mixes do
      let mut cells : Array String := #[]
      for n in [100, 1000] do
        let (f, ms) ← rate (tunedProp m h 0) { numInst := n } runs
        cells := cells.push s!"{f} ({ms / runs})"
      IO.println s!"| {name} | {mname} | {" | ".intercalate cells.toList} |"

def shortestTable (maxLen : Nat) : IO Unit := do
  IO.println s!"\nshortest counterexample by BFS (alphabet {alphabet.length}, length ≤ {maxLen})"
  for (name, h) in holeSets do
    for i in [1, 2, 3] do
      let t0 ← IO.monoMsNow
      let (r, tried) := shortest h (invHolds i) maxLen
      let t1 ← IO.monoMsNow
      let shown := match r with
        | some evs => s!"{evs.length}: {repr evs}"
        | none => "none"
      IO.println s!"- {name} J{i} ({tried} tried, {t1 - t0} ms): {shown}"

def main (args : List String) : IO Unit := do
  match args with
  | ["rate"] => rateTable 50
  | ["mix"] => mixTable 50
  | ["shortest", n] => shortestTable n.toNat!
  | ["sinv", n] =>
    for (name, h) in holeSets do
      let (r, tried) := shortest h (fun s => sinv s && decide (Inv s)) n.toNat!
      IO.println s!"- {name} ({tried} tried): {match r with | some evs => repr evs |>.pretty 200 | none => "holds"}"
  | _ => IO.println "usage: composehunt rate | mix | shortest <maxLen> | sinv <maxLen>"
