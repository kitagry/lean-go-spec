import ComposeHunt.Rate
import ComposeHunt.Strengthen
open Compose Plausible

/-! `sinv` on the fixed spec with the tuned generator: 20 seeds × 10000 scenarios
(about 50 s). Run with `lake env lean ComposeHunt/SinvCheck.lean`. -/

abbrev sinvProp : Prop :=
  NamedBinder "sc" <| ∀ (sc : Tuned), holdsAlong sinv Holes.none sc.evs = true

#eval do
  let (f, ms) ← rate sinvProp { numInst := 10000 } 20
  IO.println s!"sinv fixed: violated in {f}/20 seeds, {ms} ms"
