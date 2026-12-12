import ComposeHunt.Common
open Compose Plausible

/-! Each `example` fails with a counterexample. Run one file with
`lake env lean ComposeHunt/Plausible1.lean`. -/

-- (a) only: fresh key per resend.
example : ∀ (sc : Tuned), holdsAlong (invHolds 0) { a := true } sc.evs = true := by
  plausible

-- (b) only: restart loses `paying`, confirm makes a fresh key.
example : ∀ (sc : Tuned), holdsAlong (invHolds 0) { b := true } sc.evs = true := by
  plausible

-- (c) only: refund of an unknown key is a no-op.
example : ∀ (sc : Tuned), holdsAlong (invHolds 0) { c := true } sc.evs = true := by
  plausible
