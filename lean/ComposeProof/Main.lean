import ComposeProof.User
open Compose

/-! The shape of the whole proof. Every event except `deliver` is proved.

`deliver` is left open (time box). Working through its cases showed that `sinv`
is not inductive yet: it says nothing about the amount in a charge request, so
it cannot rule out delivering `charge k 0`, whose `invalidAmount` reply breaks
`msgOk` (it only allows a charge error for a voided key). Reachable states
never have such a message, which is why the BFS and Plausible did not notice.
The fix is to add "every charge request has amount ≥ 1" to `sinv`. Until then
`sinv_deliver` is false as stated (a paying reservation with `charge k 0` in
flight is a counterexample), so its `sorry` proves `False` and `sinv_step` and
`sinv_run` show only the shape of the proof. -/

theorem sinv_deliver (s : State) (i : Nat) (h : sinv s = true) :
    sinv (step Holes.none s (.deliver i)).1 = true := by
  sorry

theorem sinv_step (s : State) (e : Event) (h : sinv s = true) :
    sinv (step Holes.none s e).1 = true := by
  cases e with
  | user op =>
    simp only [step]
    split
    · next s' r hs => exact sinv_userStep s op h s' r hs
    · exact h
  | deliver i => exact sinv_deliver s i h
  | drop i => exact sinv_drop s i h
  | dup i => exact sinv_dup s i h
  | retry id => exact sinv_retry s id h
  | crash id => exact sinv_crash s id h

theorem sinv_init : sinv State.init = true := by decide

theorem sinv_run (evs : List Event) : sinv (run Holes.none .init evs) = true := by
  suffices ∀ s, sinv s = true → sinv (run Holes.none s evs) = true from this _ sinv_init
  induction evs with
  | nil => intro s h; exact h
  | cons e evs ih => intro s h; exact ih _ (sinv_step s e h)

/-- J1..J3 follow from `sinv` in every reachable state. Not proved (time box). -/
theorem inv_of_sinv (s : State) (h : sinv s = true) : Inv s := by
  sorry
