import Reservation.Spec

/-!
`Spec.step` preserves the invariants.

`Inv` alone is not inductive: refunding a confirmed reservation keeps
`refunds ≤ payments` only if we know a confirmed reservation was paid. So the
proof goes through a stronger invariant, `SInv`, that ties the money counters to
the status and the id to the list position.
-/

namespace Reservation

/-- Money counters as a function of the status (fixed spec only). -/
def Consistent (r : Reservation) : Prop :=
  match r.status with
  | .pending => r.payments = 0 ∧ r.refunds = 0
  | .confirmed => r.payments = 1 ∧ r.refunds = 0
  | .cancelled => r.payments = 0 ∧ r.refunds = 0
  | .refunded => r.payments = 1 ∧ r.refunds = 1

def WellFormed (s : State) : Prop :=
  ∀ (i : Nat) (r : Reservation), s.reservations[i]? = some r → r.id = i ∧ Consistent r

def SInv (s : State) : Prop := seatsWithinCapacity s ∧ WellFormed s

theorem confirmedSeats_append (l : List Reservation) (x : Reservation) :
    confirmedSeats (l ++ [x]) = confirmedSeats l + seatContrib x := by
  simp [confirmedSeats]

theorem confirmedSeats_set (l : List Reservation) (i : Nat) (x : Reservation) (h : i < l.length) :
    confirmedSeats (l.set i x) + seatContrib l[i] = confirmedSeats l + seatContrib x := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp [confirmedSeats]; omega
    | succ j =>
      have := ih j (by simp at h; omega)
      simp [confirmedSeats] at this ⊢; omega

theorem SInv.inv {s : State} (h : SInv s) : Inv s := by
  obtain ⟨hcap, hwf⟩ := h
  have hc : ∀ r ∈ s.reservations, Consistent r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hwf i _ (by simp [hi])).2
  refine ⟨hcap, ?_, ?_, ?_⟩ <;> intro r hr <;> have := hc r hr <;>
    unfold Consistent at this <;> split at this <;> simp_all

theorem SInv.init (c : Capacity) : SInv (State.init c) := by
  simp [SInv, State.init, seatsWithinCapacity, confirmedSeats, WellFormed]

/-- Shared shape of confirm / cancel / refund: found `r` at `id`, wrote back `r'`. -/
theorem SInv.setRes {s : State} {id : Nat} {r r' : Reservation}
    (hs : SInv s) (hr : s.reservations[id]? = some r) (hid : r'.id = r.id)
    (hcons : Consistent r')
    (hcap : confirmedSeats s.reservations + seatContrib r' ≤ s.capacity.val + seatContrib r) :
    SInv (Reservation.setRes s r') := by
  obtain ⟨hcap0, hwf⟩ := hs
  have ⟨hrid, _⟩ := hwf id r hr
  have hlt : id < s.reservations.length := by
    rcases (List.getElem?_eq_some_iff.mp hr) with ⟨h, _⟩; exact h
  have hget : s.reservations[id] = r := by
    rcases (List.getElem?_eq_some_iff.mp hr) with ⟨_, h⟩; exact h
  constructor
  · have := confirmedSeats_set s.reservations id r' hlt
    simp only [seatsWithinCapacity, Reservation.setRes, hid, hrid] at *
    rw [hget] at this
    omega
  · intro j x hx
    simp only [Reservation.setRes, hid, hrid, List.getElem?_set] at hx
    split at hx
    · simp_all
    · exact hwf j x hx

theorem Spec.step_preserves {s s' : State} {op : Op} {resp : Response}
    (hs : SInv s) (h : Spec.step s op = .ok (s', resp)) : SInv s' := by
  cases op with
  | create n =>
    simp only [Spec.step, doCreate] at h
    split at h
    · cases h
    · cases h
      obtain ⟨hcap, hwf⟩ := hs
      constructor
      · simp [seatsWithinCapacity, confirmedSeats_append, seatContrib] at *; exact hcap
      · intro j x hx
        rw [List.getElem?_append] at hx
        split at hx
        · exact hwf j x hx
        · rename_i hlt
          have hj : j - s.reservations.length = 0 := by
            cases h : j - s.reservations.length <;> simp_all
          rw [hj] at hx
          simp at hx
          subst hx
          simp [Consistent]
          omega
  | get id =>
    simp only [Spec.step, doGet, findRes] at h
    split at h
    · cases h; exact hs
    · cases h
  | confirm id =>
    simp only [Spec.step, Spec.confirm, findRes] at h
    split at h
    · rename_i r hr
      have hc := (hs.2 id r hr).2
      simp only [bind, Except.bind] at h
      split at h <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      · rename_i hst
        split at h
        · rename_i hle
          obtain ⟨rfl, -⟩ := h
          refine SInv.setRes hs hr ?_ ?_ ?_
          · rfl
          · simp [Consistent, hst] at hc ⊢; omega
          · simp [seatContrib, hst]; omega
        · simp at h
    · simp [bind, Except.bind] at h
  | cancel id =>
    simp only [Spec.step, Spec.cancel, findRes] at h
    split at h
    · rename_i r hr
      have hc := (hs.2 id r hr).2
      simp only [bind, Except.bind] at h
      split at h <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      rename_i hst
      obtain ⟨rfl, -⟩ := h
      refine SInv.setRes hs hr ?_ ?_ ?_
      · rfl
      · simp [Consistent, hst] at hc ⊢; omega
      · have := hs.1; simp [seatsWithinCapacity] at this; simp [seatContrib, hst]; omega
    · simp [bind, Except.bind] at h
  | refund id =>
    simp only [Spec.step, Spec.refund, findRes] at h
    split at h
    · rename_i r hr
      have hc := (hs.2 id r hr).2
      simp only [bind, Except.bind] at h
      split at h <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      rename_i hst
      obtain ⟨rfl, -⟩ := h
      refine SInv.setRes hs hr ?_ ?_ ?_
      · rfl
      · simp [Consistent, hst] at hc ⊢; omega
      · have := hs.1; simp [seatsWithinCapacity] at this; simp [seatContrib, hst]; omega
    · simp [bind, Except.bind] at h

theorem Spec.run_preserves (c : Capacity) (ops : List Op) :
    Inv (run Spec.step (State.init c) ops) := by
  suffices ∀ s, SInv s → SInv (run Spec.step s ops) from (this _ (SInv.init c)).inv
  induction ops with
  | nil => intro s hs; exact hs
  | cons op ops ih =>
    intro s hs
    apply ih
    simp only [runStep]
    split
    · rename_i s' r h; exact Spec.step_preserves hs h
    · exact hs

end Reservation
