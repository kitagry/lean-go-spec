import ComposeProof.Env
open Compose

theorem setRes_self (s : State) (id : Nat) (r : Res) (hr : s.reservations[id]? = some r)
    (hid : r.id = id) : setRes s r = s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  simp [setRes, hid]

/-- What `sinv` says about the reservation at `id`. -/
theorem sinv_res {s : State} {id : Nat} {r : Res} (h : sinv s = true)
    (hr : s.reservations[id]? = some r) :
    r ∈ s.reservations ∧ id < s.reservations.length ∧ r.id = id ∧ r.attempt = 0 ∧
      resOk s r = true := by
  simp only [sinv, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, h5⟩ := h
  have hmem : r ∈ s.reservations := List.mem_of_getElem? hr
  have hro := List.all_eq_true.mp h5 r hmem
  obtain ⟨hi, hri⟩ := List.getElem?_eq_some_iff.mp hr
  refine ⟨hmem, hi, by rw [← hri]; exact ids_pos h1 id hi, ?_, hro⟩
  simp only [resOk, Bool.and_eq_true] at hro; simpa using hro.1.1

/-- Sending a request about `r` (attempt 0) that `r`'s status allows. -/
theorem sinv_send (s : State) (r : Res) (op : Payment.Op) (h : sinv s = true)
    (hr : r ∈ s.reservations) (hk : msgKey (.req op) = some (keyOf r.id))
    (hok : newMsgOk s r (.req op)) :
    sinv (send s op) = true := by
  have h' := h
  simp only [sinv, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ := h'
  apply sinv_append s _ h
  · intro k hk'
    rw [hk] at hk'; cases hk'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    simp [keyOf, ids_pos h1 i hi, hi]
  · intro r' hr' hk'
    rw [hk] at hk'
    have : r'.id = r.id := by simp [keyOf] at hk'; omega
    rw [res_unique h1 hr' hr this]
    exact hok hk

theorem sinv_retry (s : State) (id : Nat) (h : sinv s = true) :
    sinv (step Holes.none s (.retry id)).1 = true := by
  simp only [step]
  split
  · next r hr =>
    obtain ⟨hmem, -, hid, ha, -⟩ := sinv_res h hr
    have hkey : r.key = keyOf r.id := by simp [Res.key, keyOf, ha]
    simp only [resend, Holes.none, Bool.false_eq_true, ↓reduceIte, sendCharge, sendRefund]
    split
    · next hst =>
      rw [setRes_self s id r hr hid]
      apply sinv_send s r _ h hmem (by simp [msgKey, hkey])
      intro _
      simp [msgOk, hst, isRefundMsg]
    · next hst =>
      rw [setRes_self s id r hr hid]
      apply sinv_send s r _ h hmem (by simp [msgKey, hkey])
      intro _
      simp [msgOk, hst, isRefundMsg]
    · exact h
  · exact h
