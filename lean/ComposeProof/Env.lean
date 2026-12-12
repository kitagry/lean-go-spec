import ComposeProof.Append
open Compose

/-! `dup`, and facts about `sinv` that the other steps share. -/

theorem ids_pos {xs : List Res} (h : (xs.zipIdx.all fun (r, i) => r.id == i) = true) :
    ∀ i (hi : i < xs.length), xs[i].id = i := by
  intro i hi
  simp only [List.all_eq_true] at h
  have := h (xs[i], i) (by simp [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi])
  simpa using this

theorem res_unique {xs : List Res} (h : (xs.zipIdx.all fun (r, i) => r.id == i) = true)
    {r r' : Res} (hr : r ∈ xs) (hr' : r' ∈ xs) (he : r.id = r'.id) : r = r' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
  rw [ids_pos h i hi, ids_pos h j hj] at he
  subst he; rfl

/-- A message about `r` already in flight satisfies `newMsgOk`. -/
theorem newMsgOk_of_mem (s : State) (r : Res) (m : Msg) (hr : resOk s r = true)
    (hm : m ∈ s.net) : newMsgOk s r m := by
  intro hk
  simp only [resOk, entryStatus, Bool.and_eq_true, List.all_eq_true] at hr
  obtain ⟨⟨ha, hall⟩, hst⟩ := hr
  have hmf : m ∈ s.net.filter (msgKey · == some (keyOf r.id)) := by simp [hm, hk]
  refine ⟨hall m hmf, ?_, ?_, ?_⟩
  · intro hp; rw [hp] at hst; simp at hst; exact hst.2 m hm hk
  · intro hp; rw [hp] at hst; simp at hst; exact hst.2 m hm hk
  · rintro (hp | hp) <;> rw [hp] at hst <;> simp at hst <;> exact hst.2 m hm hk

theorem sinv_dup (s : State) (i : Nat) (h : sinv s = true) :
    sinv (step Holes.none s (.dup i)).1 = true := by
  simp only [step]
  split
  · next m hm =>
    have hmem : m ∈ s.net := List.mem_of_getElem? hm
    have h' := h
    simp only [sinv, Bool.and_eq_true, List.all_eq_true] at h'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
    apply sinv_append s m h
    · intro k hk
      have := h3 m hmem
      rw [hk] at this
      simpa using this
    · intro r hr
      exact newMsgOk_of_mem s r m (h5 r hr) hmem
  · exact h
