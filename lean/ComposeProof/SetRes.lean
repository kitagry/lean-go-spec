import ComposeProof.Retry
open Compose

theorem ids_iff (xs : List Res) :
    (xs.zipIdx.all fun (r, i) => r.id == i) = true ↔ ∀ i (hi : i < xs.length), xs[i].id = i := by
  constructor
  · exact fun h => ids_pos h
  · intro h
    simp only [List.all_eq_true]
    rintro ⟨r, i⟩ hm
    rw [List.mem_zipIdx_iff_getElem?] at hm
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp hm
    simp only at hi hx ⊢
    rw [← hx]
    simpa using h i hi

/-- `resOk` reads only the payment state and the network. -/
theorem resOk_congr {s t : State} (hn : s.net = t.net) (hp : s.payment = t.payment) (r : Res) :
    resOk s r = resOk t r := by
  simp [resOk, entryStatus, msgOk, hn, hp]

theorem sinv_setRes (s : State) (r r' : Res) (h : sinv s = true) (hr : r ∈ s.reservations)
    (hid : r'.id = r.id) (hok : resOk s r' = true) : sinv (setRes s r') = true := by
  have h' := h
  simp only [sinv, Bool.and_eq_true] at h' ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hri := ids_pos h1 i hi
  refine ⟨⟨⟨⟨?_, by simpa [setRes] using h2⟩, by simpa [setRes] using h3⟩, h4⟩, ?_⟩
  · rw [ids_iff] at h1 ⊢
    intro j hj
    simp only [setRes, List.length_set] at hj ⊢
    rw [List.getElem_set]
    split
    · next he => exact he
    · exact h1 j hj
  · simp only [List.all_eq_true] at h5 ⊢
    intro x hx
    rw [resOk_congr (s := setRes s r') (t := s) rfl rfl]
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h5 x hx
    · exact hok
