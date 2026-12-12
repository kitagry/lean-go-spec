import ComposeHunt.Strengthen
open Compose

/-! Time-boxed proof attempt: `sinv` is preserved by `drop`. -/

theorem removeAt_sublist (xs : List α) (i : Nat) : (removeAt xs i).Sublist xs := by
  unfold removeAt
  have h := List.take_append_drop i xs
  conv => rhs; rw [← h]
  apply List.Sublist.append (List.Sublist.refl _)
  exact List.drop_sublist_drop_left xs (by omega)

/-- `resOk` only gets easier when the network shrinks (all facts about messages
are `all`, `isEmpty` or `¬ any`). -/
theorem resOk_sublist (s : State) (net' : List Msg) (h : net'.Sublist s.net) (r : Res)
    (hr : resOk s r = true) : resOk { s with net := net' } r = true := by
  have hf := h.filter (msgKey · == some (keyOf r.id))
  simp only [resOk, entryStatus] at hr ⊢
  simp only [Bool.and_eq_true] at hr ⊢
  obtain ⟨⟨ha, hall⟩, hst⟩ := hr
  refine ⟨⟨ha, ?_⟩, ?_⟩
  · simp only [List.all_eq_true] at hall ⊢
    intro m hm
    exact hall m (hf.subset hm)
  · split <;> split at hst <;> simp_all
    all_goals (intro x hx; exact hst.2 x (h.subset hx))

theorem sinv_sublist (s : State) (net' : List Msg) (hs : net'.Sublist s.net)
    (h : sinv s = true) : sinv { s with net := net' } = true := by
  simp only [sinv, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, fun m hm => h3 m (hs.subset hm)⟩, h4⟩,
    fun r hr => resOk_sublist s net' hs r (h5 r hr)⟩

theorem sinv_drop (s : State) (i : Nat) (h : sinv s = true) :
    sinv (step Holes.none s (.drop i)).1 = true :=
  sinv_sublist s _ (removeAt_sublist _ _) h
