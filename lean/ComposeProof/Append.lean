import ComposeProof.Drop
open Compose

/-! Adding one message to the network. -/

/-- What a new message `m` must satisfy for reservation `r`. -/
def newMsgOk (s : State) (r : Res) (m : Msg) : Prop :=
  msgKey m = some (keyOf r.id) →
    msgOk s r m = true ∧ r.status ≠ .pending ∧ r.status ≠ .cancelled ∧
    ((r.status = .paying ∨ r.status = .confirmed) → isRefundMsg m = false)

theorem resOk_append (s : State) (m : Msg) (r : Res) (hm : newMsgOk s r m)
    (hr : resOk s r = true) : resOk { s with net := s.net ++ [m] } r = true := by
  simp only [resOk, entryStatus] at hr ⊢
  simp only [Bool.and_eq_true] at hr ⊢
  obtain ⟨⟨ha, hall⟩, hst⟩ := hr
  by_cases hk : msgKey m = some (keyOf r.id)
  · obtain ⟨hok, hnp, hnc, hnr⟩ := hm hk
    refine ⟨⟨ha, ?_⟩, ?_⟩
    · simp only [List.all_eq_true, List.mem_filter, List.mem_append, List.mem_singleton] at hall ⊢
      rintro x ⟨hx | rfl, hxk⟩
      · exact hall x ⟨hx, hxk⟩
      · exact hok
    · split <;> split at hst <;> simp_all
  · have hf : List.filter (fun x => msgKey x == some (keyOf r.id)) (s.net ++ [m]) =
        List.filter (fun x => msgKey x == some (keyOf r.id)) s.net := by
      simp [List.filter_append, hk]
    rw [hf]
    exact ⟨⟨ha, hall⟩, hst⟩

theorem sinv_append (s : State) (m : Msg) (h : sinv s = true)
    (hk : ∀ k, msgKey m = some k → k.attempt = 0 ∧ k.res < s.reservations.length)
    (hm : ∀ r ∈ s.reservations, newMsgOk s r m) :
    sinv { s with net := s.net ++ [m] } = true := by
  simp only [sinv, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩, fun r hr => resOk_append s m r (hm r hr) (h5 r hr)⟩
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact h3 x hx
  · split
    · next k hk' => simpa using hk k hk'
    · rfl
