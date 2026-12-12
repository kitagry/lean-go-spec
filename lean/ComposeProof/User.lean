import ComposeProof.SetRes
open Compose

theorem sinv_create (s : State) (amount : Nat) (h : sinv s = true) :
    sinv { s with reservations := s.reservations ++ [⟨s.reservations.length, amount, .pending, 0⟩] }
      = true := by
  have h' := h
  simp only [sinv, Bool.and_eq_true] at h' ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h'
  simp only [List.all_eq_true] at h2 h3 h5
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, h4⟩, ?_⟩
  · rw [ids_iff] at h1 ⊢
    intro j hj
    rw [List.getElem_append]
    split
    · exact h1 j ‹_›
    · simp at hj ⊢; omega
  · simp only [List.all_eq_true, List.length_append, List.length_singleton]
    intro e he
    have := h2 e he
    simp at this ⊢; omega
  · simp only [List.all_eq_true, List.length_append, List.length_singleton]
    intro m hm
    have := h3 m hm
    split at this <;> simp_all <;> omega
  · simp only [List.all_eq_true, List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact (resOk_congr (t := s) rfl rfl x).trans (h5 x hx)
    · have hnet : ∀ m ∈ s.net, msgKey m ≠ some (keyOf s.reservations.length) := by
        intro m hm hk
        have := h3 m hm
        rw [hk] at this
        simp [keyOf] at this
      have hfind : Payment.find? s.payment (keyOf s.reservations.length) = none := by
        simp only [Payment.find?, List.find?_eq_none]
        intro e he hk
        have := h2 e he
        simp at hk this
        rw [hk] at this
        simp [keyOf] at this
      simp [resOk, entryStatus, hfind]
      exact ⟨fun m hm => Or.inl (hnet m hm), fun m hm => hnet m hm⟩

theorem msgOk_refunding (s : State) (r : Res) (m : Msg) (h : msgOk s r m = true) :
    msgOk s { r with status := .refunding } m = true := by
  unfold msgOk at h ⊢
  split <;> simp_all

theorem sinv_userStep (s : State) (op : Op) (h : sinv s = true) (s' : State) (resp : Response)
    (hs : userStep Holes.none s op = .ok (s', resp)) : sinv s' = true := by
  cases op with
  | create amount =>
    simp only [userStep] at hs
    split at hs
    · cases hs; exact sinv_create s amount h
    · cases hs
  | get id =>
    simp only [userStep, bind, Except.bind, findRes] at hs
    split at hs <;> simp_all [pure, Except.pure]
  | confirm id =>
    simp only [userStep, bind, Except.bind, findRes] at hs
    cases hr : s.reservations[id]? with
    | none => simp [hr] at hs
    | some r =>
      simp only [hr] at hs
      obtain ⟨hmem, hi, hid, ha, hro⟩ := sinv_res h hr
      split at hs
      · next hst =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, Holes.none,
          Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨rfl, -⟩ := hs
        simp only [sendCharge]
        let r' : Res := { r with status := .paying }
        have hok : resOk s r' = true := by
          simp only [resOk, hst] at hro
          simp_all [resOk, r']
        have hs1 := sinv_setRes s r r' h hmem rfl hok
        have hmem' : r' ∈ (setRes s r').reservations := by
          simp only [setRes]
          exact List.mem_set (by simpa [r', hid] using hi) _
        apply sinv_send (setRes s r') r' _ hs1 hmem' (by simp [msgKey, Res.key, keyOf, r', ha])
        intro _
        simp [msgOk, isRefundMsg, r']
      · next hst =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        have := sinv_retry s id h
        simpa only [step, hr] using this
      · cases hs
  | cancel id =>
    simp only [userStep, bind, Except.bind, findRes] at hs
    cases hr : s.reservations[id]? with
    | none => simp [hr] at hs
    | some r =>
      simp only [hr] at hs
      obtain ⟨hmem, -, -, -, hro⟩ := sinv_res h hr
      split at hs
      · next hst =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        apply sinv_setRes s r { r with status := .cancelled } h hmem rfl
        simp only [resOk, hst] at hro
        simp_all [resOk]
      · cases hs
  | refund id =>
    simp only [userStep, bind, Except.bind, findRes] at hs
    cases hr : s.reservations[id]? with
    | none => simp [hr] at hs
    | some r =>
      simp only [hr] at hs
      obtain ⟨hmem, hi, hid, ha, hro⟩ := sinv_res h hr
      let r' : Res := { r with status := .refunding }
      have hok : resOk s r' = true := by
        simp only [resOk, Bool.and_eq_true, List.all_eq_true] at hro ⊢
        refine ⟨⟨by simpa [r'] using hro.1.1, fun m hm => msgOk_refunding s r m (hro.1.2 m hm)⟩, ?_⟩
        simp [r']
      have hs1 := sinv_setRes s r r' h hmem rfl hok
      have hmem' : r' ∈ (setRes s r').reservations := by
        simp only [setRes]
        exact List.mem_set (by simpa [r', hid] using hi) _
      have hsend : sinv (sendRefund s r') = true := by
        apply sinv_send (setRes s r') r' _ hs1 hmem' (by simp [msgKey, Res.key, keyOf, r', ha])
        intro _
        simp [msgOk, isRefundMsg, r']
      split at hs
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs; exact hsend
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs; exact hsend
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, -⟩ := hs
        have := sinv_retry s id h
        simpa only [step, hr] using this
      · cases hs

theorem sinv_crash (s : State) (id : Nat) (h : sinv s = true) :
    sinv (step Holes.none s (.crash id)).1 = true := by
  simp only [step, Holes.none]
  split <;> simp_all
