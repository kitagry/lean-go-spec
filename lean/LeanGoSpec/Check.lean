import LeanGoSpec.Core

/-!
Checking an answer instead of computing it.

A service with choices (`Service.stepWith`) allows more than one answer, so the
tests cannot compare an implementation's answer with one expected answer. They
ask `Service.check` instead: is this answer one the spec allows (`Allowed`), and
which state does it lead to?

The check is computed in one of three ways:
- **search the candidates**: try each candidate choice of the state;
- **read the choice from the answer** (`reveal`), when the answer carries it,
  before searching;
- **written by hand** (`checkWith`), when the choice can neither be listed nor
  read (a ranking function).

The library proves the first two against `Allowed` once and for all:
`checkBuiltin_sound` (an answer the check accepts is allowed) needs nothing, and
`checkBuiltin_complete` (no allowed answer is rejected) needs one fact about the
spec, that the candidates cover every allowed outcome (`CandidatesCover`), or,
for choices that cannot be listed, that every allowed outcome is a candidate's
or an answer `reveal` reads its choice from (`RevealCovers`,
`checkBuiltin_complete_of_reveal`). A check written by hand
comes with its own `check_iff`, if its author proves one. Proofs are optional:
`#check_spec` says which services have one.
-/

namespace LeanGoSpec

namespace Service

/-- The state the outcome of choice `c` leads to, if it gives the answer `out`. -/
def tryChoice (svc : Service) (f : svc.State → (op : svc.Op) → svc.Choice op →
    Option (Except svc.Error (svc.State × svc.Resp op)))
    (s : svc.State) (op : svc.Op) (out : Except svc.Error (svc.Resp op)) (c : svc.Choice op) :
    Option svc.State :=
  (f s op c).bind fun o => svc.outcomeState s op o out

/-- The state the choice the answer shows (`reveal`) leads to, if it gives the answer. -/
def revealed (svc : Service) (f : svc.State → (op : svc.Op) → svc.Choice op →
    Option (Except svc.Error (svc.State × svc.Resp op)))
    (s : svc.State) (op : svc.Op) (out : Except svc.Error (svc.Resp op)) : Option svc.State :=
  match out with
  | .ok r => (svc.reveal op r).bind (svc.tryChoice f s op out)
  | .error _ => none

/-- The library's check: the choice the answer shows (`reveal`), then each
candidate; or the step, for a service without choices. -/
def checkBuiltin (svc : Service) (s : svc.State) (op : svc.Op) (out : Except svc.Error (svc.Resp op)) :
    Option svc.State :=
  match svc.stepWith with
  | none => svc.outcomeState s op (svc.step s op) out
  | some f =>
    match svc.revealed f s op out with
    | some t => some t
    | none => (svc.candidates s op).findSome? (svc.tryChoice f s op out)

/-- Whether the answer `out` of `op` in `s` is one the spec allows, and the state
it leads to: `checkWith` if the spec has one, else the library's check. -/
def check (svc : Service) (s : svc.State) (op : svc.Op) (out : Except svc.Error (svc.Resp op)) :
    Option svc.State :=
  match svc.checkWith with
  | some g => g s op out
  | none => svc.checkBuiltin s op out

/-- The candidates cover every allowed outcome: whatever a choice the spec allows
leads to, some candidate leads to too. What `checkBuiltin_complete` needs. -/
def CandidatesCover (svc : Service) : Prop :=
  match svc.stepWith with
  | none => True
  | some f => ∀ s op c o, f s op c = some o → ∃ c' ∈ svc.candidates s op, f s op c' = some o

theorem tryChoice_some {svc : Service} {f} {s : svc.State} {op out c t}
    (h : svc.tryChoice f s op out c = some t) :
    ∃ o, f s op c = some o ∧ svc.outcomeState s op o out = some t := by
  unfold tryChoice at h
  cases hf : f s op c with
  | none => simp [hf] at h
  | some o => exact ⟨o, rfl, by simpa [hf] using h⟩

theorem revealed_some {svc : Service} {f} {s : svc.State} {op out t}
    (h : svc.revealed f s op out = some t) : ∃ c, svc.tryChoice f s op out c = some t := by
  unfold revealed at h
  cases out with
  | ok r =>
    cases hr : svc.reveal op r with
    | none => simp [hr] at h
    | some c => exact ⟨c, by simpa [hr] using h⟩
  | error e => simp at h

/-- An answer the library's check accepts is one the spec allows. -/
theorem checkBuiltin_sound (svc : Service) (s : svc.State) (op : svc.Op)
    (out : Except svc.Error (svc.Resp op)) (s' : svc.State)
    (h : svc.checkBuiltin s op out = some s') : svc.Allowed s op out s' := by
  unfold checkBuiltin at h
  unfold Allowed
  split at h
  · rename_i hw; simp only [hw]; exact h
  · rename_i f hw
    simp only [hw]
    -- Either the revealed choice or a candidate gave the answer.
    have : ∃ c, svc.tryChoice f s op out c = some s' := by
      cases hr : svc.revealed f s op out with
      | some t =>
        rw [hr] at h
        cases h
        exact revealed_some hr
      | none =>
        rw [hr] at h
        obtain ⟨c, _, hc⟩ := List.exists_of_findSome?_eq_some h
        exact ⟨c, hc⟩
    obtain ⟨c, hc⟩ := this
    obtain ⟨o, ho, hs⟩ := tryChoice_some hc
    exact ⟨c, o, ho, hs⟩

/-- Each allowed outcome is reached by a candidate, or is an answer that reads
its choice back: `reveal` reads it from the answer (and from any answer
`answerEq` takes for it). What `checkBuiltin_complete_of_reveal` needs, for
choices that cannot be listed (a time, a version the server makes) but that an
answer shows; the other operations' choices are listed as before. -/
def RevealCovers (svc : Service) : Prop :=
  match svc.stepWith with
  | none => True
  | some f => ∀ s op c o, f s op c = some o →
      (∃ c' ∈ svc.candidates s op, f s op c' = some o) ∨
      match o with
      | .ok (_, r) => ∀ r', svc.answerEq op r r' = true → svc.reveal op r' = some c
      | .error _ => False

/-- Candidates that cover every allowed outcome cover it with or without `reveal`. -/
theorem CandidatesCover.revealCovers {svc : Service} (hcov : svc.CandidatesCover) :
    svc.RevealCovers := by
  unfold CandidatesCover at hcov
  unfold RevealCovers
  split
  · trivial
  · rename_i f hw
    simp only [hw] at hcov
    exact fun s op c o ho => .inl (hcov s op c o ho)

/-- No answer the spec allows is rejected by the library's check, if each
allowed outcome is a candidate's or reads its choice back (`RevealCovers`). -/
theorem checkBuiltin_complete_of_reveal (svc : Service) (hcov : svc.RevealCovers) (s : svc.State)
    (op : svc.Op) (out : Except svc.Error (svc.Resp op)) (s' : svc.State)
    (h : svc.Allowed s op out s') : (svc.checkBuiltin s op out).isSome := by
  unfold checkBuiltin
  unfold Allowed at h
  unfold RevealCovers at hcov
  split
  · rename_i hw; simp only [hw] at h; simp [h]
  · rename_i f hw
    simp only [hw] at h hcov
    obtain ⟨c, o, ho, hs⟩ := h
    rcases hcov s op c o ho with ⟨c', hmem, hc'⟩ | hrev
    · -- A candidate gives the same outcome.
      have htry : svc.tryChoice f s op out c' = some s' := by
        simp [tryChoice, hc', hs]
      have hfind : ((svc.candidates s op).findSome? (svc.tryChoice f s op out)).isSome := by
        simp only [List.isSome_findSome?, List.any_eq_true]
        exact ⟨c', hmem, by simp [htry]⟩
      split
      · simp
      · exact hfind
    · -- The answer reads its choice back.
      cases o with
      | ok p =>
        obtain ⟨t, r⟩ := p
        cases out with
        | ok r' =>
          simp only [outcomeState] at hs
          split at hs
          · rename_i heq
            have hr : svc.reveal op r' = some c := hrev r' heq
            have hreveal : svc.revealed f s op (.ok r') = some s' := by
              simp only [revealed, hr, Option.bind_some, tryChoice, ho, outcomeState, heq, ↓reduceIte]
              exact hs
            simp [hreveal]
          · simp at hs
        | error e => simp [outcomeState] at hs
      | error e => exact hrev.elim

/-- No answer the spec allows is rejected by the library's check, if the
candidates cover every allowed outcome. -/
theorem checkBuiltin_complete (svc : Service) (hcov : svc.CandidatesCover) (s : svc.State)
    (op : svc.Op) (out : Except svc.Error (svc.Resp op)) (s' : svc.State)
    (h : svc.Allowed s op out s') : (svc.checkBuiltin s op out).isSome :=
  svc.checkBuiltin_complete_of_reveal hcov.revealCovers s op out s' h

/-- The library's check agrees with the spec when the answers read their choice
back (`RevealCovers`): `checkBuiltin_iff` for choices that cannot be listed. -/
theorem checkBuiltin_iff_of_reveal (svc : Service) (hcov : svc.RevealCovers) (s : svc.State)
    (op : svc.Op) (out : Except svc.Error (svc.Resp op)) :
    (svc.checkBuiltin s op out).isSome ↔ ∃ s', svc.Allowed s op out s' := by
  constructor
  · intro h
    obtain ⟨s', hs⟩ := Option.isSome_iff_exists.mp h
    exact ⟨s', svc.checkBuiltin_sound s op out s' hs⟩
  · rintro ⟨s', h⟩
    exact svc.checkBuiltin_complete_of_reveal hcov s op out s' h

/-- The library's check agrees with the spec: it accepts exactly the allowed
answers, when the candidates cover every allowed outcome. -/
theorem checkBuiltin_iff (svc : Service) (hcov : svc.CandidatesCover) (s : svc.State)
    (op : svc.Op) (out : Except svc.Error (svc.Resp op)) :
    (svc.checkBuiltin s op out).isSome ↔ ∃ s', svc.Allowed s op out s' :=
  svc.checkBuiltin_iff_of_reveal hcov.revealCovers s op out

end Service

open Lean in
/-- Marks a theorem that proves a service's check agrees with its spec, as
`Service.checkBuiltin_iff` does for the library's check. `#check_spec` and the
codegen look for it. -/
initialize checkIffAttr : TagAttribute ←
  registerTagAttribute `check_iff "a proof that a service's check agrees with its spec"

end LeanGoSpec

namespace LeanGoSpec

open Lean Meta

/-- How a service's answers are checked, and the theorems that prove the check
agrees with the spec (`@[check_iff]` theorems about the service or the function
that builds it). -/
structure CheckStatus where
  choices : Bool
  byHand : Bool
  proofs : Array Name

/-- Whether the check is more than comparing with the step's one answer, and so
has something to prove: a service with choices, or one checked by hand (which
`Service.check` uses even without choices). -/
def CheckStatus.needsProof (st : CheckStatus) : Bool := st.choices || st.byHand

def checkStatus (svc : Name) : MetaM CheckStatus := do
  let env ← getEnv
  let field (f : Name) := whnfD (mkApp (mkConst f) (mkConst svc))
  let isSome (e : Expr) := e.isAppOf ``Option.some
  let choices := isSome (← field ``Service.stepWith)
  let byHand := isSome (← field ``Service.checkWith)
  -- The service, and the function its definition applies (`withHoles {}`):
  -- a theorem about every hole variant covers the service too. Not a
  -- constructor (`{ ... }` applies `Service.mk`), which every service shares.
  let mut names : NameSet := NameSet.empty.insert svc
  if let some (.defnInfo d) := env.find? svc then
    if let some head := d.value.getAppFn.constName? then
      if let some (.defnInfo _) := env.find? head then names := names.insert head
  -- What the theorem must be about: the check `Service.check` runs (the
  -- library's one is `checkBuiltin` unless the service has its own) and the spec.
  let checks := if byHand then [``Service.check] else [``Service.check, ``Service.checkBuiltin]
  let proofs := (checkIffAttr.ext.getState env).toArray ++
    (env.header.moduleNames.size.fold (init := #[]) fun i _ acc =>
      acc ++ checkIffAttr.ext.getModuleEntries env i)
  let proofs ← proofs.filterM fun thm => do
    let some info := env.find? thm | return false
    let used := info.type.getUsedConstants
    return used.any names.contains && used.contains ``Service.Allowed && checks.any used.contains
  return ⟨choices, byHand, proofs⟩

/-- `#check_spec svc`: how `svc`'s answers are checked, and whether a theorem
proves the check agrees with the spec. -/
elab "#check_spec " svc:ident : command => Elab.Command.liftTermElabM do
  let name ← Elab.realizeGlobalConstNoOverloadWithInfo svc
  let some info := (← getEnv).find? name | throwError "unknown constant {name}"
  unless info.type.isConstOf ``Service do
    throwError "#check_spec: {name} is not a Service"
  let st ← checkStatus name
  let how := if st.byHand then "checked by hand (checkWith)"
    else if !st.choices then "no choices: the answer is compared with the step's"
    else "checked by the library (reveal, then the candidates)"
  let proof := if !st.needsProof then "nothing to prove"
    else if st.proofs.isEmpty then "not proved to agree with the spec"
    else s!"proved by {st.proofs.toList}"
  logInfo m!"{name}: {how}; {proof}"

end LeanGoSpec
