import LeanGoSpec

/-!
A search API whose order of results the spec leaves to the implementation,
after the approach of https://www.m3tech.blog/entry/lean-api-verification:
the spec allows any ranking of the hits, and a check written by hand decides
whether an answer is one of them, proved to agree with the spec (`check_iff`).

`search kw page` answers the ids of one page of the items that match `kw` and
can be shown now (not hidden, within their period), and how many there are.
-/

namespace Examples.Search

open LeanGoSpec

/-- An item, as the config sets it up. -/
structure ItemDef where
  tags : List String
  hidden : Bool
  /-- Shown from this minute on, until `before` (excluded). -/
  since : Nat
  before : Nat
  deriving Api

structure Setup where
  items : List ItemDef
  /-- The minute the searches happen at. -/
  now : Nat
  deriving Api

structure Item where
  d : ItemDef

structure State where
  items : Table Item
  now : Nat

structure Page where
  start : Nat
  rows : Nat
  hstart : start ≤ 50
  hrows : 1 ≤ rows
  hmax : rows ≤ 20
  deriving Api

structure Result where
  ids : List (Ref Item)
  numFound : Nat
  deriving Api, DecidableEq

inductive ApiError where
  | invalidInput
  deriving Api

inductive Op where
  | search (kw : String) (page : Page)
  deriving Api

abbrev Op.Resp : Op → Type
  | .search .. => Result

/-- The implementation ranks the hits as it likes. -/
abbrev Op.Choice : Op → Type
  | .search .. => List (Ref Item)

def shown (now : Nat) (d : ItemDef) : Bool := !d.hidden && d.since ≤ now && now < d.before

/-- The items that match `kw` and can be shown, in table order. -/
def hits (s : State) (kw : String) : List (Ref Item) :=
  ((List.range s.items.size).filter fun i =>
    match s.items.find ⟨i⟩ with
    | some it => it.d.tags.contains kw && shown s.now it.d
    | none => false).map (⟨·⟩)

/-- One page of a ranking of the hits; any ranking that is a permutation of the hits is allowed. -/
def stepWith (s : State) : (op : Op) → op.Choice → Option (Except ApiError (State × op.Resp))
  | .search kw p, order =>
    if order.isPerm (hits s kw) then
      some (.ok (s, ⟨(order.drop p.start).take p.rows, (hits s kw).length⟩))
    else none

/-- The check: the ids are distinct hits, as many as one page of them holds, and
the count is the number of hits. No ranking is needed to decide it. -/
def checkSpec (s : State) (kw : String) (p : Page) (r : Result) : Bool :=
  let h := hits s kw
  decide r.ids.Nodup && r.ids.all (h.contains ·) && r.ids.length == min p.rows (h.length - p.start) &&
    r.numFound == h.length

def checkWith (s : State) : (op : Op) → Except ApiError op.Resp → Option State
  | .search kw p, .ok r => if checkSpec s kw p r then some s else none
  | .search .., .error _ => none

@[api_service]
def service : Service where
  name := "search"
  Config := Setup
  State := State
  init c := ⟨⟨c.items.map (⟨·⟩)⟩, c.now⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step s op := match op with
    | .search kw p => .ok (s, ⟨((hits s kw).drop p.start).take p.rows, (hits s kw).length⟩)
  Choice := Op.Choice
  stepWith := some stepWith
  candidates s
    | .search kw _ => [hits s kw]
  answerEq _ a b := decide (a = b)
  checkWith := some checkWith

/-! ## The check agrees with the spec -/

theorem hits_nodup (s : State) (kw : String) : (hits s kw).Nodup := by
  unfold hits
  exact List.Pairwise.map _ (fun a b h e => h (Ref.mk.inj e)) ((List.nodup_range).filter _)

/-- A page `ids` of some ranking of the distinct items `h` exists exactly when
`ids` are distinct items of `h`, as many as the page holds. -/
theorem page_of_perm_iff (h ids : List (Ref Item)) (hn : h.Nodup) (k n : Nat) :
    (∃ order : List (Ref Item), order.Perm h ∧ (order.drop k).take n = ids) ↔
      ids.Nodup ∧ (∀ x ∈ ids, x ∈ h) ∧ ids.length = min n (h.length - k) := by
  constructor
  · rintro ⟨order, hp, rfl⟩
    have hon : order.Nodup := hp.nodup_iff.mpr hn
    refine ⟨(hon.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _), ?_, ?_⟩
    · intro x hx
      exact hp.subset ((List.take_sublist _ _).subset hx |> (List.drop_sublist _ _).subset)
    · simp [List.length_take, List.length_drop, hp.length_eq]
  · rintro ⟨hnd, hsub, hlen⟩
    let rest := h.filter (· ∉ ids)
    have hperm : (ids ++ rest).Perm h := by
      refine (List.perm_ext_iff_of_nodup ?_ hn).mpr ?_
      · refine List.nodup_append.mpr ⟨hnd, hn.filter _, ?_⟩
        intro a ha b hb hab
        subst hab
        simp [rest] at hb
        exact hb.2 ha
      · intro a
        by_cases hai : a ∈ ids
        · simp [rest, hai, hsub a hai]
        · simp [rest, hai]
    have hrest : rest.length + ids.length = h.length := by
      have := hperm.length_eq
      simp at this
      omega
    -- The rest of the hits around the page: `k` of them first.
    refine ⟨rest.take k ++ ids ++ rest.drop k, ?_, ?_⟩
    · refine List.Perm.trans ?_ hperm
      have h1 : (rest.take k ++ ids ++ rest.drop k).Perm (ids ++ (rest.take k ++ rest.drop k)) := by
        rw [List.append_assoc]
        exact List.perm_append_comm.trans (by
          rw [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm)
      simpa using h1
    · by_cases hk : k ≤ rest.length
      · have htk : (rest.take k).length = k := by simp [List.length_take, hk]
        rw [List.append_assoc, List.drop_left' htk, List.take_append]
        by_cases hn' : n ≤ ids.length
        · have : ids.length = n := by omega
          rw [List.take_of_length_le (Nat.le_of_eq this), Nat.sub_eq_zero_of_le (Nat.le_of_eq this.symm)]
          simp
        · have : ids.length = h.length - k := by omega
          have hz : rest.drop k = [] := List.drop_eq_nil_of_le (by omega)
          simp [hz, List.take_of_length_le (Nat.le_of_lt (Nat.lt_of_not_le hn'))]
      · have hz : ids.length = 0 := by omega
        have hids : ids = [] := List.length_eq_zero_iff.mp hz
        subst hids
        have h1 : rest.drop k = [] := List.drop_eq_nil_of_le (by omega)
        have h2 : rest.take k = rest := List.take_of_length_le (by omega)
        simp [h1, h2]

@[check_iff] theorem check_iff (s : service.State) (op : service.Op) (out : Except service.Error (service.Resp op)) :
    (service.check s op out).isSome ↔ ∃ s', service.Allowed s op out s' := by
  cases op with
  | search kw p =>
  cases out with
  | error e =>
    -- The spec never answers an error, and the check never accepts one.
    simp only [Service.check, service, checkWith, Service.Allowed]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s' c o ho
    simp only [stepWith] at ho
    split at ho
    · cases ho; simp [Service.outcomeState]
    · cases ho
  | ok r =>
    have key := page_of_perm_iff (hits s kw) r.ids (hits_nodup s kw) p.start p.rows
    simp only [Service.check, service, checkWith, Service.Allowed]
    constructor
    · intro hc
      by_cases hcs : checkSpec s kw p r = true
      · simp only [checkSpec, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem,
          decide_eq_true_eq] at hcs
        obtain ⟨⟨⟨hnd, hall⟩, hlen⟩, hnum⟩ := hcs
        obtain ⟨order, hp, hpage⟩ := key.mpr ⟨hnd, hall, hlen⟩
        refine ⟨s, order, .ok (s, ⟨(order.drop p.start).take p.rows, (hits s kw).length⟩), ?_, ?_⟩
        · simp only [stepWith, List.isPerm_iff.mpr hp, ↓reduceIte]
        · simp only [Service.outcomeState, hpage]
          cases r
          simp_all
      · simp [hcs] at hc
    · rintro ⟨s', c, o, ho, hs⟩
      simp only [stepWith] at ho
      split at ho
      · rename_i hp
        cases ho
        simp only [Service.outcomeState, decide_eq_true_eq] at hs
        split at hs
        · rename_i hr
          simp only [decide_eq_true_eq] at hr
          subst hr
          obtain ⟨hnd, hall, hlen⟩ := key.mp ⟨c, List.isPerm_iff.mp hp, rfl⟩
          have hall' : ∀ x ∈ List.take p.rows (List.drop p.start c), x ∈ hits s kw := hall
          simp only [checkSpec, hnd, hlen, decide_true, Bool.true_and, beq_self_eq_true, Bool.and_true,
            List.all_eq_true, List.contains_iff_mem]
          split
          · rfl
          · rename_i hno; exact absurd (fun x hx => by simpa using hall' x hx) hno
        · cases hs
      · cases ho

end Examples.Search
