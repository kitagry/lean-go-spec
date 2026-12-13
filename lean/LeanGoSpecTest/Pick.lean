import LeanGoSpec
import LeanGoSpec.Check

/-!
A service whose answer is not unique, for the checks of choices: `next` shows
any item that is not hidden and not shown yet, and the spec does not say which.
`Holes.showHidden` lets a hidden item be chosen too; the spec's own `step` (its
one answer) always shows the first allowed item, so the hole is there only for
some choices.
-/

namespace Pick

open LeanGoSpec

structure Item where
  hidden : Bool
  shown : Bool

structure State where
  items : Table Item

inductive Err where
  | invalidInput
  | notFound
  | empty
  deriving Api

structure ItemView where
  id : Ref Item
  hidden : Bool
  shown : Bool
  deriving Api

inductive Op where
  | add (hidden : Bool)
  /-- Show one of the items that can be shown: the implementation picks which. -/
  | next
  | get (id : Ref Item)
  deriving Api

abbrev Op.Resp : Op → Type
  | .add _ => Ref Item
  | .next => Ref Item
  | .get _ => ItemView

/-- `next` chooses an item; the other operations choose nothing. -/
abbrev Op.Choice : Op → Type
  | .next => Ref Item
  | _ => Unit

structure Holes where
  /-- A hidden item may be shown. -/
  showHidden : Bool := false

def showable (h : Holes) (it : Item) : Bool := !it.shown && (!it.hidden || h.showHidden)

def ids (s : State) : List (Ref Item) := (List.range s.items.size).map (⟨·⟩)

def stepWith (h : Holes) (s : State) : (op : Op) → op.Choice → Option (Except Err (State × op.Resp))
  | .add hidden, () =>
    let (t, id) := s.items.insert ⟨hidden, false⟩
    some (.ok (⟨t⟩, id))
  | .next, c =>
    if (ids s).all (fun i => !((s.items.find i).map (showable h) |>.getD false)) then some (.error .empty)
    else match s.items.find c with
      | some it => if showable h it then some (.ok (⟨s.items.set c { it with shown := true }⟩, c)) else none
      | none => none
  | .get id, () => some <| match s.items.find id with
    | some it => .ok (s, ⟨id, it.hidden, it.shown⟩)
    | none => .error .notFound

/-- The spec's one answer: the first item not hidden and not shown, the choice a
careful implementation makes. With the hole open it is still allowed while a
visible item is left (once only hidden ones are, its `empty` is not), so the
hole only shows with other choices. -/
def step (h : Holes) (s : State) (op : Op) : Except Err (State × op.Resp) :=
  match op with
  | .next =>
    match (ids s).find? (fun i => (s.items.find i).map (showable {}) |>.getD false) with
    | some c => (stepWith h s .next c).getD (.error .empty)
    | none => .error .empty
  | .add hidden => (stepWith h s (.add hidden) ()).getD (.error .empty)
  | .get id => (stepWith h s (.get id) ()).getD (.error .empty)

/-- P1: a hidden item is never shown. -/
def noHiddenShown (s : State) : Bool := s.items.rows.all fun it => !(it.hidden && it.shown)

def withHoles (h : Holes) : Service where
  name := "pick"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step h
  Choice := Op.Choice
  stepWith := some (stepWith h)
  candidates s
    -- Every item, and one id past them: the choice of the `empty` error, which
    -- any choice gives when nothing can be shown.
    | .next => ids s ++ [⟨s.items.size⟩]
    | .add _ => [()]
    | .get _ => [()]
  reveal
    | .next, id => some id
    | _, _ => none
  invariants := [inv "P1 noHiddenShown" noHiddenShown]

@[api_service] def service : Service := withHoles {}

/-- The candidates cover every outcome the spec allows: what the library's check
needs to reject no allowed answer (`Service.checkBuiltin_iff`). -/
theorem cover (h : Holes) : (withHoles h).CandidatesCover := by
  unfold Service.CandidatesCover
  simp only [withHoles]
  intro s op c o hf
  cases op with
  | add hidden => exact ⟨(), List.mem_singleton.mpr rfl, hf⟩
  | get id => exact ⟨(), List.mem_singleton.mpr rfl, hf⟩
  | next =>
    simp only [stepWith] at hf
    split at hf
    · -- Nothing can be shown: every choice gives `empty`, the last candidate too.
      rename_i hall
      refine ⟨⟨s.items.size⟩, List.mem_append_right _ (List.mem_singleton.mpr rfl), ?_⟩
      simp only [stepWith, hall, ↓reduceIte]
      exact hf
    · rename_i hnot
      split at hf
      · rename_i it hit
        refine ⟨c, ?_, ?_⟩
        · have : c.idx < s.items.size := by
            simp only [Table.find, Table.size] at hit ⊢
            exact (List.getElem?_eq_some_iff.mp hit).1
          exact List.mem_append_left _ (List.mem_map.mpr ⟨c.idx, List.mem_range.mpr this, rfl⟩)
        · simp only [stepWith, hnot, hit]
          exact hf
      · simp at hf

@[check_iff] theorem check_iff (h : Holes) (s : (withHoles h).State) (op : (withHoles h).Op)
    (out : Except (withHoles h).Error ((withHoles h).Resp op)) :
    ((withHoles h).checkBuiltin s op out).isSome ↔ ∃ s', (withHoles h).Allowed s op out s' :=
  Service.checkBuiltin_iff (withHoles h) (cover h) s op out

end Pick
