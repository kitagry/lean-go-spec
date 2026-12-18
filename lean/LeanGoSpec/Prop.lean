import Lean
import LeanGoSpec.Str

/-!
The forms of an entity's `Prop` field that translate to Go: comparisons,
`∧ ∨ ¬`, number literals, constants that evaluate to a number, `String.length`,
`List.length`, `Str.trim` (spaces at either end dropped) and `Str.NoneOf s cs`
(none of the characters of the literal `cs`). Both the Lean validator's error text and the Go check are
rendered from this one tree, so the two sides name a broken rule the same way.
-/

namespace LeanGoSpec

open Lean Meta

inductive PExpr where
  | var (name : Name)
  | nat (n : Nat)
  /-- A constant that evaluates to `value`; Go gets a `const` of the same name. -/
  | const (name : Name) (value : Nat)
  | strLen (e : PExpr)
  | listLen (e : PExpr)
  | trim (e : PExpr)
  | noneOf (e : PExpr) (chars : String)
  /-- `op` is one of `≤ < ≥ > = ≠`. -/
  | cmp (op : String) (a b : PExpr)
  | and (a b : PExpr)
  | or (a b : PExpr)
  | not (a : PExpr)
  deriving Inhabited, Repr

def natValue? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← evalNat e |>.run then return some n
  let e ← whnfD e
  match e with
  | .lit (.natVal n) => return some n
  | _ => return none

partial def PExpr.parseM (e : Expr) : ExceptT MessageData MetaM PExpr := do
  let e ← instantiateMVars e
  let bin (op : String) (a b : Expr) := do return PExpr.cmp op (← parseM a) (← parseM b)
  match e.getAppFnArgs with
  | (``LE.le, #[_, _, a, b]) => bin "≤" a b
  | (``LT.lt, #[_, _, a, b]) => bin "<" a b
  | (``GE.ge, #[_, _, a, b]) => bin "≥" a b
  | (``GT.gt, #[_, _, a, b]) => bin ">" a b
  | (``Eq, #[_, a, b]) => bin "=" a b
  | (``Ne, #[_, a, b]) => bin "≠" a b
  | (``And, #[a, b]) => return .and (← parseM a) (← parseM b)
  | (``Or, #[a, b]) => return .or (← parseM a) (← parseM b)
  | (``Not, #[a]) => return .not (← parseM a)
  | (``String.length, #[a]) => return .strLen (← parseM a)
  | (``List.length, #[_, a]) => return .listLen (← parseM a)
  | (``LeanGoSpec.Str.trim, #[a]) => return .trim (← parseM a)
  | (``LeanGoSpec.Str.NoneOf, #[a, cs]) =>
    match (← whnfD cs) with
    | .lit (.strVal s) => return .noneOf (← parseM a) s
    | _ => throwThe MessageData m!"Str.NoneOf takes a string literal: {cs}"
  | (``OfNat.ofNat, #[_, n, _]) =>
    match ← natValue? n with
    | some n => return .nat n
    | none => throwThe MessageData m!"not a number literal: {e}"
  | _ =>
    match e with
    | .fvar id => return .var (← id.getDecl).userName
    | .lit (.natVal n) => return .nat n
    | .const c _ =>
      match ← natValue? e with
      | some v => return .const c v
      | none => throwThe MessageData m!"{c} does not evaluate to a number"
    | _ => throwThe MessageData m!"not a form that translates to Go: {e}"

def PExpr.parse (e : Expr) : MetaM (Except MessageData PExpr) := (parseM e).run

def PExpr.atomic : PExpr → Bool
  | .var _ | .nat _ | .const .. | .strLen _ | .listLen _ | .trim _ => true
  | _ => false

/-- Lean-like text, as in the source (`1 ≤ val`). -/
partial def PExpr.text : PExpr → String
  | .var n => n.toString
  | .nat n => toString n
  | .const c _ => c.getString!
  | .strLen e => s!"{e.text}.length"
  | .listLen e => s!"{e.text}.length"
  | .trim e => s!"(Str.trim {e.text})"
  | .noneOf e cs => s!"Str.NoneOf {e.text} {(Json.str cs).compress}"
  | .cmp op a b => s!"{a.text} {op} {b.text}"
  | .and a b => s!"{paren a} ∧ {paren b}"
  | .or a b => s!"{paren a} ∨ {paren b}"
  | .not a => s!"¬{paren a}"
where
  paren (e : PExpr) : String := if e.atomic || e matches .cmp .. then e.text else s!"({e.text})"

end LeanGoSpec
