import LeanGoSpec.Hunt
import LeanGoSpec.System

/-!
The hole hunt on a `System`: scenarios of user operations and network events.

An event that names a message picks one that is in flight at that point, so the
generator runs the system while it draws (compose: with message numbers drawn
blindly, almost every event named nothing and the holes were found 0 times in
10000). The weights of the event kinds are compose's: each fault kind a little,
none left out (a hole that needs a restart is not found without restarts).
-/

namespace LeanGoSpec.Hunt

open Plausible LeanGoSpec LeanGoSpec.System

structure Mix where
  user : Nat := 4
  deliver : Nat := 4
  drop : Nat := 1
  dup : Nat := 1
  timeout : Nat := 1
  restart : Nat := 1
  deriving Repr

def pickMsg (w : World sys) (mk : Nat → Dir → Event sys) : Gen (Option (Event sys)) := do
  let net := w.net.toArray
  if h : 0 < net.size then
    let m ← genElement net h
    return some (mk m.call m.dir)
  else return none

def genEvent (sys : System) (op : HuntGen sys.caller.Op) (mix : Mix) (rows : Rows) (w : World sys) :
    Gen (Event sys) := do
  let user := do return Event.user (← op.genWith rows)
  let total := mix.user + mix.deliver + mix.drop + mix.dup + mix.timeout + mix.restart
  let k ← genNatUpTo (total - 1)
  let orUser (e : Gen (Option (Event sys))) : Gen (Event sys) := do
    match ← e with
    | some e => return e
    | none => user
  if k < mix.user then user
  else if k < mix.user + mix.deliver then orUser (pickMsg w .deliver)
  else if k < mix.user + mix.deliver + mix.drop then orUser (pickMsg w .drop)
  else if k < mix.user + mix.deliver + mix.drop + mix.dup then orUser (pickMsg w .dup)
  else if k < mix.user + mix.deliver + mix.drop + mix.dup + mix.timeout then
    let waiting := w.waiting.toArray
    if h : 0 < waiting.size then return .timeout (← genElement waiting h).1
    else user
  else return .restart

/-- As long as `Gen.listOf` would make it, but each event drawn against the
world the earlier ones led to. -/
def genEvents (sys : System) (op : HuntGen sys.caller.Op) (mix : Mix) (rows : Rows)
    (c : sys.Config) : Gen (List (Event sys)) := do
  let n ← genNatUpTo (← Gen.getSize)
  let mut w := sys.init c
  let mut evs := #[]
  for _ in [0:n] do
    let e ← genEvent sys op mix rows w
    w := System.step w e
    evs := evs.push e
  return evs.toList

def eventMapRefs (op : HuntGen sys.caller.Op) (f : Nat → Nat) : Event sys → Event sys
  | .user o => .user (op.mapRefs f o)
  | e => e

def eventMapCalls (f : Nat → Nat) : Event sys → Event sys
  | .deliver c d => .deliver (f c) d
  | .drop c d => .drop (f c) d
  | .dup c d => .dup (f c) d
  | .timeout c => .timeout (f c)
  | e => e

/-- The generators of a system: the caller's operations and the configs of the
caller and every callee. `system_gens% sys` finds them from the instances
`derive_hunt_gens` made. Only the caller's operations are drawn; the callees'
come from `send`. -/
def systemGens (sys : System) (op : HuntGen sys.caller.Op) (config : HuntGen sys.Config)
    (mix : Mix := {}) : sys.toService.Gens :=
  { config := config
    op := ⟨fun rows => return .user (← op.genWith rows), eventMapRefs op⟩
    ops := genEvents sys op mix
    mapCalls := eventMapCalls
    callRange := 12 }

section Elab

open Lean Elab Term Meta

/-- `ty` with every component of a pair unfolded to the type it stands for
(`sys.callees.Configs` is `List Stock × (Unit × Unit)`), so instances are found
for the components. -/
partial def unfoldPairs (ty : Expr) : MetaM Expr := do
  let ty ← whnfD ty
  match ty.getAppFnArgs with
  | (``Prod, #[a, b]) => mkAppM ``Prod #[← unfoldPairs a, ← unfoldPairs b]
  | _ => return ty

/-- `system_gens% sys [mix]`: `systemGens` with the generators `derive_hunt_gens`
made for the caller and for each callee's config. -/
syntax "system_gens% " term:max (term:max)? : term

elab_rules : term
  | `(system_gens% $sys $[$mix]?) => do
    let sysE ← elabTerm sys (some (mkConst ``System))
    let inst (ty : Expr) : TermElabM Term := do
      let ty ← unfoldPairs ty
      match ← synthInstance? (mkApp (mkConst ``HuntGen) ty) with
      | some i => exprToSyntax i
      | none => throwError "system_gens%: no generator for {ty}; run derive_hunt_gens on the \
          services first"
    let op ← inst (mkApp (mkConst ``CallingService.Op) (mkApp (mkConst ``System.caller) sysE))
    let config ← inst (mkApp (mkConst ``System.Config) sysE)
    let mix ← match mix with
      | some m => pure m
      | none => `(({} : LeanGoSpec.Hunt.Mix))
    elabTerm (← `(LeanGoSpec.Hunt.systemGens $sys $op $config $mix)) none

end Elab

end LeanGoSpec.Hunt
