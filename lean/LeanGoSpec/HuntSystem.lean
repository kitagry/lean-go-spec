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

def genEvent (sys : System) (op : HuntGen sys.caller.Op) (mix : Mix) (w : World sys) :
    Gen (Event sys) := do
  let user := do return Event.user (← op.gen)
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
def genEvents (sys : System) (op : HuntGen sys.caller.Op) (mix : Mix)
    (c : sys.caller.Config × sys.callee.Config) : Gen (List (Event sys)) := do
  let n ← genNatUpTo (← Gen.getSize)
  let mut w := sys.init c
  let mut evs := #[]
  for _ in [0:n] do
    let e ← genEvent sys op mix w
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

/-- The generators of a system, from those of both services (`hunt_gens%` of
each). Only the caller's operations are drawn; the callee's come from `send`. -/
def systemGens (sys : System) (caller : sys.caller.Gens) (callee : sys.callee.Gens)
    (mix : Mix := {}) : sys.toService.Gens :=
  let _ := caller.config
  let _ := callee.config
  { config := inferInstanceAs (HuntGen (sys.caller.Config × sys.callee.Config))
    op := ⟨return .user (← caller.op.gen), eventMapRefs caller.op⟩
    ops := genEvents sys caller.op mix
    mapCalls := eventMapCalls
    callRange := 12 }

end LeanGoSpec.Hunt
