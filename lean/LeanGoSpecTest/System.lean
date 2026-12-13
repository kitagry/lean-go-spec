import LeanGoSpecTest.Mall
import LeanGoSpec.HuntSystem
import LeanGoSpec.ServeSystem

/-! Composition (`System`), its hole hunt and its CLI, on the `Mall` fixture: a
caller that calls two services, one with rows made by its config. -/

open LeanGoSpec LeanGoSpec.Hunt LeanGoSpec.System

namespace SystemTest

derive_hunt_gens Mall.Buyer.service
derive_hunt_gens Shelf.service
derive_hunt_gens Mall.Bank.service

def gens (h : Mall.Holes) : (Mall.system h).toService.Gens := system_gens% (Mall.system h)

def found (h : Mall.Holes) (inv : String) (seed : Nat) : Bool :=
  let svc := (Mall.system h).toService
  (huntSeed svc (gens h) (svc.invariants.filter (·.name == inv)) 1000 seed).isSome

-- A callee's hole, which needs the network to deliver a request twice.
#guard found { dupCharge := true } "M1 oneCharge" 1
#guard (huntSeed (Mall.system {}).toService (gens {}) (Mall.system {}).toService.invariants 1000 1).isNone

def count2 : Shelf.Count := ⟨2, by decide⟩

def run (evs : List (Event Mall.mall)) : World Mall.mall :=
  let s := Mall.mall.toService
  evs.foldl (fun w e => match s.step w e with | .ok (w, _) => w | .error _ => w)
    (s.init ((), ([count2], ((), ()))))

-- The system's tables are the caller's and every callee's: the hunt draws
-- `Ref`s into the shelf's rows knowing the config made one.
#guard Mall.mall.toService.tables (run []) == [("Mall.Buyer.Buy", 0), ("Shelf.Row", 1), ("Shelf.Pick", 0), ("Mall.Bank.Entry", 0)]

-- `Obs` is read from the sources: the caller's `list` and the bank's `ledger`.
#guard match (run [.user (.buy ⟨0⟩)]).obs with
  | .ok o => o.buys.length == 1 && o.ledger.length == 0
  | .error _ => false
#guard match (run [.user (.buy ⟨0⟩), .deliver 1 .req]).obs with
  | .ok o => o.ledger.length == 1
  | .error _ => false

-- A source that names a callee, an operation or a field that does not exist, or
-- names a field twice, is an error when the system is declared.
/--
error: could not synthesize default value for field 'observe' of 'LeanGoSpec.System' using tactics
---
error: derive_observer: no callee named nope
-/
#guard_msgs in
example : System where
  name := "bad"
  caller := Mall.Buyer.service
  callees := .cons Shelf.service (.cons Mall.Bank.service .nil)
  Obs := Mall.Obs
  sources := [("buys", .caller "list"), ("ledger", .callee "nope" "ledger")]

/--
error: could not synthesize default value for field 'observe' of 'LeanGoSpec.System' using tactics
---
error: derive_observer: Mall.Buyer.Op has no operation lst
-/
#guard_msgs in
example : System where
  name := "bad"
  caller := Mall.Buyer.service
  callees := .cons Shelf.service (.cons Mall.Bank.service .nil)
  Obs := Mall.Obs
  sources := [("buys", .caller "lst"), ("ledger", .callee "bank" "ledger")]

-- `callerEach`: the caller's `get` on every row of its table, as the Go test reads it.
def eachSys : System where
  name := "each"
  caller := Mall.Buyer.service
  callees := .cons Shelf.service (.cons Mall.Bank.service .nil)
  Obs := Mall.Obs
  sources := [("buys", .callerEach "get"), ("ledger", .callee "bank" "ledger")]

def eachObs (n : Nat) : Except String Mall.Obs :=
  let s := eachSys.toService
  let w := (List.replicate n (Event.user (.buy ⟨0⟩) : Event eachSys)).foldl
    (fun w e => match s.step w e with | .ok (w, _) => w | .error _ => w) (s.init ((), ([count2], ((), ()))))
  w.obs

#guard match eachObs 3 with
  | .ok o => o.buys.map (·.id.idx) == [0, 1, 2]
  | .error _ => false
#guard match eachObs 0 with
  | .ok o => o.buys.isEmpty
  | .error _ => false

-- The system's CLI evaluates the invariants on an `Obs` the Go test sends.
def reply (line : String) : String := (handleSystemLine Mall.mall "h" line).compress

#guard reply "{\"$hello\":{}}" == "{\"ok\":{\"specHash\":\"h\"}}"
#guard reply "{\"$check\":{\"buys\":[{\"id\":0,\"row\":0,\"status\":\"done\"}],\"ledger\":[{\"key\":{\"n\":0}}]}}" ==
  "{\"ok\":[]}"
#guard reply "{\"$check\":{\"buys\":[{\"id\":0,\"row\":0,\"status\":\"done\"}],\"ledger\":[{\"key\":{\"n\":0}},{\"key\":{\"n\":0}}]}}" ==
  "{\"ok\":[\"M1 oneCharge\"]}"
#guard (reply "{\"$check\":{}}").startsWith "{\"protocolError\""

end SystemTest
