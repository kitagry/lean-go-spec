import Examples.Store
import LeanGoSpec.HuntSystem

/-! The order + stock + payment system: two callees, and `Obs` made from `sources`. -/

open LeanGoSpec LeanGoSpec.Hunt LeanGoSpec.System Examples

namespace StoreTest

def sys := Store.system {}

def amount3 : Payment.Amount := ⟨3, by decide, by decide⟩
def qty1 : Inventory.Qty := ⟨1, by decide, by decide⟩
def stock2 : Inventory.Stock := ⟨2, by decide⟩

def run (h : Store.Holes) (evs : List (Event (Store.system h))) : World (Store.system h) :=
  let s := (Store.system h).toService
  evs.foldl (fun w e => match s.step w e with | .ok (w, _) => w | .error _ => w)
    (s.init ((), ([stock2], ((), ()))))

/-- Place an order and deliver both requests and both replies. -/
def placed (h : Store.Holes) : List (Event (Store.system h)) :=
  [.user (.place [⟨⟨0⟩, qty1⟩] amount3), .deliver 0 .req, .deliver 1 .req, .deliver 0 .resp, .deliver 1 .resp]

-- The sources make Obs from the read operations of all three services.
#guard match (run {} (placed {})).obs with
  | .ok o => o.orders.map (·.status) == [.confirmed] && o.items.map (·.left) == [1] &&
      o.holds.length == 1 && o.ledger.length == 1
  | .error _ => false

-- A source that names a callee or an operation that does not exist is an error
-- when the system is declared.
/--
error: could not synthesize default value for field 'observe' of 'LeanGoSpec.System' using tactics
---
error: derive_observer: no callee named nope
-/
#guard_msgs in
example : System where
  name := "bad"
  caller := Order.service
  callees := .cons Inventory.service (.cons Payment.service .nil)
  Obs := Store.Obs
  sources := [("orders", .callee "nope" "list"), ("items", .callee "inventory" "items"),
              ("holds", .callee "inventory" "holds"), ("ledger", .callee "payment" "ledger")]

/--
error: could not synthesize default value for field 'observe' of 'LeanGoSpec.System' using tactics
---
error: derive_observer: Examples.Order.Op has no operation lst
-/
#guard_msgs in
example : System where
  name := "bad"
  caller := Order.service
  callees := .cons Inventory.service (.cons Payment.service .nil)
  Obs := Store.Obs
  sources := [("orders", .caller "lst"), ("items", .callee "inventory" "items"),
              ("holds", .callee "inventory" "holds"), ("ledger", .callee "payment" "ledger")]

/-- `callerEach`: the caller's `get` on every row of its table, as the Go test reads it. -/
def eachSys : System where
  name := "each"
  caller := Order.service
  callees := .cons Inventory.service (.cons Payment.service .nil)
  Obs := Store.Obs
  sources := [("orders", .callerEach "get"), ("items", .callee "inventory" "items"),
              ("holds", .callee "inventory" "holds"), ("ledger", .callee "payment" "ledger")]

def eachObs (n : Nat) : Except String Store.Obs :=
  let s := eachSys.toService
  let w := (List.replicate n (Event.user (.place [] amount3) : Event eachSys)).foldl
    (fun w e => match s.step w e with | .ok (w, _) => w | .error _ => w) (s.init ((), ([], ((), ()))))
  w.obs

#guard match eachObs 3 with
  | .ok o => o.orders.map (·.id.idx) == [0, 1, 2]
  | .error _ => false
#guard match eachObs 0 with
  | .ok o => o.orders.isEmpty
  | .error _ => false

-- A `Ref` into a table the caller does not have reads nothing in Lean but the
-- seen ids in Go, so it is an error rather than an empty list.
#guard match Order.service.toService.readEach (Order.service.init ()) "nope" (fun i => .get ⟨i⟩)
    _ (fun _ r => r) with
  | .ok _ => false
  | .error _ => true

-- Two sources for one field: the Go test would fill it twice.
/--
error: could not synthesize default value for field 'observe' of 'LeanGoSpec.System' using tactics
---
error: derive_observer: more than one source for the field orders of Obs
-/
#guard_msgs in
example : System where
  name := "bad"
  caller := Order.service
  callees := .cons Inventory.service (.cons Payment.service .nil)
  Obs := Store.Obs
  sources := [("orders", .caller "list"), ("orders", .callerEach "get"),
              ("items", .callee "inventory" "items"),
              ("holds", .callee "inventory" "holds"), ("ledger", .callee "payment" "ledger")]

-- Changing only `sources` would keep the old observer, so it does not type-check.
#guard_msgs (drop info) in
#check_failure ({ sys with sources := [("orders", .callee "nope" "list")] } : System)

derive_hunt_gens Examples.Order.service
derive_hunt_gens Examples.Inventory.service
derive_hunt_gens Examples.Payment.service

def gens (h : Store.Holes) : (Store.system h).toService.Gens := system_gens% (Store.system h)

def found (h : Store.Holes) (inv : String) : Bool :=
  let svc := (Store.system h).toService
  (huntSeed svc (gens h) (svc.invariants.filter (·.name == inv)) 1000 1).isSome

#guard found { h1 := true } "K1 settledIsConsistent"
#guard found { h2 := true } "K3 stockConserved"
#guard found { h3 := true } "K1 settledIsConsistent"
#guard (huntSeed (Store.system {}).toService (gens {}) (Store.system {}).toService.invariants 1000 1).isNone

end StoreTest
