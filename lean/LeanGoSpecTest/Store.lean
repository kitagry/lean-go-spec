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

-- A source that names a callee that does not exist breaks the pseudo-invariant "sources".
def badSys : System := { sys with sources := [("orders", .callee "nope" "list")] }
#guard ((badSys.toService.init ((), ([], ((), ())))).obs.isOk) == false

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
