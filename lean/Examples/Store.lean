import Examples.Order

/-!
Orders + stock + payments as one system, with the invariants stated on what
tests can observe: every order (the order service's `list`), the items and the
holds (the stock service's `items` and `holds`) and the ledger (the payment
service's `ledger`).
-/

namespace Examples.Store

open LeanGoSpec Examples

structure Obs where
  orders : List Order.OrderView
  items : List Inventory.ItemView
  holds : List Inventory.Hold
  ledger : List Payment.Entry
  deriving Api

def activeHolds (o : Obs) (id : Nat) : Nat :=
  (o.holds.filter fun h => h.key.order == id && h.status == .held).length

def activeCharges (o : Obs) (id : Nat) : Nat :=
  (o.ledger.filter fun e => e.key.res == id && e.status == .charged).length

def statusOf (o : Obs) (id : Nat) : Option Order.Status :=
  (o.orders.find? (·.id.idx == id)).map (·.status)

/-- K1: a settled order has both legs in place or neither: a confirmed order
holds its stock and is charged once, a failed or cancelled one has neither. -/
def settledIsConsistent (o : Obs) : Bool :=
  o.orders.all fun v => match v.status with
    | .confirmed => activeHolds o v.id.idx == 1 && activeCharges o v.id.idx == 1
    | .failed | .cancelled => activeHolds o v.id.idx == 0 && activeCharges o v.id.idx == 0
    | _ => true

/-- K2: an order holds stock at most once and is charged at most once. -/
def atMostOneHoldAndCharge (o : Obs) : Bool :=
  o.orders.all fun v => activeHolds o v.id.idx ≤ 1 && activeCharges o v.id.idx ≤ 1

def heldOf (o : Obs) (item : Nat) : Nat :=
  o.holds.foldl (init := 0) fun n h =>
    if h.status == .held then
      h.lines.foldl (init := n) fun n l => if l.sku.idx == item then n + l.qty.val else n
    else n

/-- K3: no stock is made or lost: for each item, what is left and what is held
add up to what it started with. -/
def stockConserved (o : Obs) : Bool :=
  o.items.all fun it => it.left + heldOf o it.id.idx == it.initial

/-- K4: stock is held and money charged only for an order that exists and has
not failed or been cancelled. -/
def noOrphan (o : Obs) : Bool :=
  let live (id : Nat) := statusOf o id ∈ [some .placing, some .confirmed, some .compensating, some .cancelling]
  o.holds.all (fun h => h.status != .held || live h.key.order) &&
    o.ledger.all (fun e => e.status != .charged || live e.key.res)

/-- The planted holes. `{}` is the fixed system. -/
structure Holes where
  /-- H1: when the stock is rejected the order fails without waiting for the charge. -/
  h1 : Bool := false
  /-- H2: the stock service gives a released hold back again on a second release.
  The order service sends a release again when it times out, and the network
  may duplicate it. -/
  h2 : Bool := false
  /-- H3: a charge that times out is taken as rejected. -/
  h3 : Bool := false

def all : Holes := ⟨true, true, true⟩

def system (h : Holes) : System where
  name := "store"
  caller := Order.withHoles { h1 := h.h1, h3 := h.h3 }
  callees := .cons (Inventory.withHoles { releaseTwice := h.h2 }) (.cons Payment.service .nil)
  Obs := Obs
  sources := [("orders", .caller "list"), ("items", .callee "inventory" "items"),
              ("holds", .callee "inventory" "holds"), ("ledger", .callee "payment" "ledger")]
  invariants := [
    inv "K1 settledIsConsistent" settledIsConsistent,
    inv "K2 atMostOneHoldAndCharge" atMostOneHoldAndCharge,
    inv "K3 stockConserved" stockConserved,
    inv "K4 noOrphan" noOrphan ]

@[api_system] def store : System := system {}

end Examples.Store
