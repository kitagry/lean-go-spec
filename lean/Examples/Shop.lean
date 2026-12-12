import Examples.Shop.Reservation

/-!
Reservation + payment (compose's experiment) as one system, with the
invariants of money stated on what tests can observe: every reservation (the
reservation service's `get`) and the ledger (the payment service's `ledger`).
-/

namespace Examples.Shop

open LeanGoSpec Examples

structure Obs where
  reservations : List Reservation.ResView
  ledger : List Payment.Entry
  deriving Api

def observe (a : Reservation.State) (b : Payment.State) : Obs :=
  ⟨a.reservations.rows.zipIdx.map (fun (r, i) => ⟨⟨i⟩, r.amount, r.status⟩), b.entries.rows⟩

def activeCharges (o : Obs) (id : Nat) : Nat :=
  (o.ledger.filter fun e => e.key.res == id && e.status == .charged).length

def statusOf (o : Obs) (id : Nat) : Option Reservation.Status :=
  (o.reservations.find? (·.id.idx == id)).map (·.status)

/-- J1: at most one active (not refunded) charge per reservation. -/
def atMostOneCharge (o : Obs) : Bool :=
  o.reservations.all fun v => activeCharges o v.id.idx ≤ 1

/-- J2: money is held only for a reservation that is paid or on its way to or
from being paid. A cancelled or refunded reservation holds no charge. -/
def chargedOnlyIfPaid (o : Obs) : Bool :=
  o.ledger.all fun e => e.status != .charged ||
    statusOf o e.key.res ∈ [some .paying, some .confirmed, some .refunding]

/-- J3: a confirmed reservation has been charged. -/
def confirmedIsCharged (o : Obs) : Bool :=
  o.reservations.all fun v => v.status != .confirmed || activeCharges o v.id.idx ≥ 1

/-- The planted holes of compose. `{}` is the fixed system. -/
structure Holes where
  a : Bool := false
  b : Bool := false
  /-- (c) The payment service answers a refund of an unknown key without
  recording it, so a charge delivered after the refund goes through. -/
  c : Bool := false

/-- The payment step with hole (c). -/
def paymentStep (c : Bool) (s : Payment.State) : (op : Payment.Op) →
    Except Payment.ApiError (Payment.State × op.Resp)
  | .refund k => if c && (Payment.find? s k).isNone then .ok (s, .voided) else Payment.step s (.refund k)
  | op => Payment.step s op

def payment (h : Holes) : Service := { Payment.service with step := paymentStep h.c }

def system (h : Holes) : System where
  name := "shop"
  caller := Reservation.service
  callee := payment h
  calls := Reservation.calls { a := h.a, b := h.b }
  Obs := Obs
  observe := observe
  invariants := [
    inv "J1 atMostOneCharge" atMostOneCharge,
    inv "J2 chargedOnlyIfPaid" chargedOnlyIfPaid,
    inv "J3 confirmedIsCharged" confirmedIsCharged ]
  sources := [("reservations", .callerEach "get"), ("ledger", .callee "ledger")]

@[api_system] def shop : System := system {}

end Examples.Shop
