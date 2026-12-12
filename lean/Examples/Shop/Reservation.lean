import Examples.Payment

/-!
The reservation service of the compose experiment (`lean/Compose.lean`), as a
caller of the payment service.

  pending --confirm--> paying --(charge ok)--> confirmed
     |                   |  \--(charge error)--> pending
   cancel              refund                      |
     v                   v                       refund
  cancelled          refunding <-------------------+
                         |
                  (refund ok)
                         v
                      refunded

`paying` / `refunding` mean "a request was sent and its outcome is not known
yet". `refund` is allowed on `paying` so a user can give up on a charge whose
outcome is unknown. Confirm and refund answer "accepted"; whether the money
moved is seen with `get`.
-/

namespace Examples.Shop.Reservation

open LeanGoSpec

inductive Status where
  | pending
  | paying
  | confirmed
  | refunding
  | refunded
  | cancelled
  deriving Api, DecidableEq

structure Res where
  amount : Payment.Amount
  status : Status
  /-- Part of the idempotency key. The fixed spec never changes it. -/
  attempt : Nat

structure State where
  reservations : Table Res

inductive ApiError where
  | invalidInput
  | notFound
  | invalidTransition
  deriving Api

structure ResView where
  id : Ref Res
  amount : Payment.Amount
  status : Status
  deriving Api

inductive Op where
  | create (amount : Payment.Amount)
  /-- On `pending` starts the payment; on `paying` resends the charge. -/
  | confirm (id : Ref Res)
  /-- Only an unpaid (`pending`) reservation can be cancelled. -/
  | cancel (id : Ref Res)
  /-- On `paying` or `confirmed` sends a refund; on `refunding` resends it. -/
  | refund (id : Ref Res)
  | get (id : Ref Res)
  deriving Api

abbrev Op.Resp : Op → Type
  | .create _ => Ref Res
  | .get _ => ResView
  | _ => Unit

def key (id : Ref Res) (r : Res) : Payment.Key := ⟨id.idx, r.attempt⟩

def find (s : State) (id : Ref Res) : Except ApiError Res :=
  (s.reservations.find id).orThrow .notFound

def update (s : State) (id : Ref Res) (r : Res) : State :=
  { s with reservations := s.reservations.set id r }

/-- The planted holes of compose. `{}` is the fixed spec. -/
structure Holes where
  /-- (a) Every resend after a timeout uses a fresh idempotency key. -/
  a : Bool := false
  /-- (b) `paying` is not persisted: a restart drops it back to `pending`, and
  every confirm makes a fresh key. A confirm redone after the restart charges again. -/
  b : Bool := false

/-- It calls one service: the payment service. -/
abbrev Callees : List Sig := [Payment.service.sig]

def pay (outs : List Payment.Op) : List (Out Callees) := outs.map (Out.to Payment.service)

def sendPay (h : Holes) (s : State) : (op : Op) →
    Except ApiError (State × op.Resp × List Payment.Op)
  | .create amount =>
    let (t, id) := s.reservations.insert ⟨amount, .pending, 0⟩
    return ({ s with reservations := t }, id, [])
  | .confirm id => do
    let r ← find s id
    match r.status with
    | .pending =>
      let r := { r with status := .paying, attempt := if h.b then r.attempt + 1 else r.attempt }
      return (update s id r, (), [.charge (key id r) r.amount])
    | .paying => return (s, (), [.charge (key id r) r.amount])
    | _ => throw .invalidTransition
  | .cancel id => do
    let r ← find s id
    match r.status with
    | .pending => return (update s id { r with status := .cancelled }, (), [])
    | _ => throw .invalidTransition
  | .refund id => do
    let r ← find s id
    match r.status with
    | .paying | .confirmed => return (update s id { r with status := .refunding }, (), [.refund (key id r)])
    | .refunding => return (s, (), [.refund (key id r)])
    | _ => throw .invalidTransition
  | .get id => do
    let r ← find s id
    return (s, ⟨id, r.amount, r.status⟩, [])

/-- Set the status of the reservation `k` is for, if it is in `from`. A reply
for a reservation that no longer waits is ignored. -/
def settle (s : State) (k : Payment.Key) (fr to : Status) : State :=
  match s.reservations.find ⟨k.res⟩ with
  | some r => if r.status = fr then update s ⟨k.res⟩ { r with status := to } else s
  | none => s

def onReply (s : State) : (out : Payment.Op) → Except Payment.ApiError out.Resp →
    State × List Payment.Op
  | .charge k _, .ok _ => (settle s k .paying .confirmed, [])
  | .charge k _, .error _ => (settle s k .paying .pending, [])
  | .refund k, .ok _ => (settle s k .refunding .refunded, [])
  | _, _ => (s, [])

/-- A timed-out request is resent while the reservation still waits for it. -/
def onTimeout (h : Holes) (s : State) : Payment.Op → State × List Payment.Op
  | .charge k amount =>
    match s.reservations.find ⟨k.res⟩ with
    | some r =>
      if r.status = .paying then
        if h.a then
          let r := { r with attempt := r.attempt + 1 }
          (update s ⟨k.res⟩ r, [.charge (key ⟨k.res⟩ r) amount])
        else (s, [.charge k amount])
      else (s, [])
    | none => (s, [])
  | .refund k =>
    match s.reservations.find ⟨k.res⟩ with
    | some r => if r.status = .refunding then (s, [.refund k]) else (s, [])
    | none => (s, [])
  | .ledger => (s, [])

def restart (h : Holes) (s : State) : State :=
  if h.b then
    ⟨⟨s.reservations.rows.map fun r => if r.status = .paying then { r with status := .pending } else r⟩⟩
  else s

def send (h : Holes) (s : State) (op : Op) : Except ApiError (State × op.Resp × List (Out Callees)) :=
  (sendPay h s op).map fun (s, r, outs) => (s, r, pay outs)

def withHoles (h : Holes) : CallingService where
  name := "reservation"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  callees := Callees
  send := send h
  links := .cons
    { onReply := fun s op r => let (s, outs) := onReply s op r; (s, pay outs)
      onTimeout := fun s op => let (s, outs) := onTimeout h s op; (s, pay outs) } .nil
  restart := restart h

def service : CallingService := withHoles {}

end Examples.Shop.Reservation
