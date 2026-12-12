import Payment

/-!
Reservation service composed with the payment service over an unreliable network.

The global state is the reservations, the payment ledger and the messages in
flight. One `Event` is one step of the whole system: a user operation on the
reservation service, or something the environment does to a message (deliver
any one of them, so delivery can be reordered; lose one; duplicate one), or a
timeout firing in the reservation service (resend) or the reservation process
restarting. Nondeterminism is which event a scenario picks next.

`Holes` plants the three holes of the experiment; `Holes.none` is the fixed spec
and the one the reference CLI serves.
-/

namespace Compose

open Lean (ToJson FromJson)

def maxAmount : Nat := 100

inductive Status where
  | pending
  /-- A charge was sent; its outcome is not known yet. -/
  | paying
  | confirmed
  /-- A refund was sent; its outcome is not known yet. -/
  | refunding
  | refunded
  | cancelled
  deriving DecidableEq, Repr, ToJson, FromJson

structure Res where
  id : Nat
  amount : Nat
  status : Status
  /-- Part of the idempotency key. The fixed spec never changes it. -/
  attempt : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

def Res.key (r : Res) : Payment.Key := ⟨r.id, r.attempt⟩

/-- A request to the payment service, or its reply carrying the request it answers. -/
inductive Msg where
  | req (op : Payment.Op)
  | resp (op : Payment.Op) (r : Except Payment.ApiError Payment.Response)
  deriving Repr

instance : ToJson (Except Payment.ApiError Payment.Response) where
  toJson
    | .ok r => Lean.Json.mkObj [("ok", Lean.toJson r)]
    | .error e => Lean.Json.mkObj [("error", Lean.toJson e)]

deriving instance ToJson for Msg

/-- Reservation ids are list positions, as in phase 0. -/
structure State where
  reservations : List Res
  payment : Payment.State
  net : List Msg
  deriving Repr, ToJson

def State.init : State := ⟨[], .init, []⟩

/-! ## User-facing API of the reservation service -/

inductive ApiError where
  | invalidInput
  | notFound
  | invalidTransition
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Op where
  | create (amount : Nat)
  /-- On `pending` starts the payment; on `paying` resends the charge. -/
  | confirm (id : Nat)
  /-- Only an unpaid (`pending`) reservation can be cancelled. -/
  | cancel (id : Nat)
  /-- On `paying` or `confirmed` sends a refund; on `refunding` resends it.
  Allowed on `paying` so a user can give up on a charge whose outcome is unknown. -/
  | refund (id : Nat)
  | get (id : Nat)
  deriving DecidableEq, Repr, ToJson, FromJson

structure ResView where
  id : Nat
  amount : Nat
  status : Status
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Response where
  | created (id : Nat)
  | ok
  | reservation (r : ResView)
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Event where
  | user (op : Op)
  /-- Deliver the `i`-th message in flight. Any index may go first: reordering. -/
  | deliver (i : Nat)
  /-- Lose the `i`-th message: a request lost before it is applied, or a reply
  lost after it was applied. Either way the sender sees a timeout. -/
  | drop (i : Nat)
  /-- The network delivers the `i`-th message twice. -/
  | dup (i : Nat)
  /-- A timeout fires in the reservation service and it resends. -/
  | retry (id : Nat)
  /-- The reservation process restarts. Only state it did not persist is lost. -/
  | crash (id : Nat)
  deriving DecidableEq, Repr, ToJson, FromJson

/-! ## Planted holes -/

structure Holes where
  /-- (a) Every resend uses a fresh idempotency key. -/
  a : Bool := false
  /-- (b) `paying` is kept only in memory, so a restart drops the reservation back
  to `pending`, and every confirm makes a fresh key. A confirm redone after the
  restart charges again. -/
  b : Bool := false
  /-- (c) The payment service answers a refund of an unknown key with `notFound`
  and records nothing, so a charge delivered after the refund goes through. -/
  c : Bool := false

def Holes.none : Holes := {}

/-! ## Steps -/

def payStep (h : Holes) : Payment.Step
  | s, .refund k =>
    if h.c && (Payment.find? s k).isNone then .error .notFound else Payment.refund s k
  | s, op => Payment.step s op

def setRes (s : State) (r : Res) : State :=
  { s with reservations := s.reservations.set r.id r }

def send (s : State) (op : Payment.Op) : State := { s with net := s.net ++ [.req op] }

def sendCharge (s : State) (r : Res) : State :=
  send (setRes s r) (.charge r.key r.amount)

def sendRefund (s : State) (r : Res) : State :=
  send (setRes s r) (.refund r.key)

/-- Resend whatever `r` is waiting for. With hole (a) the charge gets a new key. -/
def resend (h : Holes) (s : State) (r : Res) : State :=
  match r.status with
  | .paying => sendCharge s (if h.a then { r with attempt := r.attempt + 1 } else r)
  | .refunding => sendRefund s r
  | _ => s

def findRes (s : State) (id : Nat) : Except ApiError Res :=
  match s.reservations[id]? with
  | some r => .ok r
  | none => .error .notFound

def userStep (h : Holes) (s : State) : Op → Except ApiError (State × Response)
  | .create amount =>
    if 1 ≤ amount ∧ amount ≤ maxAmount then
      let id := s.reservations.length
      .ok ({ s with reservations := s.reservations ++ [⟨id, amount, .pending, 0⟩] }, .created id)
    else .error .invalidInput
  | .confirm id => do
    let r ← findRes s id
    match r.status with
    | .pending =>
      let r := { r with status := .paying, attempt := if h.b then r.attempt + 1 else r.attempt }
      return (sendCharge s r, .ok)
    | .paying => return (resend h s r, .ok)
    | _ => throw .invalidTransition
  | .cancel id => do
    let r ← findRes s id
    match r.status with
    | .pending => return (setRes s { r with status := .cancelled }, .ok)
    | _ => throw .invalidTransition
  | .refund id => do
    let r ← findRes s id
    match r.status with
    | .paying | .confirmed => return (sendRefund s { r with status := .refunding }, .ok)
    | .refunding => return (resend h s r, .ok)
    | _ => throw .invalidTransition
  | .get id => do
    let r ← findRes s id
    return (s, .reservation ⟨r.id, r.amount, r.status⟩)

/-- The reservation service handling a reply from the payment service.
A reply is matched to the reservation by status only, not by the key's
`attempt`: a reply that arrives when the reservation no longer waits is
ignored, but with holes (a)/(b) a reply for an older key is taken as the
answer to the current one. The fixed spec never changes the key. -/
def onReply (s : State) : Payment.Op → Except Payment.ApiError Payment.Response → State
  | .charge k _, r =>
    match s.reservations[k.res]? with
    | some res =>
      if res.status = .paying then
        match r with
        | .ok (.charged _) => setRes s { res with status := .confirmed }
        | .error _ => setRes s { res with status := .pending }
        | .ok _ => s
      else s
    | none => s
  | .refund k, r =>
    match s.reservations[k.res]? with
    | some res =>
      if res.status = .refunding then
        match r with
        -- `notFound` (holey payment) is read as "nothing was charged".
        | .ok .refunded | .ok .voided | .error .notFound => setRes s { res with status := .refunded }
        | _ => s
      else s
    | none => s
  | .ledger, _ => s

def removeAt (xs : List α) (i : Nat) : List α := xs.take i ++ xs.drop (i + 1)

def deliver (h : Holes) (s : State) (i : Nat) : State :=
  match s.net[i]? with
  | none => s
  | some m =>
    let s := { s with net := removeAt s.net i }
    match m with
    | .req op =>
      let (p, r) := Payment.runStep (payStep h) s.payment op
      { s with payment := p, net := s.net ++ [.resp op r] }
    | .resp op r => onReply s op r

/-- Environment events always succeed; an index or id that points nowhere is a no-op. -/
def step (h : Holes) (s : State) : Event → State × Except ApiError Response
  | .user op =>
    match userStep h s op with
    | .ok (s', r) => (s', .ok r)
    | .error e => (s, .error e)
  | .deliver i => (deliver h s i, .ok .ok)
  | .drop i => ({ s with net := removeAt s.net i }, .ok .ok)
  | .dup i =>
    match s.net[i]? with
    | some m => ({ s with net := s.net ++ [m] }, .ok .ok)
    | none => (s, .ok .ok)
  | .retry id =>
    match s.reservations[id]? with
    | some r => (resend h s r, .ok .ok)
    | none => (s, .ok .ok)
  | .crash id =>
    match s.reservations[id]? with
    | some r => if h.b && r.status = .paying then (setRes s { r with status := .pending }, .ok .ok)
                else (s, .ok .ok)
    | none => (s, .ok .ok)

def run (h : Holes) (s : State) (evs : List Event) : State :=
  evs.foldl (fun s e => (step h s e).1) s

def trace (h : Holes) (s : State) : List Event → List State
  | [] => [s]
  | e :: evs => s :: trace h (step h s e).1 evs

/-! ## Invariants of the whole system -/

def activeCharges (s : State) (id : Nat) : List Payment.Entry :=
  s.payment.entries.filter fun e => e.key.res = id ∧ e.status = .charged

def statusOf (s : State) (id : Nat) : Option Status := (s.reservations[id]?).map (·.status)

/-- J1: at most one active (not refunded) charge per reservation. -/
def atMostOneCharge (s : State) : Prop :=
  ∀ r ∈ s.reservations, (activeCharges s r.id).length ≤ 1

/-- J2: money is held only for a reservation that is paid or on its way to or
from being paid. A cancelled or refunded reservation holds no charge. -/
def chargedOnlyIfPaid (s : State) : Prop :=
  ∀ e ∈ s.payment.entries, e.status = .charged →
    statusOf s e.key.res = some .paying ∨ statusOf s e.key.res = some .confirmed ∨
    statusOf s e.key.res = some .refunding

/-- J3: a confirmed reservation has been charged. -/
def confirmedIsCharged (s : State) : Prop :=
  ∀ r ∈ s.reservations, r.status = .confirmed → activeCharges s r.id ≠ []

def Inv (s : State) : Prop := atMostOneCharge s ∧ chargedOnlyIfPaid s ∧ confirmedIsCharged s

instance (s : State) : Decidable (atMostOneCharge s) := by
  unfold atMostOneCharge; infer_instance
instance (s : State) : Decidable (chargedOnlyIfPaid s) := by
  unfold chargedOnlyIfPaid; infer_instance
instance (s : State) : Decidable (confirmedIsCharged s) := by
  unfold confirmedIsCharged; infer_instance
instance (s : State) : Decidable (Inv s) := by
  unfold Inv; infer_instance

def violations (s : State) : List String :=
  (if atMostOneCharge s then [] else ["J1 atMostOneCharge"]) ++
  (if chargedOnlyIfPaid s then [] else ["J2 chargedOnlyIfPaid"]) ++
  (if confirmedIsCharged s then [] else ["J3 confirmedIsCharged"])

end Compose
