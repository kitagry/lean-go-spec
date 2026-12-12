import Lean.Data.Json

/-!
Types shared by the holey spec (`HoleHunt/Holey.lean`) and the fixed spec (`Spec.lean`).

Plain Lean on purpose: no DSL or attributes yet. The phase 0 question is what a
user has to write by hand, so the generator can later take it over.
-/

namespace Reservation

open Lean (ToJson FromJson)

def maxCapacity : Nat := 1000
def maxSeatsPerReservation : Nat := 10

/-! ## Entities with invariants (input validation; maps to Go `NewX`) -/

structure Capacity where
  val : Nat
  h : val ≤ maxCapacity

def Capacity.mk? (n : Nat) : Option Capacity :=
  if h : n ≤ maxCapacity then some ⟨n, h⟩ else none

structure Seats where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxSeatsPerReservation

def Seats.mk? (n : Nat) : Option Seats :=
  if h : 1 ≤ n ∧ n ≤ maxSeatsPerReservation then some ⟨n, h.1, h.2⟩ else none

inductive Status where
  | pending
  | confirmed
  | cancelled
  | refunded
  deriving DecidableEq, Repr, ToJson, FromJson

/-- `payments` / `refunds` count money movements for this reservation, so that
"refund at most once" and "refund only what was paid" can be stated per entity. -/
structure Reservation where
  id : Nat
  seats : Seats
  status : Status
  payments : Nat
  refunds : Nat

/-- Reservation ids are list positions: `create` appends and `nextId` is the length.
This keeps lookups and updates as `xs[i]?` / `List.set`, which have lemmas in core. -/
structure State where
  capacity : Capacity
  reservations : List Reservation

def State.init (c : Capacity) : State := ⟨c, []⟩

/-! ## Operations and their observable results -/

inductive ApiError where
  | invalidInput
  | notFound
  | soldOut
  | invalidTransition
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Op where
  | create (seats : Nat)
  | confirm (id : Nat)
  | cancel (id : Nat)
  | refund (id : Nat)
  | get (id : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson

structure ReservationView where
  id : Nat
  seats : Nat
  status : Status
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Response where
  | created (id : Nat)
  | ok
  | reservation (r : ReservationView)
  deriving DecidableEq, Repr, ToJson, FromJson

def Reservation.view (r : Reservation) : ReservationView := ⟨r.id, r.seats.val, r.status⟩

abbrev Step := State → Op → Except ApiError (State × Response)

/-- Errors leave the state unchanged, as an API that rejects a request would. -/
def runStep (step : Step) (s : State) (op : Op) : State × Except ApiError Response :=
  match step s op with
  | .ok (s', r) => (s', .ok r)
  | .error e => (s, .error e)

def run (step : Step) (s : State) (ops : List Op) : State :=
  ops.foldl (fun s op => (runStep step s op).1) s

/-- Each prefix's state; the hole hunt checks the invariant after every operation. -/
def trace (step : Step) (s : State) : List Op → List State
  | [] => [s]
  | op :: ops => s :: trace step (runStep step s op).1 ops

/-! ## Invariants -/

def seatContrib (r : Reservation) : Nat :=
  if r.status = .confirmed then r.seats.val else 0

def confirmedSeats (rs : List Reservation) : Nat :=
  (rs.map seatContrib).sum

/-- I1: confirmed seats never exceed capacity (no overbooking). -/
def seatsWithinCapacity (s : State) : Prop :=
  confirmedSeats s.reservations ≤ s.capacity.val

/-- I2: a reservation is refunded only up to what was paid for it. -/
def refundOnlyPaid (s : State) : Prop :=
  ∀ r ∈ s.reservations, r.refunds ≤ r.payments

/-- I3: a reservation is refunded at most once. -/
def refundAtMostOnce (s : State) : Prop :=
  ∀ r ∈ s.reservations, r.refunds ≤ 1

/-- I4: a cancelled reservation was never paid (cancel is only for unpaid holds). -/
def cancelledNeverPaid (s : State) : Prop :=
  ∀ r ∈ s.reservations, r.status = .cancelled → r.payments = 0

def Inv (s : State) : Prop :=
  seatsWithinCapacity s ∧ refundOnlyPaid s ∧ refundAtMostOnce s ∧ cancelledNeverPaid s

instance (s : State) : Decidable (seatsWithinCapacity s) := by
  unfold seatsWithinCapacity; infer_instance
instance (s : State) : Decidable (refundOnlyPaid s) := by
  unfold refundOnlyPaid; infer_instance
instance (s : State) : Decidable (refundAtMostOnce s) := by
  unfold refundAtMostOnce; infer_instance
instance (s : State) : Decidable (cancelledNeverPaid s) := by
  unfold cancelledNeverPaid; infer_instance
instance (s : State) : Decidable (Inv s) := by
  unfold Inv; infer_instance

/-- Which invariants fail, for readable `#eval` output. -/
def violations (s : State) : List String :=
  (if seatsWithinCapacity s then [] else ["I1 seatsWithinCapacity"]) ++
  (if refundOnlyPaid s then [] else ["I2 refundOnlyPaid"]) ++
  (if refundAtMostOnce s then [] else ["I3 refundAtMostOnce"]) ++
  (if cancelledNeverPaid s then [] else ["I4 cancelledNeverPaid"])

/-! ## Helpers used by both specs -/

def findRes (s : State) (id : Nat) : Except ApiError Reservation :=
  match s.reservations[id]? with
  | some r => .ok r
  | none => .error .notFound

def setRes (s : State) (r : Reservation) : State :=
  { s with reservations := s.reservations.set r.id r }

def doCreate (s : State) (n : Nat) : Except ApiError (State × Response) :=
  match Seats.mk? n with
  | none => .error .invalidInput
  | some seats =>
    let id := s.reservations.length
    .ok ({ s with reservations := s.reservations ++ [⟨id, seats, .pending, 0, 0⟩] }, .created id)

def doGet (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  return (s, .reservation r.view)

end Reservation
