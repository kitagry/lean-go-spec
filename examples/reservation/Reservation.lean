import LeanGoSpec

/-!
The phase 0 reservation spec (`lean/Reservation/`) in the DSL.

  pending --confirm--> confirmed --refund--> refunded
     |
     +----cancel-----> cancelled
-/

namespace Examples.Reservation

open LeanGoSpec

def maxCapacity : Nat := 1000
def maxSeats : Nat := 10

/-- How many seats can be confirmed in total. -/
structure Capacity where
  val : Nat
  h : val ≤ maxCapacity
  deriving Api

/-- Seats of one reservation. -/
structure Seats where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxSeats
  deriving Api

inductive Status where
  | pending
  | confirmed
  | cancelled
  | refunded
  deriving Api, DecidableEq, Repr

/-- `payments` / `refunds` count money movements so that "refund at most once"
and "refund only what was paid" can be stated. They are ghost state: no
operation returns them, so they do not reach Go. -/
structure Reservation where
  seats : Seats
  status : Status
  payments : Nat
  refunds : Nat

structure State where
  capacity : Capacity
  reservations : Table Reservation

inductive ApiError where
  | invalidInput
  | notFound
  | soldOut
  | invalidTransition
  deriving Api, DecidableEq, Repr

structure ReservationView where
  id : Ref Reservation
  seats : Seats
  status : Status
  deriving Api

inductive Op where
  /-- Hold seats. Nothing is paid yet. -/
  | create (seats : Seats)
  /-- Pay for a pending reservation, if the seats still fit in the capacity. -/
  | confirm (id : Ref Reservation)
  /-- Release a pending (unpaid) reservation. -/
  | cancel (id : Ref Reservation)
  /-- Refund a confirmed reservation. Its seats are released. -/
  | refund (id : Ref Reservation)
  | get (id : Ref Reservation)
  deriving Api

abbrev Op.Resp : Op → Type
  | .create _ => Ref Reservation
  | .get _ => ReservationView
  | _ => Unit

def confirmedSeats (s : State) : Nat :=
  s.reservations.rows.foldl (fun n r => if r.status = .confirmed then n + r.seats.val else n) 0

def find (s : State) (id : Ref Reservation) : Except ApiError Reservation :=
  (s.reservations.find id).orThrow .notFound

def update (s : State) (id : Ref Reservation) (r : Reservation) : State :=
  { s with reservations := s.reservations.set id r }

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .create seats =>
    let (t, id) := s.reservations.insert ⟨seats, .pending, 0, 0⟩
    return ({ s with reservations := t }, id)
  | .confirm id => do
    let r ← find s id
    match r.status with
    | .pending =>
      if confirmedSeats s + r.seats.val ≤ s.capacity.val then
        return (update s id { r with status := .confirmed, payments := r.payments + 1 }, ())
      else throw .soldOut
    | _ => throw .invalidTransition
  | .cancel id => do
    let r ← find s id
    match r.status with
    | .pending => return (update s id { r with status := .cancelled }, ())
    | _ => throw .invalidTransition
  | .refund id => do
    let r ← find s id
    match r.status with
    | .confirmed => return (update s id { r with status := .refunded, refunds := r.refunds + 1 }, ())
    | _ => throw .invalidTransition
  | .get id => do
    let r ← find s id
    return (s, ⟨id, r.seats, r.status⟩)

/-! ## Invariants -/

def seatsWithinCapacity (s : State) : Bool := confirmedSeats s ≤ s.capacity.val
def refundOnlyPaid (s : State) : Bool := s.reservations.rows.all fun r => r.refunds ≤ r.payments
def refundAtMostOnce (s : State) : Bool := s.reservations.rows.all fun r => r.refunds ≤ 1
def cancelledNeverPaid (s : State) : Bool :=
  s.reservations.rows.all fun r => r.status = .cancelled → r.payments = 0

@[api_service]
def service : Service where
  name := "reservation"
  Config := Capacity
  State := State
  init c := ⟨c, .empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  invariants := [
    inv "I1 seatsWithinCapacity" seatsWithinCapacity,
    inv "I2 refundOnlyPaid" refundOnlyPaid,
    inv "I3 refundAtMostOnce" refundAtMostOnce,
    inv "I4 cancelledNeverPaid" cancelledNeverPaid ]

/-- The same API as a REST service with its own routes, ids counted from 1 and
the id named `reservation_id`: what an existing service might look like. The
generated tests drive such a server (`server.go`) through these routes. -/
@[api_routes]
def routes : Routes where
  service := service
  routes := [
    { op := "create", path := "/reservations", ok := 201 },
    { op := "confirm", path := "/reservations/{id}/confirm" },
    { op := "cancel", path := "/reservations/{id}/cancel" },
    { op := "refund", path := "/reservations/{id}/refund" },
    { op := "get", method := .get, path := "/reservations/{id}" } ]
  errors := [("invalidInput", 400), ("notFound", 404), ("soldOut", 409), ("invalidTransition", 422)]
  idBase := 1
  renames := [("id", "reservation_id")]
  lenient := true
  reset := some "/reset"
  alsoHandler := true                  -- TestSpec and TestHTTP too, on NewMemoryHandler

end Examples.Reservation
