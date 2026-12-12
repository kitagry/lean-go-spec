import Reservation.Types

/-!
The fixed spec. The state machine is

  pending --confirm--> confirmed --refund--> refunded
     |
     +----cancel-----> cancelled

`refunded` and `cancelled` are terminal.
-/

namespace Reservation.Spec

def confirm (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .pending =>
    if confirmedSeats s.reservations + r.seats.val ≤ s.capacity.val then
      return (setRes s { r with status := .confirmed, payments := r.payments + 1 }, .ok)
    else throw .soldOut
  | _ => throw .invalidTransition

def cancel (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .pending => return (setRes s { r with status := .cancelled }, .ok)
  | _ => throw .invalidTransition

def refund (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .confirmed => return (setRes s { r with status := .refunded, refunds := r.refunds + 1 }, .ok)
  | _ => throw .invalidTransition

def step : Step
  | s, .create n => doCreate s n
  | s, .confirm id => confirm s id
  | s, .cancel id => cancel s id
  | s, .refund id => refund s id
  | s, .get id => doGet s id

end Reservation.Spec
