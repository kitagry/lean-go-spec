import Reservation.Types

/-!
The first draft of the spec, with holes planted on purpose. Each rule looks
reasonable on its own; together they break the invariants.

* H1: a confirmed reservation may be cancelled, and cancelling a paid one refunds it.
* H2: a cancelled reservation may be refunded ("refund whatever was cancelled").
* H3: a refunded reservation may be confirmed again as a reinstatement, without
  paying again or checking capacity ("its seats were already held once").
-/

namespace Reservation.Holey

/-- Which holes are open. Lets the hole hunt replay "find one, fix it, look again". -/
structure Holes where
  h1 : Bool := true
  h2 : Bool := true
  h3 : Bool := true

def confirm (hs : Holes) (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .pending =>
    if confirmedSeats s.reservations + r.seats.val ≤ s.capacity.val then
      return (setRes s { r with status := .confirmed, payments := r.payments + 1 }, .ok)
    else throw .soldOut
  -- H3
  | .refunded => if hs.h3 then return (setRes s { r with status := .confirmed }, .ok) else throw .invalidTransition
  | _ => throw .invalidTransition

def cancel (hs : Holes) (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .pending => return (setRes s { r with status := .cancelled }, .ok)
  -- H1
  | .confirmed =>
    if hs.h1 then return (setRes s { r with status := .cancelled, refunds := r.refunds + 1 }, .ok)
    else throw .invalidTransition
  | _ => throw .invalidTransition

def refund (hs : Holes) (s : State) (id : Nat) : Except ApiError (State × Response) := do
  let r ← findRes s id
  match r.status with
  | .confirmed => return (setRes s { r with status := .refunded, refunds := r.refunds + 1 }, .ok)
  -- H2
  | .cancelled =>
    if hs.h2 then return (setRes s { r with status := .refunded, refunds := r.refunds + 1 }, .ok)
    else throw .invalidTransition
  | _ => throw .invalidTransition

def stepWith (hs : Holes) : Step
  | s, .create n => doCreate s n
  | s, .confirm id => confirm hs s id
  | s, .cancel id => cancel hs s id
  | s, .refund id => refund hs s id
  | s, .get id => doGet s id

def step : Step := stepWith {}

end Reservation.Holey
