import Examples.Reservation

/-!
Example 1 with phase 0's planted holes, for the hole hunt. Each rule looks
reasonable on its own; together they break the invariants.
* H1: a confirmed reservation may be cancelled, and cancelling a paid one refunds it.
* H2: a cancelled reservation may be refunded ("refund whatever was cancelled").
* H3: a refunded reservation may be confirmed again as a reinstatement, without
  paying again or checking capacity ("its seats were already held once").
-/

namespace Examples.Reservation.Holes

open LeanGoSpec Examples.Reservation

structure Holes where
  h1 : Bool := false
  h2 : Bool := false
  h3 : Bool := false

def all : Holes := ⟨true, true, true⟩

def step (hs : Holes) (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .confirm id => do
    let r ← find s id
    match r.status with
    | .refunded => if hs.h3 then return (update s id { r with status := .confirmed }, ())
                   else Reservation.step s (.confirm id)
    | _ => Reservation.step s (.confirm id)
  | .cancel id => do
    let r ← find s id
    match r.status with
    | .confirmed =>
      if hs.h1 then return (update s id { r with status := .cancelled, refunds := r.refunds + 1 }, ())
      else Reservation.step s (.cancel id)
    | _ => Reservation.step s (.cancel id)
  | .refund id => do
    let r ← find s id
    match r.status with
    | .cancelled =>
      if hs.h2 then return (update s id { r with status := .refunded, refunds := r.refunds + 1 }, ())
      else Reservation.step s (.refund id)
    | _ => Reservation.step s (.refund id)
  | op => Reservation.step s op

def service (hs : Holes) : Service := { Reservation.service with step := step hs }

end Examples.Reservation.Holes
