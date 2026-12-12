import Examples.Reservation
open Lean LeanGoSpec Examples.Reservation

namespace ReservationTest

def one : Seats := ⟨1, by decide, by decide⟩

/-- Run ops, answering each with its encoded result or error. -/
def answers (c : Capacity) (ops : List Op) : List String :=
  let go := fun (s, out) (op : Op) =>
    match step s op with
    | .ok (s', r) =>
      (s', out ++ [(@Api.enc _ (service.respApi op) r).compress])
    | .error e => (s, out ++ [(Api.enc e).compress])
  (ops.foldl go ((⟨c, .empty⟩ : State), [])).2

#guard answers ⟨1, by decide⟩ [.create one, .confirm ⟨0⟩, .create one, .confirm ⟨1⟩, .get ⟨0⟩] ==
  ["0", "null", "1", "\"soldOut\"", "{\"id\":0,\"seats\":1,\"status\":\"confirmed\"}"]
#guard answers ⟨1, by decide⟩ [.cancel ⟨0⟩] == ["\"notFound\""]

end ReservationTest
