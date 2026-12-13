import LeanGoSpecTest.Booking
import LeanGoSpecTest.Shelf
import LeanGoSpec.Hunt

/-! The hole hunt (`LeanGoSpec.Hunt`) on the library's fixtures. -/

open LeanGoSpec LeanGoSpec.Hunt

namespace HuntTest

derive_hunt_gens Booking.service
derive_hunt_gens Shelf.service

def booking : Booking.service.Gens := hunt_gens% Booking.service
def shelf : Shelf.service.Gens := hunt_gens% Shelf.service

def found (svc : Service) (g : svc.Gens) (inv : String) (seed : Nat) : Bool :=
  (huntSeed svc g (svc.invariants.filter (·.name == inv)) 1000 seed).isSome

-- A hole reached through `Ref`s to rows the operations create.
#guard found (Booking.withHoles { retake := true }) booking "B1 usedMatches" 1
#guard (huntSeed Booking.service booking Booking.service.invariants 1000 1).isNone
-- Shrinking renumbers the `Ref`s after a dropped `add`, so the counterexample
-- gets down to `add; take 0; take 0`.
#guard match huntSeed (Booking.withHoles { retake := true }) booking
    (Booking.service.invariants) 1000 1 with
  | some (sc, _) => sc.ops.length ≤ 3
  | none => false

-- A hole reached through `Ref`s to rows only the config makes: the generator
-- knows how many there are (`Rows`).
#guard found (Shelf.withHoles { overdraw := true }) shelf "S1 noOverdraw" 1
#guard (huntSeed Shelf.service shelf Shelf.service.invariants 1000 1).isNone

/-- A config no value satisfies: 0..20 never reaches 50. -/
structure Big where
  val : Nat
  h : 50 ≤ val
  deriving Api

inductive NoErr | invalidInput
  deriving Api

inductive NoOp | noop
  deriving Api

@[api_service] def unconfigurable : Service where
  name := "unconfigurable"
  Config := Big
  State := Unit
  init _ := ()
  Op := NoOp
  Resp := fun _ => Unit
  Error := NoErr
  step s _ := .ok (s, ())
  invariants := [inv "never" fun _ => false]

derive_hunt_gens HuntTest.unconfigurable

-- No scenario could be drawn, so "nothing broke" would be a lie: the count says so.
#guard (huntSeedN unconfigurable (hunt_gens% HuntTest.unconfigurable)
  unconfigurable.invariants 100 1).2 == 0
#guard (huntSeedN Booking.service booking Booking.service.invariants 100 1).2 == 100

-- `#hunt` itself elaborates and prints the result.
/-- info: no invariant broke in 1000 scenarios -/
#guard_msgs in
#hunt Booking.service

end HuntTest

namespace HuntTest

-- `cases` sets how many scenarios run (`#hunt` used to read it as an argument
-- of the service).
/-- info: no invariant broke in 10 scenarios -/
#guard_msgs in
#hunt Booking.service cases 10

end HuntTest
