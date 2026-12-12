import Examples.ReservationHoles
import Examples.Payment
import LeanGoSpec.Hunt

open LeanGoSpec LeanGoSpec.Hunt Examples.Reservation

namespace HuntTest

derive_hunt_gens Examples.Reservation.service

def gens : service.Gens := hunt_gens% Examples.Reservation.service

def found (svc : Service) (g : svc.Gens) (inv : String) (seed : Nat) : Bool :=
  (huntSeed svc g (svc.invariants.filter (·.name == inv)) 1000 seed).isSome

-- Every hole is found with the derived generators, as with phase 0's tuned one.
#guard found (Holes.service Holes.all) gens "I1 seatsWithinCapacity" 1
#guard found (Holes.service { h1 := true }) gens "I4 cancelledNeverPaid" 1
#guard found (Holes.service { h2 := true }) gens "I2 refundOnlyPaid" 1
#guard found (Holes.service { h3 := true }) gens "I3 refundAtMostOnce" 1
-- The fixed spec keeps them all.
#guard (huntSeed service gens service.invariants 1000 1).isNone

-- Shrinking renumbers references when it drops a create, so the
-- counterexample for H3 alone gets down to the five operations of phase 0.
#guard match huntSeed (Holes.service { h3 := true }) gens
    ((Holes.service {}).invariants.filter (·.name == "I3 refundAtMostOnce")) 1000 1 with
  | some (sc, _) => sc.ops.length ≤ 5
  | none => false

-- A plain structure argument (the payment key) gets a generator too, and the
-- payment spec keeps its ledger free of duplicate keys.
derive_hunt_gens Examples.Payment.service

#guard (huntSeed Examples.Payment.service (hunt_gens% Examples.Payment.service)
  Examples.Payment.service.invariants 1000 1).isNone

end HuntTest

namespace HuntTest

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
#guard (huntSeedN service gens service.invariants 100 1).2 == 100

end HuntTest
