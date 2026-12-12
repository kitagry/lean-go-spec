import Examples.Shop
import LeanGoSpec.HuntSystem

open LeanGoSpec LeanGoSpec.Hunt Examples

namespace HuntSystemTest

derive_hunt_gens Examples.Shop.Reservation.service
derive_hunt_gens Examples.Payment.service

def gens (h : Shop.Holes) : (Shop.system h).toService.Gens :=
  systemGens (Shop.system h) (hunt_gens% Examples.Shop.Reservation.service)
    (hunt_gens% Examples.Payment.service)

def found (h : Shop.Holes) (inv : String) (seed : Nat) : Bool :=
  let svc := (Shop.system h).toService
  (huntSeed svc (gens h) (svc.invariants.filter (·.name == inv)) 1000 seed).isSome

-- compose's three holes, each found by the derived generators.
#guard found { a := true } "J1 atMostOneCharge" 1
#guard found { b := true } "J2 chargedOnlyIfPaid" 1
#guard found { c := true } "J2 chargedOnlyIfPaid" 1
-- The fixed system keeps every invariant.
#guard (huntSeed (Shop.system {}).toService (gens {}) (Shop.system {}).toService.invariants 1000 1).isNone

end HuntSystemTest
