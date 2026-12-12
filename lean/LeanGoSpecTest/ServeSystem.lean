import Examples.Shop
import LeanGoSpec.ServeSystem

open LeanGoSpec

namespace ServeSystemTest

def reply (line : String) : String := (handleSystemLine Examples.Shop.shop "h" line).compress

#guard reply "{\"$hello\":{}}" == "{\"ok\":{\"specHash\":\"h\"}}"
-- A confirmed reservation with its charge: every invariant holds.
#guard reply ("{\"$check\":{\"reservations\":[{\"id\":0,\"amount\":3,\"status\":\"confirmed\"}]," ++
  "\"ledger\":[{\"key\":{\"res\":0,\"attempt\":0},\"amount\":3,\"status\":\"charged\"}]}}") ==
  "{\"ok\":[]}"
-- Two active charges for one reservation, and the reservation refunded: J1 and J2.
#guard reply ("{\"$check\":{\"reservations\":[{\"id\":0,\"amount\":3,\"status\":\"refunded\"}]," ++
  "\"ledger\":[{\"key\":{\"res\":0,\"attempt\":0},\"amount\":3,\"status\":\"charged\"}," ++
  "{\"key\":{\"res\":0,\"attempt\":1},\"amount\":3,\"status\":\"charged\"}]}}") ==
  "{\"ok\":[\"J1 atMostOneCharge\",\"J2 chargedOnlyIfPaid\"]}"
#guard (reply "{\"$check\":{}}").startsWith "{\"protocolError\""

end ServeSystemTest
