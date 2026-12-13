import Shop
import LeanGoSpec.HuntSystem

/-!
The hole hunt on the shop system, for the README's quickstart: once with hole
(a) open (a timed-out charge is resent with a fresh idempotency key) and once
on the fixed spec. Run it with `lake env lean shop/Shop/Demo.lean`.
-/

open LeanGoSpec LeanGoSpec.Hunt Examples

derive_hunt_gens Examples.Shop.Reservation.service
derive_hunt_gens Examples.Payment.service

#hunt (Shop.system { a := true }).toService with (system_gens% (Shop.system { a := true }))

#hunt Shop.shop.toService with (system_gens% Shop.shop)
