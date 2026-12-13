import Reservation
import Payment
import Inventory
import LeanGoSpec.Gen.Collect

/-! The examples follow the DSL rules: the codegen collects them without warnings. -/

open LeanGoSpec LeanGoSpec.Gen

#guard_msgs (drop info) in
run_meta do
  for svc in [``Examples.Reservation.service, ``Examples.Payment.service, ``Examples.Inventory.service] do
    let info ← collectService svc
    unless info.warnings.isEmpty do throwError "{svc}: {info.warnings}"
