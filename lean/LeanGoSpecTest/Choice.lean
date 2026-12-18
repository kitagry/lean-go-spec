import LeanGoSpecTest.Pick
import LeanGoSpec.Hunt

/-! Choices: the hunt tries the implementations' freedom, not one fixed answer. -/

open LeanGoSpec LeanGoSpec.Hunt

namespace ChoiceTest

derive_hunt_gens Pick.service

def gens : Pick.service.Gens := hunt_gens% Pick.service

def holey := Pick.withHoles { showHidden := true }

-- With its choices, the hunt finds the hole: some implementation may show the hidden item.
#guard (huntSeed holey.chooser (withChoices gens) holey.invariants 1000 1).isSome
#guard (huntSeed Pick.service.chooser (withChoices gens) Pick.service.invariants 1000 1).isNone
-- With the spec's one answer only (the first showable item), it never does.
def oneAnswer := { holey with stepWith := none }
#guard (huntSeed oneAnswer gens oneAnswer.invariants 1000 1).isNone

-- The counterexample shows the choice each operation made.
/--
info: P1 noHiddenShown breaks after 2 operation(s)
  config: null
  add hidden=true [choice null]
  next [choice 0]
-/
#guard_msgs in
#hunt holey with gens

end ChoiceTest

namespace ChoiceTest

/-- info: Pick.service: checked by the library (reveal, then the candidates); proved by [Pick.check_iff] -/
#guard_msgs in
#check_spec Pick.service

-- A hunt-only invariant is still hunted.
#guard (huntSeed holey.chooser (withChoices gens)
  [inv "P1 noHiddenShown" Pick.noHiddenShown (huntOnly := true)] 1000 1).isSome

end ChoiceTest
