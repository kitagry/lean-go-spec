import LeanGoSpec
import LeanGoSpec.Hunt

/-! Strings in the hunt: spaces and commas are drawn, so a rule that forgets
them is a hole the hunt finds. -/

namespace StringsTest

open LeanGoSpec LeanGoSpec.Hunt

structure State where
  texts : List String

inductive Err where
  | invalidInput
  deriving Api

/-- Not blank, by length only: a text of spaces gets through. -/
structure Loose where
  val : String
  min : 1 ≤ val.length
  deriving Api

/-- Not blank once trimmed. -/
structure Strict where
  val : String
  notBlank : 1 ≤ (Str.trim val).length
  deriving Api

inductive LooseOp where
  | add (text : Loose)
  deriving Api

inductive StrictOp where
  | add (text : Strict)
  deriving Api

/-- No stored text is blank (texts are stored trimmed). -/
def noBlank (s : State) : Bool := s.texts.all (· ≠ "")

def loose : Service where
  name := "loose"
  Config := Unit
  State := State
  init _ := ⟨[]⟩
  Op := LooseOp
  Resp := fun _ => Unit
  Error := Err
  step s | .add t => .ok (⟨Str.trim t.val :: s.texts⟩, ())
  invariants := [inv "noBlank" noBlank]

def strict : Service where
  name := "strict"
  Config := Unit
  State := State
  init _ := ⟨[]⟩
  Op := StrictOp
  Resp := fun _ => Unit
  Error := Err
  step s | .add t => .ok (⟨Str.trim t.val :: s.texts⟩, ())
  invariants := [inv "noBlank" noBlank]

derive_hunt_gens StringsTest.loose
derive_hunt_gens StringsTest.strict

#guard (huntSeed loose (hunt_gens% StringsTest.loose) loose.invariants 1000 1).isSome
#guard (huntSeed strict (hunt_gens% StringsTest.strict) strict.invariants 1000 1).isNone

-- Str.trim drops Unicode's spaces, as Go's strings.TrimSpace does.
#guard Str.trim " \t　a b　\n" == "a b"
#guard Str.trim "　" == ""

end StringsTest
