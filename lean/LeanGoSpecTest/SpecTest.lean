import LeanGoSpec
import LeanGoSpec.Gen.Test

/-! Rendering `spec_gen_test.go` for the shapes the examples do not reach. -/

open LeanGoSpec LeanGoSpec.Gen

namespace SpecTestTest

inductive Err | invalidInput
  deriving Api

/-- A field named like a local of the generated drawer. -/
structure Small where
  v : Nat
  small : v ≤ 3
  deriving Api

structure Row where
  n : Nat
  deriving Api

/-- Arguments named like the locals of the generated test body. -/
inductive ShadowOp | put (m : Small) (op : Small) (got : Bool)
  deriving Api

@[api_service] def shadow : Service where
  name := "shadow"
  Config := Unit
  State := Unit
  init _ := ()
  Op := ShadowOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

structure Holder where
  row : Ref Row
  deriving Api

inductive RefFieldOp | put (h : Holder)
  deriving Api

@[api_service] def refField : Service where
  name := "refField"
  Config := Unit
  State := Unit
  init _ := ()
  Op := RefFieldOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

#guard drawBound `s #[{ field := `s, text := "", expr := .cmp "≤" (.strLen (.var `s)) (.nat 5) }] == 6

#guard_msgs (drop info) in
run_meta do
  let info ← collectService ``shadow
  let .ok out := renderSpecTest info `SpecTestTest "p" { exe := "x", env := "X" } "h"
    | throwError "shadow: render failed"
  for s in ["m_, m_Raw, m_OK := drawSmall", "op_, op_Raw, op_OK := drawSmall",
            "got_ := rapid.Bool()", "h.Put(ctx, m_, op_, got_)", "v_ := rapid.Uint32Range(0, 4)"] do
    unless contains out s do throwError "shadow: no `{s}` in\n{out}"
  let info ← collectService ``refField
  match renderSpecTest info `SpecTestTest "p" { exe := "x", env := "X" } "h" with
  | .ok _ => throwError "refField: rendered a drawer that calls an undefined drawRowID"
  | .error e => unless contains e "Ref inside" do throwError "refField: {e}"

end SpecTestTest
