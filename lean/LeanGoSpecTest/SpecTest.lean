import LeanGoSpec
import LeanGoSpec.Gen.Test
import LeanGoSpec.Gen.SystemTest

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

-- A bound inside the small range needs no edge draw; one past it does.
#guard edgeBound `v #[{ field := `v, text := "", expr := .cmp "≤" (.var `v) (.nat 19) }] == none
#guard edgeBound `v #[{ field := `v, text := "", expr := .cmp "≤" (.var `v) (.nat 20) }] == some 20
#guard edgeBound `v #[{ field := `v, text := "", expr := .cmp "<" (.var `v) (.nat 1000) }] == some 999

def edgeEntity (bound : Nat) (ty : String) : GoDecl :=
  .entity `E "E" none #[{ lean := `x, go := "x", ty := .prim ty }]
    #[{ field := `x, text := "", expr := .cmp "≤" (.var `x) (.nat bound) }]

def renderEdge (bound : Nat) (ty : String) : String :=
  match renderDraw default (edgeEntity bound ty) with
  | .ok s => s
  | .error e => e

#guard contains (renderEdge 100 "uint32") "x := uint32(lgs.NearBound(t, label+\".x\", 20, 100))"
-- `bound + 1` would wrap to 0 in uint32, so the edge draw is left out.
#guard contains (renderEdge (2 ^ 32 - 1) "uint32") "rapid.Uint32Range(0, 20)"

structure Tagged where
  rows : List (Ref Row)
  pick : Option (Ref Row)
  deriving Api

inductive NestedOp | put (rows : List Holder) (t : Tagged) (o : Option Small)
  deriving Api

@[api_service] def nested : Service where
  name := "nested"
  Config := List Small
  State := Unit
  init _ := ()
  Op := NestedOp
  Resp := fun _ => Holder
  Error := Err
  step s _ := .ok (s, ⟨⟨0⟩⟩)

#guard_msgs (drop info) in
run_meta do
  let info ← collectService ``shadow
  let .ok out := renderSpecTest info `SpecTestTest "p" { exe := "x", env := "X" } "h"
    | throwError "shadow: render failed"
  for s in ["m_, m_Raw, m_OK := drawSmall(t, refs, \"m\")", "op_, op_Raw, op_OK := drawSmall(t, refs, \"op\")",
            "got_, got_Raw, _ := lgs.Value(rapid.Bool()", "h.Put(ctx, m_, op_, got_)",
            "v_ := rapid.Uint32Range(0, 4)"] do
    unless contains out s do throwError "shadow: no `{s}` in\n{out}"
  -- A Ref inside a structure, a list or an option is drawn from the ids seen.
  let info ← collectService ``refField
  let .ok out := renderSpecTest info `SpecTestTest "p" { exe := "x", env := "X" } "h"
    | throwError "refField: render failed"
  for s in ["lgs.DrawRef[RowID](t, refs, \"SpecTestTest.Row\", label+\".row\")",
            "reflect.TypeFor[RowID](): \"SpecTestTest.Row\""] do
    unless contains out s do throwError "refField: no `{s}` in\n{out}"
  let info ← collectService ``nested
  let .ok out := renderSpecTest info `SpecTestTest "p" { exe := "x", env := "X" } "h"
    | throwError "nested: render failed"
  for s in ["config, configRaw, ok := lgs.DrawList(t, \"config\"",
            "rows, rowsRaw, rowsOK := lgs.DrawList(t, \"rows\", func(t *rapid.T, label string) (Holder, any, bool) {",
            "lgs.DrawOption(t, label+\".pick\", func(t *rapid.T, label string) (RowID, any, bool) {",
            "o, oRaw, oOK := lgs.DrawOption(t, \"o\"",
            "refs.SeenCounts(m.Reset(t, configRaw))", "refs.SeenIn(got)",
            "func drawTagged(t *rapid.T, refs *lgs.Refs, label string) (Tagged, any, bool)"] do
    unless contains out s do throwError "nested: no `{s}` in\n{out}"

end SpecTestTest

namespace SpecTestTest
#guard usesPkg "x := payment.Amount" "payment"
#guard !usesPkg "x := payment.Amount" "ment"
#guard usesPkg "[]inventory.Line" "inventory"
end SpecTestTest
