import Examples.Reservation
import LeanGoSpec
import LeanGoSpec.Gen.Collect

/-! The codegen enforces the DSL rules of docs/dsl.md. -/

open LeanGoSpec LeanGoSpec.Gen

namespace RulesTest

inductive Err | invalidInput | other
  deriving Api
inductive NoInvalid | other
  deriving Api
structure Row where
  n : Nat

/-- Rule 3: an operation takes entities or references, not a raw `Nat`. -/
inductive RawOp | put (n : Nat)
  deriving Api

@[api_service] def rawArg : Service where
  name := "raw"
  Config := Unit
  State := Unit
  init _ := ()
  Op := RawOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- Rule 3 also covers `List` / `Option` of a raw `Nat`. -/
inductive RawListOp | put (ns : List Nat)
  deriving Api

@[api_service] def rawListArg : Service where
  name := "rawList"
  Config := Unit
  State := Unit
  init _ := ()
  Op := RawListOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- An argument named `ctx` would clash with the Handler's `ctx context.Context`. -/
inductive CtxOp | put (ctx : String)
  deriving Api

@[api_service] def ctxArg : Service where
  name := "ctxArg"
  Config := Unit
  State := Unit
  init _ := ()
  Op := CtxOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- The error type has no `invalidInput`. -/
inductive OkOp | ping
  deriving Api

@[api_service] def noInvalid : Service where
  name := "noInvalid"
  Config := Unit
  State := Unit
  init _ := ()
  Op := OkOp
  Resp := fun _ => Unit
  Error := NoInvalid
  step s _ := .ok (s, ())

/-- Rule 4: `Ref Row` appears but no operation reads a row. -/
inductive RefOp | touch (id : Ref Row)
  deriving Api

@[api_service] def noRead : Service where
  name := "noRead"
  Config := Unit
  State := Unit
  init _ := ()
  Op := RefOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- A rule outside the forms that translate to Go. -/
structure Even where
  val : Nat
  even : val % 2 = 0
  deriving Api

inductive EvenOp | put (n : Even)
  deriving Api

@[api_service] def oddRule : Service where
  name := "oddRule"
  Config := Unit
  State := Unit
  init _ := ()
  Op := EvenOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- The error text of the codegen, or "" when it succeeds. -/
def genError (svc : Lean.Name) : Lean.MetaM String := do
  try discard <| collectService svc; return ""
  catch e => e.toMessageData.toString

#guard_msgs (drop info) in
run_meta do
  let e ← genError ``rawArg
  unless (e.splitOn "raw Nat").length > 1 do throwError "rawArg: {e}"
  let e ← genError ``rawListArg
  unless (e.splitOn "raw Nat").length > 1 do throwError "rawListArg: {e}"
  let info ← collectService ``ctxArg
  let names := info.ops.flatMap (·.args.map (·.go))
  unless names == #["ctx_"] do throwError "ctxArg: {names}"
  let e ← genError ``noInvalid
  unless (e.splitOn "invalidInput").length > 1 do throwError "noInvalid: {e}"
  let e ← genError ``oddRule
  unless (e.splitOn "Even.even does not translate").length > 1 do throwError "oddRule: {e}"
  let info ← collectService ``noRead
  unless info.warnings.any (fun w => (w.splitOn "reads").length > 1) do
    throwError "noRead: {info.warnings}"
  let info ← collectService ``Examples.Reservation.service
  unless info.warnings.isEmpty do throwError "reservation: {info.warnings}"

end RulesTest
