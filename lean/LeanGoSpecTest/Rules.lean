import LeanGoSpecTest.Booking
import LeanGoSpec
import LeanGoSpec.Gen.Collect

/-! The codegen enforces the DSL rules of docs/reference.md. -/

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

/-- Two operations whose names are the same Go method. -/
inductive ClashOp | getId | getID
  deriving Api

@[api_service] def clashOps : Service where
  name := "clashOps"
  Config := Unit
  State := Unit
  init _ := ()
  Op := ClashOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- Two fields whose names are the same Go field. -/
structure ClashFields where
  userId : String
  userID : String
  deriving Api

inductive ClashFieldOp | put (c : ClashFields)
  deriving Api

@[api_service] def clashFields : Service where
  name := "clashFields"
  Config := Unit
  State := Unit
  init _ := ()
  Op := ClashFieldOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- Names Go does not allow: a prime, a question mark and a subscript. -/
structure Primed where
  ok? : Bool
  x₁ : String
  deriving Api

inductive PrimedOp | put' (p' : Primed)
  deriving Api

/-- A field with a prime: its JSON key cannot be a Go struct tag. -/
structure TagPrime where
  x' : String
  deriving Api

inductive TagPrimeOp | put (t : TagPrime)
  deriving Api

@[api_service] def tagPrime : Service where
  name := "tagPrime"
  Config := Unit
  State := Unit
  init _ := ()
  Op := TagPrimeOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- Two arguments that are both `op_` in the generated test. -/
inductive LocalOp | put (op : Bool) (op? : Bool)
  deriving Api

@[api_service] def clashLocals : Service where
  name := "clashLocals"
  Config := Unit
  State := Unit
  init _ := ()
  Op := LocalOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- An operation that is the model adapter's `Reset`. -/
inductive ResetOp | reset
  deriving Api

@[api_service] def clashReset : Service where
  name := "clashReset"
  Config := Unit
  State := Unit
  init _ := ()
  Op := ResetOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

@[api_service] def primed : Service where
  name := "primed"
  Config := Unit
  State := Unit
  init _ := ()
  Op := PrimedOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- A constant of an enum that is the name of a type. -/
inductive Kind | a
  deriving Api
structure KindA where
  s : String
  deriving Api
inductive KindOp | put (k : Kind) (x : KindA)
  deriving Api

@[api_service] def clashGlobal : Service where
  name := "clashGlobal"
  Config := Unit
  State := Unit
  init _ := ()
  Op := KindOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- Rule 3 covers an `Optional` raw `Nat` too. -/
inductive RawOptionalOp | put (n : Optional Nat)
  deriving Api

@[api_service] def rawOptionalArg : Service where
  name := "rawOptionalArg"
  Config := Unit
  State := Unit
  init _ := ()
  Op := RawOptionalOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

/-- An `Optional` with no key to leave out: a list's element, an answer. -/
inductive OptionalListOp | put (xs : List (Optional String))
  deriving Api

@[api_service] def optionalInList : Service where
  name := "optionalInList"
  Config := Unit
  State := Unit
  init _ := ()
  Op := OptionalListOp
  Resp := fun _ => Unit
  Error := Err
  step s _ := .ok (s, ())

inductive OptionalRespOp | get
  deriving Api

@[api_service] def optionalResp : Service where
  name := "optionalResp"
  Config := Unit
  State := Unit
  init _ := ()
  Op := OptionalRespOp
  Resp := fun _ => Optional String
  Error := Err
  step s _ := .ok (s, ⟨none⟩)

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
  let e ← genError ``rawOptionalArg
  unless (e.splitOn "raw Nat").length > 1 do throwError "rawOptionalArg: {e}"
  let e ← genError ``optionalInList
  unless (e.splitOn "List's element").length > 1 do throwError "optionalInList: {e}"
  let e ← genError ``optionalResp
  unless (e.splitOn "answer").length > 1 do throwError "optionalResp: {e}"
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
  let info ← collectService ``Booking.service
  unless info.warnings.isEmpty do throwError "reservation: {info.warnings}"
  -- Names that are the same in Go are an error, not a Go compile error later.
  let e ← genError ``clashOps
  unless (e.splitOn "GetID").length > 1 do throwError "clashOps: {e}"
  let e ← genError ``clashFields
  unless (e.splitOn "UserID").length > 1 do throwError "clashFields: {e}"
  let e ← genError ``clashGlobal
  unless (e.splitOn "KindA").length > 1 do throwError "clashGlobal: {e}"
  -- A prime or a question mark becomes a Go identifier.
  let info ← collectService ``primed
  let ops := info.ops.map (·.name)
  unless ops == #["PutPrime"] do throwError "primed ops: {ops}"
  let args := info.ops.flatMap (·.args.map (·.go))
  unless args == #["pPrime"] do throwError "primed args: {args}"
  let fields := info.collected.decls.flatMap fun
    | .struct _ _ _ fs => fs.map (·.go)
    | _ => #[]
  unless fields == #["Ok_", "X1"] do throwError "primed fields: {fields}"
  let e ← genError ``tagPrime
  unless (e.splitOn "struct tag").length > 1 do throwError "tagPrime: {e}"
  let e ← genError ``clashLocals
  unless (e.splitOn "op_").length > 1 do throwError "clashLocals: {e}"
  let e ← genError ``clashReset
  unless (e.splitOn "Reset").length > 1 do throwError "clashReset: {e}"

-- Parameters spell initialisms as Go does, the first word kept lower.
#guard goParam `cardId == "cardID"
#guard goParam `id == "id"
#guard goParam `apiUrl == "apiURL"
#guard goParam `type == "type_"

end RulesTest
