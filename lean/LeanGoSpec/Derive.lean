import Lean
import LeanGoSpec.Json
import LeanGoSpec.Prop

/-!
`deriving Api` for the types of a spec.

Only non-parametric, non-recursive types: API messages are trees of records.
For an entity (a structure with `Prop` fields) it also defines
`T.validate : <data fields> → Except String T`, which checks the `Prop` fields
in order and names the first one that fails. Decoding an entity goes through it.
-/

namespace LeanGoSpec.Derive

open Lean Elab Command Term Meta

/-- The constructor's fields, with whether each one is a proof. -/
def ctorFields (ctor : Name) : MetaM (Array (Name × Bool)) := do
  let info ← getConstInfoCtor ctor
  forallTelescopeReducing info.type fun xs _ => do
    xs[info.numParams:].toArray.mapM fun x => do
      let d ← x.fvarId!.getDecl
      return (d.userName, ← isProp d.type)

def isEntity (structName : Name) : MetaM Bool := do
  let ctor := getStructureCtor (← getEnv) structName
  return (← ctorFields ctor.name).any (·.2)

/-- The rule text of a `Prop` field, as shown in errors on both sides. -/
def ruleText (field : Name) (prop : Expr) : MetaM String := do
  match ← PExpr.parse prop with
  | .ok p => return s!"{field}: {p.text}"
  | .error _ => return s!"{field}: {← ppExpr prop}"

/-- Define `T.validate`. Built as an `Expr` because the field types are only
known as `Expr`s, and round-tripping them through syntax is fragile. -/
def mkValidate (structName : Name) : MetaM Unit := do
  let ctor := getStructureCtor (← getEnv) structName
  let structTy := Lean.mkConst structName
  let resTy := mkApp2 (Lean.mkConst ``Except [0, 0]) (Lean.mkConst ``String) structTy
  forallTelescopeReducing ctor.type fun xs _ => do
    let mut data := #[]
    let mut props := #[]
    for x in xs do
      if ← isProp (← inferType x) then props := props.push x else data := data.push x
    -- go i: check props[i:], with props[:i] already bound as proofs.
    let rec go (i : Nat) : MetaM Expr := do
      if h : i < props.size then
        let p := props[i]
        let pTy ← inferType p
        let name := (← p.fvarId!.getDecl).userName
        let inst ← synthInstance (mkApp (Lean.mkConst ``Decidable) pTy)
        let thenFn ← mkLambdaFVars #[p] (← go (i + 1))
        let msg := mkStrLit (← ruleText name pTy)
        let err := mkApp3 (Lean.mkConst ``Except.error [0, 0]) (Lean.mkConst ``String) structTy msg
        let elseFn := Lean.mkLambda `h .default (mkNot pTy) err
        return mkApp5 (Lean.mkConst ``dite [1]) resTy pTy inst thenFn elseFn
      else
        let v := mkAppN (Lean.mkConst ctor.name) xs
        return mkApp3 (Lean.mkConst ``Except.ok [0, 0]) (Lean.mkConst ``String) structTy v
    let body ← go 0
    let value ← mkLambdaFVars data body
    let type ← mkForallFVars data resTy
    addAndCompile <| .defnDecl {
      name := structName ++ `validate
      levelParams := []
      type, value
      hints := .abbrev
      safety := .safe }

def mkStructInstance (structName : Name) : TermElabM Command := do
  let ctor := getStructureCtor (← getEnv) structName
  let fields ← ctorFields ctor.name
  let data := fields.filter (!·.2) |>.map (·.1)
  let tyId := mkIdent structName
  let x := mkIdent `x
  let j := mkIdent `j
  let keys := data.map fun f => Syntax.mkStrLit f.toString
  let vars := data.map fun f => mkIdent (Name.mkSimple s!"f_{f}")
  let projs := data.map fun f => mkIdent (`x ++ f)
  let getters ← keys.mapM fun k => `(LeanGoSpec.field $j $k)
  if fields.any (·.2) then
    mkValidate structName
    let validate := mkIdent (structName ++ `validate)
    if data.size = 1 then
      `(instance : LeanGoSpec.Api $tyId where
          enc := fun $x => LeanGoSpec.Api.enc $(projs[0]!)
          dec := fun $j => do
            let v ← LeanGoSpec.Api.dec $j
            ($validate v).mapError LeanGoSpec.DecodeError.invalid)
    else
      `(instance : LeanGoSpec.Api $tyId where
          enc := fun $x => Lean.Json.mkObj [$[($keys, LeanGoSpec.Api.enc $projs)],*]
          dec := fun $j => do
            LeanGoSpec.onlyKeys $j [$keys,*]
            $[let $vars:ident ← $getters:term]*
            ($validate $vars*).mapError LeanGoSpec.DecodeError.invalid)
  else
    `(instance : LeanGoSpec.Api $tyId where
        enc := fun $x => Lean.Json.mkObj [$[($keys, LeanGoSpec.Api.enc $projs)],*]
        dec := fun $j => do
          LeanGoSpec.onlyKeys $j [$keys,*]
          $[let $vars:ident ← $getters:term]*
          return { $[$(data.map mkIdent):ident := $vars],* })

def mkInductInstance (indName : Name) : TermElabM Command := do
  let ind ← getConstInfoInduct indName
  let tyId := mkIdent indName
  let ctors ← ind.ctors.toArray.mapM fun c => do
    let fields ← ctorFields c
    for (f, _) in fields do
      if f.hasMacroScopes then
        throwError "deriving Api: every argument of {c} needs a name, as it is the JSON key"
    return (c, fields.map (·.1))
  let x := mkIdent `x
  let j := mkIdent `j
  let tags := ctors.map fun (c, _) => Syntax.mkStrLit c.eraseMacroScopes.getString!
  if ctors.all (·.2.isEmpty) then
    let ctorIds := ctors.map fun (c, _) => mkIdent c
    `(instance : LeanGoSpec.Api $tyId where
        enc := fun $x => match $x:ident with
          $[| $ctorIds:ident => Lean.Json.str $tags]*
        dec := fun $j => do
          let s ← LeanGoSpec.liftShape ($j).getStr?
          match s with
          $[| $tags => return $ctorIds]*
          | other => throw (LeanGoSpec.DecodeError.shape s!"unknown constructor {other}"))
  else
    let encAlts ← ctors.mapIdxM fun i (c, fs) => do
      let vars := fs.map fun f => mkIdent (Name.mkSimple s!"f_{f}")
      let keys := fs.map fun f => Syntax.mkStrLit f.toString
      `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c):ident $vars:ident* =>
          Lean.Json.mkObj ((LeanGoSpec.tagKey, Lean.Json.str $(tags[i]!)) ::
            [$[($keys, LeanGoSpec.Api.enc $vars)],*]))
    let decRhs ← ctors.mapM fun (c, fs) => do
      let vars := fs.map fun f => mkIdent (Name.mkSimple s!"f_{f}")
      let getters ← fs.mapM fun f => `(LeanGoSpec.field $j $(Syntax.mkStrLit f.toString))
      let keys := fs.map fun f => Syntax.mkStrLit f.toString
      `(do
          LeanGoSpec.onlyKeys $j (LeanGoSpec.tagKey :: [$keys,*])
          $[let $vars:ident ← $getters:term]*
          return $(mkIdent c):ident $vars*)
    `(instance : LeanGoSpec.Api $tyId where
        enc := fun $x => match $x:ident with $encAlts:matchAlt*
        dec := fun $j => LeanGoSpec.getTag $j >>= fun tag =>
          match tag with
          $[| $tags => $decRhs]*
          | other => throw (LeanGoSpec.DecodeError.shape s!"unknown constructor {other}"))

def mkApiInstanceHandler (declNames : Array Name) : CommandElabM Bool := do
  for n in declNames do
    let ind ← getConstInfoInduct n
    if ind.numParams != 0 || ind.numIndices != 0 || ind.isRec then
      throwError "deriving Api: {n} must have no parameters and not be recursive"
    let cmd ← liftTermElabM do
      if isStructure (← getEnv) n then mkStructInstance n else mkInductInstance n
    elabCommand cmd
  return true

initialize
  registerDerivingHandler ``LeanGoSpec.Api mkApiInstanceHandler

end LeanGoSpec.Derive
