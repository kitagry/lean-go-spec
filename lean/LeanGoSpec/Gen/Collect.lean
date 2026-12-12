import Lean
import LeanGoSpec.Core
import LeanGoSpec.Prop

/-!
Collecting what the Go code needs from a `@[api_service]` value.

Everything is reached from the service: the `Config`, the arguments of each
`Op` constructor, each `Resp op`, and the `Error` type. Types the API does not
mention (the state, ghost counters) are never visited, so they never reach Go.
-/

namespace LeanGoSpec.Gen

open Lean Meta

/-- Go names: `apiError` → `APIError`, `id` → `ID`. -/
def initialisms : List String := ["id", "api", "url", "http", "json", "uuid"]

def camelWords (s : String) : List String := Id.run do
  let mut words : Array String := #[]
  let mut cur := ""
  for c in s.toList do
    if c.isUpper && !cur.isEmpty then
      words := words.push cur
      cur := ""
    cur := cur.push c
  if !cur.isEmpty then words := words.push cur
  return words.toList

def goName (s : String) : String :=
  String.join <| (camelWords s).map fun w =>
    if initialisms.contains w.toLower then w.toUpper else w.capitalize

def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
   "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
   "return", "select", "struct", "switch", "type", "var"]

/-- A Lean field or argument name as a Go identifier (`type` → `type_`). -/
def goParam (n : Name) : String :=
  let s := n.toString
  if goKeywords.contains s then s ++ "_" else s

inductive GoTy where
  | prim (name : String)
  | named (name : String)
  | slice (t : GoTy)
  | ptr (t : GoTy)
  deriving Inhabited, BEq, Repr

partial def GoTy.render : GoTy → String
  | .prim n | .named n => n
  | .slice t => s!"[]{t.render}"
  | .ptr t => s!"*{t.render}"

structure GoField where
  lean : Name
  go : String
  ty : GoTy
  /-- For a `Ref α` argument, `α`: the generators pick it from existing rows. -/
  ref : Option Name := none
  deriving Inhabited, Repr

structure GoRule where
  field : Name
  /-- Same text as `T.validate`'s error on the Lean side. -/
  text : String
  expr : PExpr
  deriving Inhabited, Repr

inductive GoDecl where
  | entity (lean : Name) (name : String) (doc : Option String) (fields : Array GoField)
      (rules : Array GoRule)
  | enum (lean : Name) (name : String) (doc : Option String) (constPrefix : String)
      (ctors : Array (String × String × Option String))
  | struct (lean : Name) (name : String) (doc : Option String) (fields : Array GoField)
  | id (target : Name) (name : String)
  deriving Inhabited, Repr

def GoDecl.goName : GoDecl → String
  | .entity _ n .. | .enum _ n .. | .struct _ n .. | .id _ n => n

/-- One operation: a Handler method. `resp` is `none` for `Unit`. -/
structure GoOp where
  ctor : Name
  name : String
  doc : Option String
  args : Array GoField
  resp : Option GoTy
  deriving Inhabited, Repr

structure Collected where
  decls : Array GoDecl := #[]
  consts : Array (String × Nat) := #[]
  seen : NameSet := {}
  errorType : Name := .anonymous
  /-- The types the callee's package declares (its `seen`) and that package:
  they are referred to (`payment.Amount`) rather than declared again. -/
  external : Option (NameSet × String) := none
  deriving Inhabited

abbrev GenM := StateT Collected MetaM

def docOf (n : Name) : MetaM (Option String) := do
  return (← findDocString? (← getEnv) n).map String.trimAscii |>.map (·.toString)

/-- `base`, the Go name of `n` (a type, or `Ref ++ target` for an id), qualified
when the callee's package declares it. -/
def qualifyExternal (n : Name) (base : String) : GenM String := do
  match (← get).external with
  | some (names, pkg) => return if names.contains n then s!"{pkg}.{base}" else base
  | none => return base

def goNameOf (n : Name) : GenM String := qualifyExternal n (goName n.getString!)

def addConsts : PExpr → GenM Unit
  | .const c v => do
    let n := goName c.getString!
    -- Go names drop the namespace, so `A.max` and `B.max` would share one const.
    match (← get).consts.find? (·.1 == n) with
    | some (_, v') =>
      if v' != v then throwError "lean-go-spec: {c} and another constant are both {n} in Go"
    | none => modify fun s => { s with consts := s.consts.push (n, v) }
  | .strLen e | .listLen e | .not e => addConsts e
  | .cmp _ a b | .and a b | .or a b => do addConsts a; addConsts b
  | .var _ | .nat _ => pure ()

/-- An upper bound of field `f` that the rules state directly (`f ≤ n`, `f < n`). -/
def upperBound (f : Name) (rules : Array GoRule) : Option Nat :=
  rules.findSome? fun r =>
    match r.expr with
    | .cmp "≤" (.var v) (.nat n) | .cmp "≤" (.var v) (.const _ n) => if v == f then some n else none
    | .cmp "<" (.var v) (.nat n) | .cmp "<" (.var v) (.const _ n) => if v == f then some (n - 1) else none
    | _ => none

/-- How far to draw field `f`: one past the bound the rules put on its value or,
for a string, its length, so the invalid side is drawn too. -/
def drawBound (f : Name) (rules : Array GoRule) : Nat :=
  let byLen := rules.map fun r => match r.expr with
    | .cmp op (.strLen (.var v)) b => { r with expr := .cmp op (.var v) b }
    | _ => r
  match upperBound f byLen with
  | some b => min (b + 1) 20
  | none => 20

/-- A value bound past the small range a generator draws from (`drawBound`).
The generators also draw it, and one past it, now and then, so its rule is
tested too (`Amount ≤ 100` would never be otherwise). -/
def edgeBound (f : Name) (rules : Array GoRule) : Option Nat :=
  match upperBound f rules with
  | some b => if b + 1 > 20 then some b else none
  | none => none

def natTy (bound : Option Nat) : GoTy :=
  match bound with
  | some n => if n < 2 ^ 32 then .prim "uint32" else .prim "uint64"
  | none => .prim "uint64"

mutual

partial def goType (e : Expr) : GenM GoTy := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``Nat, #[]) => return natTy none
  | (``Int, #[]) => return .prim "int64"
  | (``String, #[]) => return .prim "string"
  | (``Bool, #[]) => return .prim "bool"
  | (``PUnit, #[]) | (``Unit, #[]) => throwError "lean-go-spec: Unit reaches Go only as a Resp or the Config"
  | (``List, #[a]) => return .slice (← goType a)
  | (``Option, #[a]) => return .ptr (← goType a)
  | (``LeanGoSpec.Ref, #[a]) =>
    let .const target _ := a.getAppFn | throwError "Ref of a type that is not a constant: {a}"
    let name ← qualifyExternal (`Ref ++ target) (goName target.getString! ++ "ID")
    unless (← get).seen.contains (`Ref ++ target) do
      modify fun s => { s with
        seen := s.seen.insert (`Ref ++ target), decls := s.decls.push (.id target name) }
    return .named name
  | (n, #[]) =>
    unless (← get).seen.contains n do
      modify fun s => { s with seen := s.seen.insert n }
      collectNamed n
    return .named (← goNameOf n)
  | _ => throwError "lean-go-spec: no Go type for {e}"

partial def collectNamed (n : Name) : GenM Unit := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? n
    | throwError "lean-go-spec: {n} is not a structure or inductive"
  let doc ← docOf n
  let name ← goNameOf n
  let isExternal := name.contains '.'
  -- Go names drop the namespace, so `A.Status` and `B.Status` would clash.
  if (← get).decls.any (·.goName == name) then
    throwError "lean-go-spec: {n} and another type are both {name} in Go"
  if isStructure env n then
    let ctor := getStructureCtor env n
    let (data, rules) ← forallTelescopeReducing ctor.type fun xs _ => do
      let mut data := #[]
      let mut rules := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then
          match ← PExpr.parse d.type with
          | .ok p => rules := rules.push { field := d.userName, text := s!"{d.userName}: {p.text}", expr := p }
          | .error m => throwError "lean-go-spec: {n}.{d.userName} does not translate to Go: {m}"
        else
          data := data.push (d.userName, d.type)
      return (data, rules)
    unless isExternal do
      for r in rules do addConsts r.expr
    -- Rules compare fields with each other (`lo ≤ hi`), so all `Nat` fields of
    -- an entity share the widest width any of them needs.
    let natWidths := data.filterMap fun (f, ty) =>
      if ty.isConstOf ``Nat then some (natTy (upperBound f rules)) else none
    let natGo := if natWidths.all (· == .prim "uint32") then .prim "uint32" else natTy none
    let fields ← data.mapM fun (f, ty) => do
      let goTy ← if ty.isConstOf ``Nat then pure natGo else goType ty
      return { lean := f, go := goName f.toString, ty := goTy : GoField }
    if rules.isEmpty then
      modify fun s => { s with decls := s.decls.push (.struct n name doc fields) }
    else
      modify fun s => { s with decls := s.decls.push (.entity n name doc fields rules) }
  else
    let mut ctors := #[]
    for c in ind.ctors do
      let info ← getConstInfoCtor c
      if info.numFields != 0 then
        throwError "lean-go-spec: {c} has arguments; data-carrying inductives do not reach Go yet"
      let s := c.getString!
      ctors := ctors.push (s, s, ← docOf c)
    let pre := if n == (← get).errorType then "Err" else name
    modify fun s => { s with decls := s.decls.push (.enum n name doc pre ctors) }

end

structure ServiceInfo where
  decl : Name
  name : String
  /-- `none` for `Unit`. -/
  config : Option GoTy
  ops : Array GoOp
  error : String
  collected : Collected
  /-- The Go types of `collectServiceExpr`'s `extra`. -/
  extras : Array GoTy := #[]
  warnings : Array String := #[]
  deriving Inhabited

def stringLit (e : Expr) : MetaM String := do
  match ← whnfD e with
  | .lit (.strVal s) => return s
  | e => throwError "lean-go-spec: expected a string literal, got {e}"

/-- `Nat` / `Int`, alone or under `List` / `Option`: rule 3 rejects these as arguments. -/
partial def rawNum (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``Int ||
    match ty.getAppFnArgs with
    | (``List, #[a]) | (``Option, #[a]) => rawNum a
    | _ => false

/-- Collects the service `svc` (an expression of type `Service`, named `decl`
in messages). `external` makes the callee's types references to its package;
`extra` are more types to declare (a system's `Obs`). -/
def collectServiceExpr (svc : Expr) (decl : Name) (external : Option (NameSet × String) := none)
    (extra : Array Expr := #[]) : MetaM ServiceInfo := do
  let field (f : Name) := whnfD (mkApp (Lean.mkConst f) svc)
  let name ← stringLit (← field ``Service.name)
  let configTy ← field ``Service.Config
  let opTy ← field ``Service.Op
  let errTy ← field ``Service.Error
  let .const opName _ := opTy | throwError "lean-go-spec: Op of {decl} is not a constant"
  let .const errName _ := errTy | throwError "lean-go-spec: Error of {decl} is not a constant"
  let respFn := mkApp (Lean.mkConst ``Service.Resp) svc
  let go : GenM (Option GoTy × Array GoOp × String × Array GoTy) := do
    modify fun s => { s with errorType := errName }
    let config ← if configTy.isConstOf ``PUnit then pure none else some <$> goType configTy
    let some (.inductInfo ind) := (← getEnv).find? opName | throwError "{opName} is not an inductive"
    let mut ops := #[]
    for c in ind.ctors do
      let info ← getConstInfoCtor c
      let op ← forallTelescopeReducing info.type fun xs _ => do
        let args ← xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          if rawNum d.type then
            throwError "lean-go-spec: {c} takes a raw Nat/Int `{d.userName}`; take an entity \
              (a structure with the rules of the value) or a `Ref` instead"
          let ref := match d.type.getAppFnArgs with
            | (``LeanGoSpec.Ref, #[a]) => a.getAppFn.constName?
            | _ => none
          -- Every Handler method takes `ctx context.Context` first.
          let go := if goParam d.userName == "ctx" then "ctx_" else goParam d.userName
          return { lean := d.userName, go, ty := ← goType d.type, ref : GoField }
        let r ← whnfD (mkApp respFn (mkAppN (Lean.mkConst c) xs))
        let resp ← if r.isConstOf ``PUnit then pure none else some <$> goType r
        return { ctor := c, name := goName c.getString!, doc := ← docOf c, args, resp : GoOp }
      ops := ops.push op
    let some (.inductInfo errInd) := (← getEnv).find? errName
      | throwError "lean-go-spec: {errName} is not an inductive"
    unless errInd.ctors.any (·.getString! == "invalidInput") do
      throwError "lean-go-spec: {errName} needs an `invalidInput` constructor: the reference \
        model answers with it when an argument breaks an entity's rules"
    let errGo ← goType errTy
    let extras ← extra.mapM goType
    return (config, ops, errGo.render, extras)
  let ((config, ops, error, extras), collected) ← go.run { external }
  return { decl, name, config, ops, error, collected, extras, warnings := readWarnings ops }
where
  /-- Rule 4: every referenced row type should have an operation that reads a row. -/
  readWarnings (ops : Array GoOp) : Array String := Id.run do
    let targets := ops.foldl (init := #[]) fun acc op =>
      op.args.foldl (init := acc) fun acc a =>
        match a.ref with
        | some t => if acc.contains t then acc else acc.push t
        | none => acc
    targets.filterMap fun t =>
      let reads := ops.any fun op =>
        op.args.any fun a => a.ref == some t && op.resp.any (· != a.ty)
      if reads then none
      else some s!"no operation reads a {t}: add one that takes `Ref {t}` and returns a view \
        (rule 4), or the tests cannot see what the other operations did to it"

def collectService (svc : Name) : MetaM ServiceInfo := collectServiceExpr (Lean.mkConst svc) svc

end LeanGoSpec.Gen
