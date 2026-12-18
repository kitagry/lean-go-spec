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

/-- A Lean name part as a Go identifier: a prime (`x'`) is spelled `Prime`, and
any other ASCII character Go does not allow (`?`, `!`) becomes `_`. Subscript
digits (`x₁`) are not Unicode digits, so Go rejects them: they become `x1`. Other
non-ASCII characters Lean allows in a name are letters, which Go allows too. -/
def goIdent (s : String) : String :=
  String.join <| s.toList.map fun c =>
    if c == '\'' then "Prime"
    else if 0x2080 ≤ c.toNat && c.toNat ≤ 0x2089 then (Char.ofNat (c.toNat - 0x2080 + '0'.toNat)).toString
    else if c.isAlphanum || c == '_' || c.toNat ≥ 128 then c.toString
    else "_"

def goName (s : String) : String :=
  String.join <| (camelWords (goIdent s)).map fun w =>
    if initialisms.contains w.toLower then w.toUpper else w.capitalize

def goKeywords : List String :=
  ["break", "case", "chan", "const", "continue", "default", "defer", "else", "fallthrough",
   "for", "func", "go", "goto", "if", "import", "interface", "map", "package", "range",
   "return", "select", "struct", "switch", "type", "var"]

/-- A Lean field or argument name as a Go identifier (`type` → `type_`). -/
def goParam (n : Name) : String :=
  -- Initialisms as in Go's names (`cardId` → `cardID`), the first word kept lower.
  let s := match camelWords (goIdent n.toString) with
    | [] => ""
    | w :: ws => w ++ String.join (ws.map fun w => if initialisms.contains w.toLower then w.toUpper else w)
  if goKeywords.contains s then s ++ "_" else s

/-- `goParam n`, with `_` added when the generated code around it already uses
that name (`taken`), so the argument does not shadow it. -/
def escapeLocal (taken : List String) (n : Name) : String :=
  let s := goParam n
  if taken.contains s then s ++ "_" else s

/-- Names the generated test declares itself. An argument or entity field with
one of these names would shadow it (or redeclare it) and the test would not compile. -/
def testNames : List String :=
  ["t", "m", "h", "ctx", "refs", "op", "got", "err", "v", "label", "lgs", "rapid", "reflect",
   "refTables",
   -- The system test's (`renderSystemTest`).
   "check", "net", "callee", "sys", "obs"]

/-- A Go local for an argument or entity field in the generated test. -/
def testLocal (n : Name) : String := escapeLocal testNames n

/-- Locals and packages of the generated model and fault adapters, besides the
service's own package, that an argument must not shadow. -/
def adapterNames : List String := ["m", "f", "ctx", "out", "err", "lgs", "isSpecErr"]

inductive GoTy where
  | prim (name : String)
  | named (name : String)
  | slice (t : GoTy)
  | ptr (t : GoTy)
  /-- `LeanGoSpec.Optional`: the generated `Optional[T]`, of the package `pkg`
  ("" for the service's own). -/
  | optional (pkg : String) (t : GoTy)
  deriving Inhabited, BEq, Repr

partial def GoTy.render : GoTy → String
  | .prim n | .named n => n
  | .slice t => s!"[]{t.render}"
  | .ptr t => s!"*{t.render}"
  | .optional pkg t => s!"{if pkg.isEmpty then "" else pkg ++ "."}Optional[{t.render}]"

structure GoField where
  lean : Name
  go : String
  ty : GoTy
  /-- For a `Ref α` argument, `α`: the generators pick it from existing rows. -/
  ref : Option Name := none
  deriving Inhabited, Repr

/-- The struct tag of a field: an absent `Optional` leaves its key out. -/
def GoField.jsonTag (f : GoField) : String :=
  match f.ty with
  | .optional .. => s!"\"{f.lean},omitzero\""
  | _ => s!"\"{f.lean}\""

/-- Whether `ty` is or holds a `LeanGoSpec.Optional` of this package. -/
partial def GoTy.usesOptional : GoTy → Bool
  | .optional p _ => p.isEmpty
  | .ptr t | .slice t => t.usesOptional
  | _ => false

/-- Whether `ty` is or holds a `LeanGoSpec.Time` (`time.Time`). -/
partial def GoTy.usesTime : GoTy → Bool
  | .named "time.Time" => true
  | .ptr t | .slice t | .optional _ t => t.usesTime
  | _ => false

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
  /-- `LeanGoSpec.Echo`, declared once in the package that uses it. -/
  | echo (name : String)
  deriving Inhabited, Repr

def GoDecl.goName : GoDecl → String
  | .entity _ n .. | .enum _ n .. | .struct _ n .. | .id _ n | .echo n => n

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
  /-- The types each callee's package declares (its `seen`) and that package:
  they are referred to (`payment.Amount`) rather than declared again. -/
  external : List (NameSet × String) := []
  deriving Inhabited

abbrev GenM := StateT Collected MetaM

def docOf (n : Name) : MetaM (Option String) := do
  return (← findDocString? (← getEnv) n).map String.trimAscii |>.map (·.toString)

/-- `base`, the Go name of `n` (a type, or `Ref ++ target` for an id), qualified
when the callee's package declares it. -/
def qualifyExternal (n : Name) (base : String) : GenM String := do
  match (← get).external.find? (·.1.contains n) with
  | some (_, pkg) => return s!"{pkg}.{base}"
  | none => return base

def goNameOf (n : Name) : GenM String := qualifyExternal n (goName n.getString!)

def addConsts : PExpr → GenM Unit
  | .const c v => do
    let n := goName c.getString!
    -- Go names drop the namespace, so `A.max` and `B.max` would share one const.
    match (← get).consts.find? (·.1 == n) with
    | some (_, v') =>
      if v' != v then throwError "{c} and another constant are both {n} in Go"
    | none => modify fun s => { s with consts := s.consts.push (n, v) }
  | .strLen e | .listLen e | .not e | .trim e | .noneOf e _ => addConsts e
  | .cmp _ a b | .and a b | .or a b => do addConsts a; addConsts b
  | .var _ | .nat _ => pure ()

/-- The rules on a string's or a list's length (`val.length ≤ n`) as rules on
the field itself, for the bounds below: a field is a number, a string or a
list, so the two never mix. -/
def byLength (rules : Array GoRule) : Array GoRule :=
  rules.map fun r => match r.expr with
    | .cmp op (.strLen (.var v)) b | .cmp op (.listLen (.var v)) b
    | .cmp op (.strLen (.trim (.var v))) b => { r with expr := .cmp op (.var v) b }
    | _ => r

/-- Whether a rule bounds field `f`'s length once trimmed (`(Str.trim f).length ≤ n`):
then a string drawn at the bound must not end in spaces. -/
def trimBound (f : Name) (rules : Array GoRule) : Bool :=
  let upper (trimmed : Bool) := rules.any fun r => match r.expr with
    | .cmp "≤" (.strLen (.trim (.var v))) _ | .cmp "<" (.strLen (.trim (.var v))) _ => trimmed && v == f
    | .cmp "≤" (.strLen (.var v)) _ | .cmp "<" (.strLen (.var v)) _ => !trimmed && v == f
    | _ => false
  -- Only when the upper bound is on the trimmed length: a bound on the length
  -- as it is must be drawn with spaces at the ends too.
  upper true && !upper false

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
  match upperBound f (byLength rules) with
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
  | (``PUnit, #[]) | (``Unit, #[]) => throwError "Unit reaches Go only as a Resp or the Config"
  | (``List, #[a]) => return .slice (← goValueType a "a List's element")
  | (``Option, #[a]) => return .ptr (← goValueType a "an Option's value")
  | (``LeanGoSpec.Optional, #[a]) => return .optional "" (← goValueType a "an Optional's value")
  | (``LeanGoSpec.Time, #[]) => return .named "time.Time"
  | (``LeanGoSpec.Echo, #[]) =>
    let name ← qualifyExternal ``LeanGoSpec.Echo "Echo"
    unless (← get).seen.contains ``LeanGoSpec.Echo do
      modify fun s => { s with seen := s.seen.insert ``LeanGoSpec.Echo, decls := s.decls.push (.echo name) }
    return .named name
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
  | _ => throwError "no Go type for {e}"

/-- `goType` of a value that is no object's key: an `Optional` there would have
no key to leave out, and both sides would read its JSON `null` as malformed. -/
partial def goValueType (e : Expr) (what : String) : GenM GoTy := do
  let t ← goType e
  if t matches .optional .. then
    throwError "{what} is {e}: an Optional can only be a structure's field or an operation's argument"
  return t

partial def collectNamed (n : Name) : GenM Unit := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? n
    | throwError "{n} is not a structure or inductive"
  let doc ← docOf n
  let name ← goNameOf n
  let isExternal := name.contains '.'
  -- Go names drop the namespace, so `A.Status` and `B.Status` would clash.
  if (← get).decls.any (·.goName == name) then
    throwError "{n} and another type are both {name} in Go"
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
          | .error m => throwError "{n}.{d.userName} does not translate to Go: {m}"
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
    -- An entity with one data field is that field's value in JSON, not an object.
    if !rules.isEmpty && fields.size == 1 && (fields[0]!.ty matches .optional ..) then
      throwError "{n}.{fields[0]!.lean} is an Optional, but {n} is its only field's value in JSON: there is no key to leave out"
    if rules.isEmpty then
      modify fun s => { s with decls := s.decls.push (.struct n name doc fields) }
    else
      modify fun s => { s with decls := s.decls.push (.entity n name doc fields rules) }
  else
    let mut ctors := #[]
    for c in ind.ctors do
      let info ← getConstInfoCtor c
      if info.numFields != 0 then
        throwError "{c} has arguments; data-carrying inductives do not reach Go yet"
      let s := c.getString!
      ctors := ctors.push (s, s, ← docOf c)
    let pre := if n == (← get).errorType then "Err" else name
    modify fun s => { s with decls := s.decls.push (.enum n name doc pre ctors) }

end

/-- Fails when two Lean names (`lean`) are the same Go name (`go`) in one scope. -/
def checkUnique (what : String) (names : Array (String × String)) : MetaM Unit := do
  for i in [0:names.size] do
    for j in [i+1:names.size] do
      if names[i]!.2 == names[j]!.2 then
        throwError "{names[i]!.1} and {names[j]!.1} are both {names[j]!.2} in Go ({what}); \
          rename one"

/-- Fails when a field name of `lean` cannot be its JSON key in a Go struct tag:
encoding/json/v2 reserves `,`, `\` and quotes there, and Go 1.27 does not
accept a quoted name either, so `json:"x'"` fails on every (un)marshal. -/
def checkTagNames (lean : Name) (fields : Array GoField) : MetaM Unit := do
  for f in fields do
    if f.lean.toString.toList.any (",\\'\"`".toList.contains ·) then
      throwError "field {f.lean} of {lean} cannot be a JSON key in a Go struct \
        tag (encoding/json/v2 reserves `,`, `\\` and quotes there); rename it"

/-- The names Go code generated from `c` declares, scope by scope: the package's
top-level names, each type's fields and parameters. -/
def checkNames (c : Collected) : MetaM Unit := do
  let decls := c.decls.filter (!·.goName.contains '.')
  let mut top : Array (String × String) := c.consts.map fun (n, _) => (s!"constant {n}", n)
  -- Declared next to the types (`renderAPI`, `renderTypes`, `renderHTTP`).
  top := top.push ("the Handler interface", "Handler")
  -- Every package has it: the decoding helpers report numbers Go cannot hold with it.
  top := top.push ("the entities' error", "ValidationError")
  top := top.push ("the HTTP handler", "NewHTTPHandler")
  for d in decls do
    match d with
    | .entity lean name _ fields _ =>
      top := top ++ #[(toString lean, name), (s!"New of {lean}", s!"New{name}"),
        (s!"wire form of {lean}", s!"{name}Wire")]
      checkUnique s!"fields of {lean}" (fields.map fun f => (toString f.lean, f.go))
      checkUnique s!"parameters of New{name}" (fields.map fun f => (toString f.lean, goParam f.lean))
      checkUnique s!"locals of draw{name} in the test" (fields.map fun f => (toString f.lean, testLocal f.lean))
      -- One field is its own JSON form; more go through `{name}Wire`, a tagged struct.
      if fields.size > 1 then checkTagNames lean fields
    | .struct lean name _ fields =>
      top := top.push (toString lean, name)
      checkUnique s!"fields of {lean}" (fields.map fun f => (toString f.lean, f.go))
      checkTagNames lean fields
    | .enum lean name _ pre ctors =>
      top := top.push (toString lean, name)
      top := top ++ ctors.map fun (ctor, _, _) => (s!"{lean}.{ctor}", s!"{pre}{goName ctor}")
    | .id target name => top := top.push (s!"Ref {target}", name)
    | .echo name => top := top.push ("LeanGoSpec.Echo", name)
  -- Generated beside the types when the spec uses it (`optionalType`).
  top := top.push ("LeanGoSpec.Optional", "Optional")
  checkUnique "the package" top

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
  /-- The spec allows more than one answer (choices, or a check by hand): the
  tests check the Handler's answers instead of comparing them. -/
  checked : Bool := false
  /-- The steps (seconds) the clock moves by, for a spec with a clock. -/
  clockSteps : Option (List Nat) := none
  deriving Inhabited

partial def readList (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => return x :: (← readList xs)
  | (``List.nil, _) => return []
  | _ => throwError "not a list literal: {e}"

def stringLit (e : Expr) : MetaM String := do
  match ← whnfD e with
  | .lit (.strVal s) => return s
  | e => throwError "expected a string literal, got {e}"

/-- `Nat` / `Int`, alone or under `List` / `Option`: rule 3 rejects these as arguments. -/
partial def rawNum (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``Int ||
    match ty.getAppFnArgs with
    | (``List, #[a]) | (``Option, #[a]) | (``LeanGoSpec.Optional, #[a]) => rawNum a
    | _ => false

/-- Collects the service `svc` (an expression of type `Service`, named `decl`
in messages). `external` makes the callees' types references to their packages;
`extra` are more types to declare (a system's `Obs`). -/
def collectServiceExpr (svc : Expr) (decl : Name) (external : List (NameSet × String) := [])
    (extra : Array Expr := #[]) : MetaM ServiceInfo := do
  let field (f : Name) := whnfD (mkApp (Lean.mkConst f) svc)
  let name ← stringLit (← field ``Service.name)
  let configTy ← field ``Service.Config
  let opTy ← field ``Service.Op
  let errTy ← field ``Service.Error
  let .const opName _ := opTy | throwError "Op of {decl} is not a constant"
  let .const errName _ := errTy | throwError "Error of {decl} is not a constant"
  let respFn := mkApp (Lean.mkConst ``Service.Resp) svc
  let go : GenM (Option GoTy × Array GoOp × String × Array GoTy) := do
    modify fun s => { s with errorType := errName }
    let config ← if configTy.isConstOf ``PUnit then pure none else some <$> goValueType configTy "the Config"
    let some (.inductInfo ind) := (← getEnv).find? opName | throwError "{opName} is not an inductive"
    let mut ops := #[]
    for c in ind.ctors do
      let info ← getConstInfoCtor c
      let op ← forallTelescopeReducing info.type fun xs _ => do
        let args ← xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          if rawNum d.type then
            throwError "{c} takes a raw Nat/Int `{d.userName}`; take an entity \
              (a structure with the rules of the value) or a `Ref` instead"
          let ref := match d.type.getAppFnArgs with
            | (``LeanGoSpec.Ref, #[a]) => a.getAppFn.constName?
            | _ => none
          -- Every Handler method takes `ctx context.Context` first.
          let go := escapeLocal ["ctx"] d.userName
          return { lean := d.userName, go, ty := ← goType d.type, ref : GoField }
        let r ← whnfD (mkApp respFn (mkAppN (Lean.mkConst c) xs))
        let resp ← if r.isConstOf ``PUnit then pure none else some <$> goValueType r s!"{c}'s answer"
        return { ctor := c, name := goName c.getString!, doc := ← docOf c, args, resp : GoOp }
      ops := ops.push op
    let some (.inductInfo errInd) := (← getEnv).find? errName
      | throwError "{errName} is not an inductive"
    unless errInd.ctors.any (·.getString! == "invalidInput") do
      throwError "{errName} needs an `invalidInput` constructor: the reference \
        model answers with it when an argument breaks an entity's rules"
    let errGo ← goType errTy
    let extras ← extra.mapM goType
    -- The model adapter (`renderModel`) has a `Reset` method next to the Handler's.
    checkUnique "Handler methods" (ops.map (fun o => (toString o.ctor, o.name)) |>.push ("the model's Reset", "Reset"))
    for o in ops do
      checkUnique s!"parameters of {o.ctor}" (o.args.map fun a => (toString a.lean, a.go))
      -- The HTTP layer's request struct (`renderHTTP`) exports them, so `x` and `X` clash there.
      checkUnique s!"fields of the HTTP request of {o.ctor}" (o.args.map fun a => (toString a.lean, a.go.capitalize))
      -- The adapters and the test add `_` to their own names, so `op` and `op?`
      -- are both `op_` there even though they differ in the Handler.
      checkUnique s!"parameters of {o.ctor} in the model adapter"
        (o.args.map fun a => (toString a.lean, escapeLocal adapterNames a.lean))
      checkUnique s!"locals of {o.ctor} in the test" <| o.args.flatMap fun a =>
        let v := testLocal a.lean
        #[(toString a.lean, v), (s!"{a.lean} (raw)", v ++ "Raw"), (s!"{a.lean} (ok)", v ++ "OK")]
    checkNames (← get)
    return (config, ops, errGo.render, extras)
  let ((config, ops, error, extras), collected) ← go.run { external }
  let isSome (f : Name) := return (← field f).isAppOf ``Option.some
  let checked := (← isSome ``Service.stepWith) || (← isSome ``Service.checkWith)
  let clockSteps ← match (← field ``Service.clock).getAppFnArgs with
    | (``Option.some, #[_, c]) =>
      let steps ← whnfD (mkApp2 (Lean.mkConst ``Clock.steps) (← field ``Service.State) c)
      let xs ← readList steps
      -- No steps: a minute, as the hunt takes it.
      let steps ← xs.mapM fun x => do
        match ← evalNat (← whnfD x) with
        | some n => pure n
        | none => throwError "Clock.steps: not a number: {x}"
      pure (some (if steps.isEmpty then [60] else steps))
    | _ => pure none
  return { decl, name, config, ops, error, collected, extras, warnings := readWarnings ops, checked,
           clockSteps }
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
