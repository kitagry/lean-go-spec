import LeanGoSpec.Gen.Model
import LeanGoSpec.System

/-!
Rendering `system_gen_test.go` for the caller of a `System` (parts j, k, m):
the caller's Handler talks to the callee's reference model through the fault
layer (assume: the callee behaves as its spec), and after every operation the
test collects `Obs` from what it can observe and asks the system's model which
invariants break (guarantee). Comparing with the composed model (l on the Go
side) is left for later; compose found the four bugs without it.
-/

namespace LeanGoSpec.Gen

open Lean Meta

/-- One field of `Obs` and how the test collects it (`System.Source`). -/
structure ObsSource where
  field : String
  /-- `caller`, `callerEach` or `callee`. -/
  kind : String
  op : String
  /-- The argument of `callerEach`, the callee's name for `callee`. -/
  arg : String := ""

partial def readList (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => return x :: (← readList xs)
  | (``List.nil, _) => return []
  | _ => throwError "lean-go-spec: not a list literal: {e}"

def readSources (e : Expr) : MetaM (List ObsSource) := do
  (← readList e).mapM fun p => do
    let p ← whnfD p
    let (``Prod.mk, #[_, _, f, src]) := p.getAppFnArgs | throwError "lean-go-spec: not a pair: {p}"
    let src ← whnfD src
    let field ← stringLit f
    match src.getAppFnArgs with
    | (``Source.caller, #[op]) => return { field, kind := "caller", op := ← stringLit op }
    | (``Source.callerEach, #[op, arg]) =>
      return { field, kind := "callerEach", op := ← stringLit op, arg := ← stringLit arg }
    | (``Source.callee, #[c, op]) =>
      return { field, kind := "callee", op := ← stringLit op, arg := ← stringLit c }
    | _ => throwError "lean-go-spec: not a Source: {src}"

/-- The services of a `Callees` list, in order. -/
partial def readCallees (e : Expr) : MetaM (List Expr) := do
  let e ← whnfD e
  match e.getAppFnArgs with
  | (``Callees.cons, #[s, _, rest]) => return s :: (← readCallees rest)
  | (``Callees.nil, _) => return []
  | _ => throwError "lean-go-spec: not a list of callees: {e}"

structure SystemInfo where
  name : String
  sources : List ObsSource

def collectSystem (sys : Name) : MetaM SystemInfo := do
  let field (f : Name) := whnfD (mkApp (Lean.mkConst f) (Lean.mkConst sys))
  return ⟨← stringLit (← field ``LeanGoSpec.System.name), ← readSources (← field ``LeanGoSpec.System.sources)⟩

/-- A callee of the system: its Go package and what was collected from it. -/
structure CalleeGen where
  pkg : CalleePkg
  info : ServiceInfo
  /-- Its config type as the caller's test sees it (`[]inventory.Stock`). -/
  config : Option GoTy := none
  deriving Inhabited

/-- The Go local of a callee's reference model in the test. -/
def modelLocal (c : CalleeGen) : String := c.pkg.pkg ++ "Model"

/-- Whether `src` refers to the package `pkg` (`pkg.` not inside a longer name:
`payment.` does not use a package `ment`). -/
def usesPkg (src pkg : String) : Bool :=
  let parts := src.splitOn s!"{pkg}."
  (parts.dropLast.any fun before =>
    match before.toList.getLast? with
    | some c => !(c.isAlphanum || c == '_')
    | none => true)

def renderSystemTest (info : ServiceInfo) (sys : SystemInfo) (src : Name) (pkg : String)
    (callees : List CalleeGen) (model : ModelExe) (hash : String) : Except String String := do
  let mut out := ""
  let some obsTy := info.extras[0]? | throw "no Obs type"
  let .named obsName := obsTy | throw "Obs is not a structure"
  let some (.struct _ _ _ obsFields) := findDecl info obsName | throw "Obs is not a structure"
  -- Only the caller's own ids: a callee's rows are learned from its model (the
  -- reset counts). An answer of the caller may echo a callee id that does not
  -- exist (an order's line naming a missing item), which would count a row too many.
  let refTables := renderRefTables info
  let hasIds := !refTables.isEmpty
  let configArg := if info.config.isSome then "config, " else ""
  let clientParams := ", ".intercalate (callees.map fun c => s!"{c.pkg.pkg} {c.pkg.client}")
  let names := " and ".intercalate (callees.map (·.pkg.pkg))
  let (models, them) := if callees.length == 1 then ("model", "it") else ("models", "them")
  out := out ++ s!"// TestSystem runs the Handler against the {names} reference {models}, with a\n" ++
    s!"// fault on every call to {them}, and checks the invariants of {sys.name} on what it\n" ++
    "// observes after every operation. The package must define, in a\n" ++
    s!"// non-generated _test.go file:\n//\n//\tfunc newTestHandler({configArg}{clientParams}) Handler\n\n"
  out := out ++ s!"const systemSpecHash = {goString hash}\n\n"
  out := out ++ "func TestSystem(t *testing.T) {\n"
  for c in callees do
    out := out ++ s!"\t{modelLocal c} := {c.pkg.pkg}test.Start(t)\n"
  out := out ++
    s!"\tsys := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.bin}, {goString model.exe}), systemSpecHash)\n" ++
    "\tctx := t.Context()\n\trapid.Check(t, func(t *rapid.T) {\n"
  out := out ++ (if hasIds then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
  -- The callees' configs first: the rows they create can be referred to by the
  -- caller's operations (an order's lines name the stock's items).
  for c in callees do
    match c.config with
    | some ty =>
      let v := s!"{c.pkg.pkg}Config"
      out := out ++ s!"\t\t{v}, _, ok := {← drawExpr info ty (goString v)}\n" ++
        "\t\tif !ok {\n\t\t\tt.Skip(\"a config breaks its rules\")\n\t\t}\n" ++
        s!"\t\tif counts, err := {modelLocal c}.Reset({v}); err != nil \{\n\t\t\tt.Fatal(err)\n" ++
        "\t\t} else {\n\t\t\trefs.SeenCounts(counts)\n\t\t}\n"
    | none =>
      out := out ++ s!"\t\tif _, err := {modelLocal c}.Reset(); err != nil \{\n\t\t\tt.Fatal(err)\n\t\t}\n"
  out := out ++ "\t\tnet := lgs.NewNet(t)\n"
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, _, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n"
  | none => pure ()
  let faulty := ", ".intercalate (callees.map fun c => s!"{c.pkg.pkg}test.Faulty({modelLocal c}, net)")
  out := out ++ s!"\t\th := newTestHandler({configArg}{faulty})\n"
  -- check: collect Obs as the sources say, and ask the system's model.
  out := out ++ "\t\tcheck := func(t *rapid.T) {\n"
  let mut inits := #[]
  let mut fills := ""
  for s in sys.sources do
    let some f := obsFields.find? (·.lean.toString == s.field)
      | throw s!"Obs has no field {s.field}"
    match s.kind with
    | "caller" =>
      let some op := info.ops.find? (·.ctor.getString! == s.op) | throw s!"no operation {s.op}"
      unless op.args.isEmpty do throw s!"the caller's {s.op} takes arguments"
      fills := fills ++ s!"\t\t\tif v, err := h.{op.name}(ctx); err != nil \{\n\t\t\t\tt.Fatalf(\"{op.name}: %v\", err)\n" ++
        s!"\t\t\t} else \{\n\t\t\t\tobs.{f.go} = v\n\t\t\t}\n"
    | "callerEach" =>
      let some op := info.ops.find? (·.ctor.getString! == s.op) | throw s!"no operation {s.op}"
      let some ref := op.args[0]? | throw s!"{s.op} takes no argument"
      unless op.args.size == 1 && ref.lean.toString == s.arg do
        throw s!"{s.op} must take exactly one argument, named {s.arg} as the source says"
      let some target := ref.ref | throw s!"{s.op} does not take a Ref"
      inits := inits.push s!"{f.go}: {f.ty.render}\{}"
      fills := fills ++ s!"\t\t\tfor id := range refs.Count({goString target.toString}) \{\n" ++
        s!"\t\t\t\tv, err := h.{op.name}(ctx, {ref.ty.render}(id))\n" ++
        s!"\t\t\t\tif err != nil \{\n\t\t\t\t\tt.Fatalf(\"{op.name}(%d): %v\", id, err)\n\t\t\t\t}\n" ++
        s!"\t\t\t\tobs.{f.go} = append(obs.{f.go}, v)\n\t\t\t}\n"
    | "callee" =>
      let some c := callees.find? (·.info.name == s.arg) | throw s!"no callee named {s.arg}"
      let some op := c.info.ops.find? (·.ctor.getString! == s.op) | throw s!"no operation {s.op} in {s.arg}"
      unless op.args.isEmpty do throw s!"{s.arg}'s {s.op} takes arguments"
      fills := fills ++ s!"\t\t\tif v, err := {modelLocal c}.{op.name}(ctx); err != nil \{\n\t\t\t\tt.Fatal(err)\n" ++
        s!"\t\t\t} else \{\n\t\t\t\tobs.{f.go} = v\n\t\t\t}\n"
    | k => throw s!"unknown source {k}"
  -- A field no source fills would reach the invariants as its zero value.
  for f in obsFields do
    unless sys.sources.any (·.field == f.lean.toString) do
      throw s!"no source for the field {f.lean} of Obs: add it to the system's `sources`"
  out := out ++ s!"\t\t\tobs := {obsName}\{{", ".intercalate inits.toList}}\n" ++ fills ++
    "\t\t\tlgs.CheckInvariants(t, sys, obs)\n\t\t}\n"
  out := out ++ "\t\tt.Repeat(map[string]func(*rapid.T){\n"
  for op in info.ops do
    out := out ++ s!"\t\t\t{goString op.ctor.getString!}: func(t *rapid.T) \{\n"
    let (code, oks, _) ← renderArgs info op (withRaw := false)
    out := out ++ code
    unless oks.isEmpty do
      -- An argument its type cannot hold never reaches the Handler.
      out := out ++ s!"\t\t\t\tif !({" && ".intercalate oks.toList}) \{\n\t\t\t\t\treturn\n\t\t\t\t}\n"
    let call := s!"h.{op.name}({", ".intercalate ("ctx" :: (op.args.map (testLocal ·.lean)).toList)})"
    match op.resp with
    | none => out := out ++ s!"\t\t\t\tlgs.SpecErr[{info.error}](t, {call})\n"
    | some _ =>
      if hasIds then
        out := out ++ s!"\t\t\t\tgot, err := {call}\n\t\t\t\tlgs.SpecErr[{info.error}](t, err)\n" ++
          "\t\t\t\tif err == nil {\n\t\t\t\t\trefs.SeenIn(got)\n\t\t\t\t}\n"
      else
        out := out ++ s!"\t\t\t\t_, err := {call}\n\t\t\t\tlgs.SpecErr[{info.error}](t, err)\n"
    out := out ++ "\t\t\t\tcheck(t)\n\t\t\t},\n"
  out := out ++ "\t\t\t\"deliverHeld\": func(t *rapid.T) {\n\t\t\t\tnet.DeliverHeld(t)\n\t\t\t\tcheck(t)\n\t\t\t},\n"
  out := out ++ "\t\t})\n\t})\n}\n\n"
  let argTys := info.ops.foldl (init := info.config.toArray ++ (callees.filterMap (·.config)).toArray)
    fun acc op => acc ++ op.args.map (·.ty)
  for n in drawersFor info argTys #[] do
    if let some d := findDecl info n then out := out ++ (← renderDraw info d)
  out := out ++ refTables
  -- A callee's package when the drawers call its constructors or refTables names its ids.
  let calleeImports := callees.filterMap fun c =>
    if usesPkg out c.pkg.pkg then some c.pkg.path else none
  let imports := ["testing"] ++ (if hasIds then ["reflect"] else []) ++
    callees.map (fun c => s!"{c.pkg.path}/{c.pkg.pkg}test") ++
    ["github.com/kitagry/lean-go-spec/go/lgs", "pgregory.net/rapid"] ++ calleeImports
  return header src pkg imports ++ out

end LeanGoSpec.Gen
