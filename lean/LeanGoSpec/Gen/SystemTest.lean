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
  kind : String
  op : String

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
    let (ctor, #[op]) := src.getAppFnArgs | throwError "lean-go-spec: not a Source: {src}"
    return ⟨← stringLit f, ctor.getString!, ← stringLit op⟩

structure SystemInfo where
  name : String
  sources : List ObsSource

def collectSystem (sys : Name) : MetaM SystemInfo := do
  let field (f : Name) := whnfD (mkApp (Lean.mkConst f) (Lean.mkConst sys))
  return ⟨← stringLit (← field ``LeanGoSpec.System.name), ← readSources (← field ``LeanGoSpec.System.sources)⟩

def renderSystemTest (info : ServiceInfo) (sys : SystemInfo) (src : Name) (pkg : String)
    (callee : CalleePkg) (calleeInfo : ServiceInfo) (model : ModelExe) (hash : String) :
    Except String String := do
  let calleeTest := s!"{callee.pkg}test"
  let mut out := ""
  let some obsTy := info.extras[0]? | throw "no Obs type"
  let .named obsName := obsTy | throw "Obs is not a structure"
  let some (.struct _ _ _ obsFields) := findDecl info obsName | throw "Obs is not a structure"
  let configArg := if info.config.isSome then "config, " else ""
  out := out ++ s!"// TestSystem runs the Handler against the {callee.pkg} reference model, with a fault\n" ++
    s!"// on every call to it, and checks the invariants of {sys.name} on what it\n" ++
    "// observes after every operation. The package must define, in a\n" ++
    s!"// non-generated _test.go file:\n//\n//\tfunc newTestHandler({configArg}{callee.pkg.decapitalize} {callee.client}) Handler\n\n"
  out := out ++ s!"const systemSpecHash = {goString hash}\n\n"
  out := out ++ "func TestSystem(t *testing.T) {\n" ++
    s!"\tcallee := {calleeTest}.Start(t)\n" ++
    s!"\tsys := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.exe}), systemSpecHash)\n" ++
    "\tctx := t.Context()\n\trapid.Check(t, func(t *rapid.T) {\n"
  if calleeInfo.config.isSome then throw s!"a callee with a config is not supported yet"
  out := out ++ "\t\tif err := callee.Reset(); err != nil {\n\t\t\tt.Fatal(err)\n\t\t}\n" ++
    "\t\tnet := lgs.NewNet(t)\n"
  match info.config with
  | some (.named n) =>
    out := out ++ s!"\t\tconfig, _, ok := {drawFn n}(t, \"config\")\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n"
  | some ty => throw s!"no generator for the config type {ty.render}"
  | none => pure ()
  out := out ++ s!"\t\th := newTestHandler({configArg}{calleeTest}.Faulty(callee, net))\n" ++
    "\t\tvar refs lgs.Refs\n"
  -- check: collect Obs as the sources say, and ask the system's model.
  out := out ++ "\t\tcheck := func(t *rapid.T) {\n"
  let mut inits := #[]
  let mut fills := ""
  for s in sys.sources do
    let some f := obsFields.find? (·.lean.toString == s.field)
      | throw s!"Obs has no field {s.field}"
    match s.kind with
    | "callerEach" =>
      let some op := info.ops.find? (·.ctor.getString! == s.op) | throw s!"no operation {s.op}"
      let some ref := op.args[0]? | throw s!"{s.op} takes no argument"
      let some target := ref.ref | throw s!"{s.op} does not take a Ref"
      inits := inits.push s!"{f.go}: {f.ty.render}\{}"
      fills := fills ++ s!"\t\t\tfor id := range refs.Count({goString target.toString}) \{\n" ++
        s!"\t\t\t\tv, err := h.{op.name}(ctx, {ref.ty.render}(id))\n" ++
        s!"\t\t\t\tif err != nil \{\n\t\t\t\t\tt.Fatalf(\"{op.name}(%d): %v\", id, err)\n\t\t\t\t}\n" ++
        s!"\t\t\t\tobs.{f.go} = append(obs.{f.go}, v)\n\t\t\t}\n"
    | "callee" =>
      let some op := calleeInfo.ops.find? (·.ctor.getString! == s.op) | throw s!"no callee operation {s.op}"
      unless op.args.isEmpty do throw s!"the callee's {s.op} takes arguments"
      fills := fills ++ s!"\t\t\tif v, err := callee.{op.name}(ctx); err != nil \{\n\t\t\t\tt.Fatal(err)\n" ++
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
    let (code, oks, _) ← renderArgs op (withRaw := false)
    out := out ++ code
    unless oks.isEmpty do
      -- An argument its type cannot hold never reaches the Handler.
      out := out ++ s!"\t\t\t\tif !({" && ".intercalate oks.toList}) \{\n\t\t\t\t\treturn\n\t\t\t\t}\n"
    let call := s!"h.{op.name}({", ".intercalate ("ctx" :: (op.args.map (testLocal ·.lean)).toList)})"
    let createsRef := match op.resp with
      | some (.named n) => match findDecl info n with
        | some (.id target _) => some target
        | _ => none
      | _ => none
    match op.resp, createsRef with
    | none, _ => out := out ++ s!"\t\t\t\tlgs.SpecErr[{info.error}](t, {call})\n"
    | some _, some target =>
      out := out ++ s!"\t\t\t\tgot, err := {call}\n\t\t\t\tlgs.SpecErr[{info.error}](t, err)\n" ++
        s!"\t\t\t\tif err == nil \{\n\t\t\t\t\trefs.Seen({goString target.toString}, uint32(got))\n\t\t\t\t}\n"
    | some _, none =>
      out := out ++ s!"\t\t\t\t_, err := {call}\n\t\t\t\tlgs.SpecErr[{info.error}](t, err)\n"
    out := out ++ "\t\t\t\tcheck(t)\n\t\t\t},\n"
  out := out ++ "\t\t\t\"deliverHeld\": func(t *rapid.T) {\n\t\t\t\tnet.DeliverHeld(t)\n\t\t\t\tcheck(t)\n\t\t\t},\n"
  out := out ++ "\t\t})\n\t})\n}\n\n"
  let argTys := info.ops.foldl (init := info.config.toArray) fun acc op =>
    acc ++ (op.args.filter (·.ref.isNone)).map (·.ty)
  for n in drawersFor info argTys #[] do
    if let some d := findDecl info n then out := out ++ (← renderDraw info d)
  -- The drawers of the callee's types call its constructors.
  let calleeImport := if (out.splitOn s!"{callee.pkg}.").length > 1 then [callee.path] else []
  return header src pkg (["testing", s!"{callee.path}/{calleeTest}",
    "github.com/kitagry/lean-go-spec/go/lgs", "pgregory.net/rapid"] ++ calleeImport) ++ out

end LeanGoSpec.Gen
