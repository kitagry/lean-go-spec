import LeanGoSpec.Gen.Go

/-!
Rendering `spec_gen_test.go`: the rapid state machine that drives the Handler
and the reference model with the same operations and compares every answer.

Values are drawn from small domains, as phase 0's tuned generator did:
- an entity's `Nat` field (or a `String` field's length) from
  `0..min(bound + 1, 20)`, so one invalid value past the upper bound is drawn too,
- a `Nat` field of a plain structure (a key, a counter) from `0..3`,
- a `Ref α` from the ids seen so far plus one that does not exist.
An argument that breaks an entity's rule is not passed to the Handler (its type
cannot hold it); the model must answer `invalidInput` instead.
-/

namespace LeanGoSpec.Gen

open Lean

/-- `draw<T>` for a Go type name, also for a callee's (`payment.Amount`). -/
def drawFn (name : String) : String := "draw" ++ name.replace "." ""

/-- `New<T>`, in the callee's package for a callee's type. -/
def newFn (name : String) : String :=
  match name.splitOn "." with
  | [pkg, ty] => s!"{pkg}.New{ty}"
  | _ => s!"New{name}"

def findDecl (info : ServiceInfo) (goName : String) : Option GoDecl :=
  info.collected.decls.find? fun
    | .entity _ n .. | .enum _ n .. | .struct _ n .. | .id _ n => n == goName

/-- Names the generated test declares itself. An argument or entity field with
one of these names would shadow it (or redeclare it) and the test would not compile. -/
def testNames : List String :=
  ["t", "m", "h", "ctx", "refs", "op", "got", "err", "v", "label", "lgs", "rapid", "reflect",
   "refTables",
   -- The system test's (`renderSystemTest`).
   "check", "net", "callee", "sys", "obs"]

/-- A Go local for an argument or entity field in the generated test. -/
def testLocal (n : Name) : String :=
  let s := goParam n
  if testNames.contains s then s ++ "_" else s

def drawPrim (ty : GoTy) (hi : Nat) (label : String) : Except String String :=
  match ty with
  | .prim "uint32" => .ok s!"rapid.Uint32Range(0, {hi}).Draw(t, {label})"
  | .prim "uint64" => .ok s!"rapid.Uint64Range(0, {hi}).Draw(t, {label})"
  | .prim "int64" => .ok s!"rapid.Int64Range(-{hi}, {hi}).Draw(t, {label})"
  | .prim "bool" => .ok s!"rapid.Bool().Draw(t, {label})"
  | .prim "string" => .ok s!"rapid.StringOfN(rapid.RuneFrom([]rune(\"aあ\")), 0, {hi}, -1).Draw(t, {label})"
  | ty => .error s!"no generator for {ty.render}"

/-- A Go expression of `(T, any, bool)` drawing a value of `ty`: the value, its
raw (JSON) form for the model, and whether its type can hold it. A `Ref`
anywhere inside comes from the ids `refs` has seen. -/
partial def drawExpr (info : ServiceInfo) (ty : GoTy) (label : String) : Except String String :=
  match ty with
  | .named n =>
    match findDecl info n with
    | some (.id target _) => .ok s!"lgs.DrawRef[{n}](t, refs, {goString target.toString}, {label})"
    | _ => .ok s!"{drawFn n}(t, refs, {label})"
  | .slice e => do
    .ok s!"lgs.DrawList(t, {label}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} })"
  | .ptr e => do
    .ok s!"lgs.DrawOption(t, {label}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} })"
  | .prim _ => do .ok s!"lgs.Value({← drawPrim ty 3 label})"

/-- `draw<T>(t, refs, label) (T, any, bool)` for a declared type. -/
def renderDraw (info : ServiceInfo) : GoDecl → Except String String
  | .entity _ name _ fields rules => do
    let mut out := s!"func {drawFn name}(t *rapid.T, refs *lgs.Refs, label string) ({name}, any, bool) \{\n"
    for f in fields do
      let label := s!"label+\".{f.lean}\""
      let hi := drawBound f.lean rules
      -- `bound + 1` has to fit the Go type, or it wraps to 0 and the edge is never drawn.
      let width : Option Nat := match f.ty with
        | .prim "uint32" => some (2 ^ 32)
        | .prim "uint64" => some (2 ^ 64)
        | _ => none
      let draw ← match width, edgeBound f.lean rules with
        | some w, some b =>
          if b + 1 < w then pure s!"{f.ty.render}(lgs.NearBound(t, {label}, {hi}, {b}))"
          else drawPrim f.ty hi label
        | _, _ => drawPrim f.ty hi label
      out := out ++ s!"\t{testLocal f.lean} := {draw}\n"
    let args := ", ".intercalate (fields.map (testLocal ·.lean)).toList
    let raw := if fields.size == 1 then testLocal fields[0]!.lean
      else "map[string]any{" ++ ", ".intercalate (fields.map fun f =>
        s!"{goString f.lean.toString}: {testLocal f.lean}").toList ++ "}"
    out := out ++ s!"\tv, err := {newFn name}({args})\n\treturn v, {raw}, err == nil\n}\n\n"
    return out
  | .struct _ name _ fields => do
    let mut out := s!"func {drawFn name}(t *rapid.T, refs *lgs.Refs, label string) ({name}, any, bool) \{\n"
    out := out ++ s!"\tvar v {name}\n\traw := map[string]any\{}\n\tok := true\n"
    for f in fields do
      let key := goString f.lean.toString
      out := out ++ s!"\t\{\n\t\tx, xr, xok := {← drawExpr info f.ty s!"label+\".{f.lean}\""}\n" ++
        s!"\t\tv.{f.go} = x\n\t\traw[{key}] = xr\n\t\tok = ok && xok\n\t}\n"
    return out ++ "\treturn v, raw, ok\n}\n\n"
  | .enum _ name _ pre ctors =>
    let vals := ", ".intercalate (ctors.map fun (c, _, _) => s!"{pre}{goName c}").toList
    .ok s!"func {drawFn name}(t *rapid.T, refs *lgs.Refs, label string) ({name}, any, bool) \{\n\tv := rapid.SampledFrom([]{name}\{{vals}}).Draw(t, label)\n\treturn v, string(v), true\n}\n\n"
  | .id .. => .ok ""

/-- The drawers a set of types needs, dependencies included. -/
partial def drawersFor (info : ServiceInfo) (tys : Array GoTy) (acc : Array String) : Array String :=
  tys.foldl (init := acc) fun acc ty =>
    match ty with
    | .named n =>
      if acc.contains n then acc else
      match findDecl info n with
      | some (.struct _ _ _ fields) | some (.entity _ _ _ fields _) =>
        drawersFor info (fields.map (·.ty)) (acc.push n)
      | some (.enum ..) => acc.push n
      | _ => acc
    | .slice t | .ptr t => drawersFor info #[t] acc
    | .prim _ => acc

/-- `var refTables`: the generated id types and their tables, so `refs.SeenIn`
finds ids anywhere inside an answer. Empty when the service has no ids. A
callee's id types (`inventory.ItemID`) are left out. -/
def renderRefTables (info : ServiceInfo) : String :=
  let ids := info.collected.decls.filterMap fun
    | .id target name => if name.contains '.' then none else some (target, name)
    | _ => none
  if ids.isEmpty then "" else
  "var refTables = map[reflect.Type]string{\n" ++ String.join (ids.map fun (target, name) =>
    s!"\treflect.TypeFor[{name}](): {goString target.toString},\n").toList ++ "}\n\n"

structure ModelExe where
  exe : String
  env : String

/-- Draws the arguments of `op` in an action of the state machine: the code,
the `ok` flags of the arguments a type might not hold, and the arguments in the
model's JSON form. -/
def renderArgs (info : ServiceInfo) (op : GoOp) (withRaw := true) :
    Except String (String × Array String × Array String) := do
  let mut out := ""
  let mut oks := #[]
  let mut kvs := #[]
  for a in op.args do
    let v := testLocal a.lean
    let raw := if withRaw then s!"{v}Raw" else "_"
    -- Ids and primitives always fit their Go type.
    let total := match a.ty with
      | .prim _ => true
      | .named n => match findDecl info n with
        | some (.id ..) => true
        | _ => false
      | _ => false
    let ok := if total then "_" else s!"{v}OK"
    out := out ++ s!"\t\t\t\t{v}, {raw}, {ok} := {← drawExpr info a.ty (goString a.lean.toString)}\n"
    unless total do oks := oks.push ok
    kvs := kvs.push s!"{goString a.lean.toString}, {v}Raw"
  return (out, oks, kvs)

def renderSpecTest (info : ServiceInfo) (src : Name) (pkg : String) (model : ModelExe)
    (hash : String) : Except String String := do
  let mut out := ""
  let configParam := match info.config with
    | some ty => s!"config {ty.render}"
    | none => ""
  out := out ++ "// TestSpec drives the Handler and the Lean reference model with the same\n" ++
    "// operations and compares every answer. The package must define, in a\n" ++
    s!"// non-generated _test.go file:\n//\n//\tfunc newTestHandler({configParam}) Handler\n\n"
  out := out ++ s!"const specHash = {goString hash}\n\n"
  out := out ++ "func TestSpec(t *testing.T) {\n" ++
    s!"\tm := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.exe}), specHash)\n" ++
    "\tctx := t.Context()\n\trapid.Check(t, func(t *rapid.T) {\n"
  let refTables := renderRefTables info
  let hasIds := !refTables.isEmpty
  out := out ++ (if hasIds then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, configRaw, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n" ++
      "\t\trefs.SeenCounts(m.Reset(t, configRaw))\n\t\th := newTestHandler(config)\n"
  | none => out := out ++ "\t\trefs.SeenCounts(m.Reset(t, nil))\n\t\th := newTestHandler()\n"
  out := out ++ "\t\tt.Repeat(map[string]func(*rapid.T){\n"
  for op in info.ops do
    out := out ++ s!"\t\t\t{goString op.ctor.getString!}: func(t *rapid.T) \{\n"
    let (code, oks, kvs) ← renderArgs info op
    out := out ++ code
    let opExpr := s!"lgs.Op({", ".intercalate (goString op.ctor.getString! :: kvs.toList)})"
    out := out ++ s!"\t\t\t\top := {opExpr}\n"
    unless oks.isEmpty do
      out := out ++ s!"\t\t\t\tif !({" && ".intercalate oks.toList}) \{\n\t\t\t\t\tlgs.ExpectInvalid(t, m, op)\n\t\t\t\t\treturn\n\t\t\t\t}\n"
    let call := s!"h.{op.name}({", ".intercalate ("ctx" :: (op.args.map (testLocal ·.lean)).toList)})"
    match op.resp with
    | none => out := out ++ s!"\t\t\t\tlgs.CheckErr[{info.error}](t, m, op, {call})\n"
    | some _ =>
      out := out ++ s!"\t\t\t\tgot, err := {call}\n\t\t\t\tlgs.Check[{info.error}](t, m, op, got, err)\n"
      if hasIds then
        out := out ++ "\t\t\t\tif err == nil {\n\t\t\t\t\trefs.SeenIn(got)\n\t\t\t\t}\n"
    out := out ++ "\t\t\t},\n"
  out := out ++ "\t\t})\n\t})\n}\n\n"
  let argTys := info.ops.foldl (init := info.config.toArray) fun acc op => acc ++ op.args.map (·.ty)
  for n in drawersFor info argTys #[] do
    if let some d := findDecl info n then out := out ++ (← renderDraw info d)
  out := out ++ refTables
  let imports := ["testing"] ++ (if hasIds then ["reflect"] else []) ++
    ["github.com/kitagry/lean-go-spec/go/lgs", "pgregory.net/rapid"]
  return header src pkg imports ++ out

end LeanGoSpec.Gen
