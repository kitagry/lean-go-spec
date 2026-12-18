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

/-- Whether the answers carry values later arguments are drawn from: ids, or
`Echo` values. The tests then record what each answer shows (`refs.SeenIn`). -/
def answersFeedArgs (info : ServiceInfo) : Bool :=
  info.collected.decls.any fun
    | .id .. | .echo _ => true
    | _ => false

def findDecl (info : ServiceInfo) (goName : String) : Option GoDecl :=
  info.collected.decls.find? fun
    | .entity _ n .. | .enum _ n .. | .struct _ n .. | .id _ n | .echo n => n == goName

def drawPrim (ty : GoTy) (hi : Nat) (label : String) : Except String String :=
  match ty with
  | .prim "uint32" => .ok s!"rapid.Uint32Range(0, {hi}).Draw(t, {label})"
  | .prim "uint64" => .ok s!"rapid.Uint64Range(0, {hi}).Draw(t, {label})"
  | .prim "int64" => .ok s!"rapid.Int64Range(-{hi}, {hi}).Draw(t, {label})"
  | .prim "bool" => .ok s!"rapid.Bool().Draw(t, {label})"
  | .prim "string" => .ok s!"refs.DrawString(t, {label}, -1)"
  | ty => .error s!"no generator for {ty.render}"

/-- A Go expression of `(T, any, bool)` drawing a value of `ty`: the value, its
raw (JSON) form for the model, and whether its type can hold it. A `Ref`
anywhere inside comes from the ids `refs` has seen. -/
partial def drawExpr (info : ServiceInfo) (ty : GoTy) (label : String) : Except String String :=
  match ty with
  | .named n =>
    match findDecl info n with
    | some (.id target _) => .ok s!"lgs.DrawRef[{n}](t, refs, {goString target.toString}, {label})"
    | some (.echo _) => .ok s!"lgs.DrawEcho[{n}](t, refs, {label})"
    | _ => if n == "time.Time" then .ok s!"lgs.DrawTime(t, refs, {label})" else .ok s!"{drawFn n}(t, refs, {label})"
  | .slice e => do
    .ok s!"lgs.DrawList(t, {label}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} })"
  | .ptr e => do
    .ok s!"lgs.DrawOption(t, {label}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} })"
  | .optional _ e => do
    .ok (s!"lgs.DrawOptional(t, {label}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} }, " ++
      s!"func(v {e.render}, set bool) {ty.render} \{ return {ty.render}\{Val: v, Set: set} })")
  | .prim _ => do .ok s!"lgs.Value({← drawPrim ty 3 label})"

/-- `draw<T>(t, refs, label) (T, any, bool)` for a declared type. -/
def renderDraw (info : ServiceInfo) : GoDecl → Except String String
  | .entity _ name _ fields rules => do
    let mut out := s!"func {drawFn name}(t *rapid.T, refs *lgs.Refs, label string) ({name}, any, bool) \{\n"
    -- Each field's raw form, and whether its draw fits its type (a list's elements).
    let mut raws : Array String := #[]
    let mut oks : Array String := #[]
    for f in fields do
      let label := s!"label+\".{f.lean}\""
      let hi := drawBound f.lean rules
      let x := testLocal f.lean
      -- A bound on a string's or a list's length, for drawing up to it and past it.
      let lenBound := match upperBound f.lean (byLength rules) with
        | some b => toString b
        | none => "-1"
      match f.ty with
      | .prim "string" =>
        let draw := if trimBound f.lean rules then "DrawStringTrim" else "DrawString"
        out := out ++ s!"\t{x} := refs.{draw}(t, {label}, {lenBound})\n"
        raws := raws.push x
      | .slice e =>
        out := out ++ s!"\t{x}, {x}Raw, {x}OK := lgs.DrawListNear(t, {label}, {lenBound}, func(t *rapid.T, label string) ({e.render}, any, bool) \{ return {← drawExpr info e "label"} })\n"
        raws := raws.push s!"{x}Raw"
        oks := oks.push s!"{x}OK"
      | .prim _ =>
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
        out := out ++ s!"\t{x} := {draw}\n"
        raws := raws.push x
      | ty =>
        out := out ++ s!"\t{x}, {x}Raw, {x}OK := {← drawExpr info ty label}\n"
        raws := raws.push s!"{x}Raw"
        oks := oks.push s!"{x}OK"
    let args := ", ".intercalate (fields.map (testLocal ·.lean)).toList
    let raw := if fields.size == 1 then raws[0]!
      else "map[string]any{" ++ ", ".intercalate ((fields.zip raws).map fun (f, r) =>
        s!"{goString f.lean.toString}: {r}").toList ++ "}"
    let ok := " && ".intercalate ("err == nil" :: oks.toList)
    out := out ++ s!"\tv, err := {newFn name}({args})\n\treturn v, {raw}, {ok}\n}\n\n"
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
  | .id .. | .echo _ => .ok ""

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
    | .slice t | .ptr t | .optional _ t => drawersFor info #[t] acc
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
  /-- Where lake puts the executables, relative to the directory of the
  generated file that starts the model. -/
  bin : String := ""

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

/-- After the reset: a spec with a clock sets the case's clock to the model's time. -/
def syncClock (info : ServiceInfo) : String :=
  if info.clockSteps.isSome then "\t\tm.SyncClock(t, tc)\n\t\trefs.UseClock(tc.Clock())\n" else ""

/-- With `-base-url`, a spec with a clock puts the server's clock at the case's
time through the routes' advance path. -/
def syncServerClock (info : ServiceInfo) (advancePath : String) : String :=
  if info.clockSteps.isSome then s!"\t\tlgs.SyncServerClock(t, tc, srv, {goString advancePath})\n" else ""

/-- The end of the actions' map and the run. A spec with a clock gets one more
action that moves it by one of its steps: the model's, the case's, and with
`-base-url` the server's through `advancePath` (on a server test, `srv`). -/
def renderRun (info : ServiceInfo) (server : Option (String × String) := none) : String :=
  let run := "\tt.Repeat(actions)\n"
  match info.clockSteps with
  | none => "}\n" ++ run
  | some steps =>
    let ss := ", ".intercalate (steps.map toString)
    let (srv, path) := server.getD ("lgs.Server{}", "")
    let act := s!"actions[\"advance\"] = func(t *rapid.T) \{\n" ++
      s!"lgs.Advance(t, m, tc, {srv}, {goString path}, rapid.SampledFrom([]int\{{ss}}).Draw(t, \"seconds\"))\n}\n"
    -- gofmt indents it.
    match server with
    | none => "}\n" ++ act ++ run
    | some _ => "}\n" ++ s!"if lgs.CanAdvance({goString path}) \{\n" ++ act ++ "}\n" ++ run

/-- The test drives a Handler (`TestSpec`), or a server through its routes
(`TestServer`, with the generated HTTP client `newHTTPClient`; `url` is the
expression of the server's base URL). -/
inductive SpecTarget where
  | handler
  /-- `srv` is the Go expression of the case's `lgs.Server`; `advancePath` the
  routes' path that moves its clock with `-base-url` ("" for none). -/
  | server (srv : String) (advancePath : String)

/-- The drawers of the config and the operations' arguments, and `refTables`:
`spec_gen_test.go` has them once per package, for the server tests too. -/
def renderDrawers (info : ServiceInfo) : Except String String := do
  let mut out := ""
  let argTys := info.ops.foldl (init := info.config.toArray) fun acc op => acc ++ op.args.map (·.ty)
  for n in drawersFor info argTys #[] do
    if let some d := findDecl info n then out := out ++ (← renderDraw info d)
  return out ++ renderRefTables info

def renderSpecTest (info : ServiceInfo) (src : Name) (pkg : String) (model : ModelExe)
    (hash : String) (target : SpecTarget := .handler) : Except String String := do
  let mut out := ""
  let configParam := match info.config with
    | some ty => s!"config {ty.render}"
    | none => ""
  let configArg := if info.config.isSome then "config" else ""
  let sep := if info.config.isSome then ", " else ""
  let (testName, newHandler, doc) := match target with
    | .handler =>
      ("TestSpec", s!"newTestHandler(tc{sep}{configArg})",
        "// TestSpec drives the Handler and the Lean reference model with the same\n" ++
        "// operations and compares every answer. The package must define, in a\n" ++
        s!"// non-generated _test.go file:\n//\n//\tfunc newTestHandler(t *lgs.Case{sep}{configParam}) Handler\n\n" ++
        s!"const specHash = {goString hash}\n\n")
    | .server srv _ =>
      ("TestServer", srv,
        "// TestServer drives a server through its HTTP routes, with the generated\n" ++
        "// client, and the Lean reference model with the same operations. The package\n" ++
        "// must define, in a non-generated _test.go file, a function that starts a\n" ++
        "// fresh server for each case and returns its base URL and the headers its\n" ++
        "// requests need (credentials):\n//\n" ++
        s!"//\tfunc newTestServer(t *lgs.Case{sep}{configParam}) lgs.Server\n//\n" ++
        "// With -base-url (and -header), the tests drive the server there instead, and\n" ++
        "// reset it before each case through the routes' reset path.\n")
  out := out ++ doc
  out := out ++ s!"func {testName}(t *testing.T) \{\n" ++
    s!"\tm := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.bin}, {goString model.exe}), specHash)\n" ++
    "\tctx := t.Context()\n\trapid.Check(t, func(t *rapid.T) {\n\t\ttc := lgs.NewCase(t)\n"
  let refTables := renderRefTables info
  let hasIds := !refTables.isEmpty
  out := out ++ (if hasIds then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, configRaw, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n" ++
      s!"\t\trefs.SeenCounts(m.Reset(t, configRaw))\n{syncClock info}"
  | none => out := out ++ s!"\t\trefs.SeenCounts(m.Reset(t, nil))\n{syncClock info}"
  out := out ++ match target with
    | .handler => s!"\t\th := {newHandler}\n"
    | .server _ path => s!"\t\tsrv := {newHandler}\n{syncServerClock info path}\t\th := newHTTPClient(srv)\n"
  out := out ++ "\t\tactions := map[string]func(*rapid.T){\n"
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
    | none =>
      if info.checked then
        out := out ++ s!"\t\t\t\tlgs.Observe[{info.error}](t, m, op, nil, {call})\n"
      else
        out := out ++ s!"\t\t\t\tlgs.CheckErr[{info.error}](t, m, op, {call})\n"
    | some _ =>
      -- A spec that allows more than one answer checks the Handler's answer.
      let compare := if info.checked then "Observe" else "Check"
      out := out ++ s!"\t\t\t\tgot, err := {call}\n\t\t\t\tlgs.{compare}[{info.error}](t, m, op, got, err)\n"
      if answersFeedArgs info then
        out := out ++ "\t\t\t\tif err == nil {\n\t\t\t\t\trefs.SeenIn(got)\n\t\t\t\t}\n"
    out := out ++ "\t\t\t},\n"
  out := out ++ (match target with
    | .handler => renderRun info
    | .server _ path => renderRun info (some ("srv", path))) ++ "\t})\n}\n\n"
  match target with
  | .handler =>
    out := out ++ (← renderDrawers info)
    let imports := ["testing"] ++ (if hasIds then ["reflect"] else []) ++
      [lgsPath, "pgregory.net/rapid"]
    return header src pkg imports ++ out
  | .server .. =>
    return header src pkg ["testing", lgsPath, "pgregory.net/rapid"] ++ out

/-- `spec_gen_test.go` of a service tested through its server only: no
`TestSpec`, but what the server tests share with it (the spec's hash, the
drawers, `refTables`). -/
def renderSpecShared (info : ServiceInfo) (src : Name) (pkg : String) (hash : String) :
    Except String String := do
  let out := s!"const specHash = {goString hash}\n\n" ++ (← renderDrawers info)
  -- Only the packages the drawers name: a spec with nothing to draw has none.
  let uses (p : String) := (out.splitOn p).length > 1
  let imports := (if uses "reflect." then ["reflect"] else []) ++
    (if uses "lgs." then [lgsPath] else []) ++ (if uses "rapid." then ["pgregory.net/rapid"] else [])
  return header src pkg imports ++ out

end LeanGoSpec.Gen
