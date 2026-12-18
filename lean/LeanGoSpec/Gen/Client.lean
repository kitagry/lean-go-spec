import LeanGoSpec.Gen.Model
import LeanGoSpec.Gen.SystemTest
import LeanGoSpec.Gen.HTTP
import LeanGoSpec.Routes

/-!
Rendering `http_client_gen_test.go`: the service's `Handler` as an HTTP client
of a server whose routes an `@[api_routes]` value declares. The tests then
drive a real server (`TestServer`) through its own routes. It is a test file of
the service's package, as the server the tests start usually is in that package
too (a `<pkg>test` package would import it, and the tests would import both).
-/

namespace LeanGoSpec.Gen

open Lean Meta

structure RouteInfo where
  op : String
  method : String
  path : String
  ok : Nat
  empty : Option Nat

structure RoutesInfo where
  decl : Name
  routes : List RouteInfo
  errors : List (String × Nat)
  idBase : Nat
  renames : List (String × String)
  lenient : Bool
  reset : Option String
  ignoreKeys : List String
  nullAsAbsent : Bool
  alsoHandler : Bool
  advance : Option String

def natLit (e : Expr) : MetaM Nat := do
  match ← evalNat (← instantiateMVars e) with
  | some n => return n
  | none =>
    match ← whnfD e with
    | .lit (.natVal n) => return n
    | e => throwError "expected a number, got {e}"

def readPair (e : Expr) : MetaM (Expr × Expr) := do
  let (``Prod.mk, #[_, _, a, b]) := (← whnfD e).getAppFnArgs | throwError "not a pair: {e}"
  return (a, b)

/-- The `@[api_routes]` value of `routes`. -/
def readRoutes (routes : Name) : MetaM RoutesInfo := do
  let field (f : Name) := whnfD (mkApp (mkConst f) (mkConst routes))
  let rs ← (← readList (← field ``Routes.routes)).mapM fun r => do
    let (``Route.mk, #[op, m, path, ok, empty]) := (← whnfD r).getAppFnArgs
      | throwError "not a Route: {r}"
    let .const mName _ := (← whnfD m) | throwError "not a Method: {m}"
    let empty ← match (← whnfD empty).getAppFnArgs with
      | (``Option.some, #[_, n]) => some <$> natLit n
      | _ => pure none
    return ⟨← stringLit op, mName.getString!.toUpper, ← stringLit path, ← natLit ok, empty⟩
  let errors ← (← readList (← field ``Routes.errors)).mapM fun p => do
    let (e, n) ← readPair p
    return (← stringLit e, ← natLit n)
  let renames ← (← readList (← field ``Routes.renames)).mapM fun p => do
    let (a, b) ← readPair p
    return (← stringLit a, ← stringLit b)
  let lenient := (← field ``Routes.lenient).isConstOf ``Bool.true
  let reset ← match (← field ``Routes.reset).getAppFnArgs with
    | (``Option.some, #[_, p]) => some <$> stringLit p
    | _ => pure none
  let ignoreKeys ← (← readList (← field ``Routes.ignoreKeys)).mapM stringLit
  let nullAsAbsent := (← field ``Routes.nullAsAbsent).isConstOf ``Bool.true
  let alsoHandler := (← field ``Routes.alsoHandler).isConstOf ``Bool.true
  let advance ← match (← field ``Routes.advance).getAppFnArgs with
    | (``Option.some, #[_, p]) => some <$> stringLit p
    | _ => pure none
  return ⟨routes, rs, errors, ← natLit (← field ``Routes.idBase), renames, lenient, reset,
    ignoreKeys, nullAsAbsent, alsoHandler, advance⟩

/-- The `@[api_routes]` value in `mod` for the service `svc`, if any. -/
def findRoutes (env : Environment) (mod : Name) (svc : Name) : MetaM (Option Name) := do
  let some idx := env.getModuleIdx? mod | return none
  for r in apiRoutesAttr.ext.getModuleEntries env idx do
    -- Up to unfolding, so `service := X.service` is found too; comparing only the
    -- head of each side would take any service's routes (all are `Service.mk`).
    if ← isDefEq (mkApp (mkConst ``Routes.service) (mkConst r)) (mkConst svc) then
      return some r
  return none

/-- A Go expression for `path` with each `{arg}` replaced by `arg a`, the Go
expression of that argument's path form. -/
def pathExpr (path : String) (args : Array GoField) (arg : GoField → String) :
    Except String String := do
  let parts := path.splitOn "{"
  let mut out := #[goString parts.head!]
  for p in parts.tail do
    let [name, rest] := p.splitOn "}" | throw s!"path {path}: unclosed {"{"}"
    let some a := args.find? (·.lean.toString == name)
      | throw s!"path {path}: no argument named {name}"
    out := out.push (arg a)
    unless rest.isEmpty do out := out.push (goString rest)
  return " + ".intercalate out.toList

/-- The route of `op`, and its arguments in the path and in the body. -/
def routeOf (routes : RoutesInfo) (op : GoOp) :
    Except String (RouteInfo × Array GoField × Array GoField) := do
  let tag := op.ctor.getString!
  let some r := routes.routes.find? (·.op == tag)
    | throw s!"{routes.decl} has no route for the operation {tag}"
  let inPath := op.args.filter fun a => (r.path.splitOn s!"\{{a.lean}}").length > 1
  if let some a := inPath.find? (· matches { ty := .optional .., .. }) then
    throw s!"{routes.decl}: {tag}'s argument {a.lean} is an Optional, which a path cannot leave out"
  return (r, inPath, op.args.filter fun a => !inPath.any (·.lean == a.lean))

/-- The Go value of a route's success statuses. -/
def RouteInfo.statuses (r : RouteInfo) : String :=
  match r.empty with
  | some e => s!"lgs.Statuses\{OK: {r.ok}, Empty: {e}}"
  | none => s!"lgs.Statuses\{OK: {r.ok}}"

/-- Whether a value of `ty` holds an id of this service. -/
partial def containsId (info : ServiceInfo) : GoTy → Bool
  | .named n =>
    match findDecl info n with
    | some (.id ..) => true
    | some (.struct _ _ _ fields) | some (.entity _ _ _ fields _) => fields.any (containsId info ·.ty)
    | _ => false
  | .slice t | .ptr t | .optional _ t => containsId info t
  | .prim _ => false

def isIdTy (info : ServiceInfo) : GoTy → Bool
  | .named n => match findDecl info n with
    | some (.id ..) => true
    | _ => false
  | _ => false

/-- The server of one case (`lgs.Server`): the one `-base-url` names, reset to
the config, or a fresh server from the package's `newTestServer`. -/
def serverURLExpr (info : ServiceInfo) (routes : RoutesInfo) : String :=
  let (args, raw) := if info.config.isSome then (", config", "configRaw") else ("", "nil")
  let reset := match routes.reset with
    | some p => goString p
    | none => "\"\""
  s!"lgs.ServerAt(t, {reset}, {raw}, func() lgs.Server \{ return newTestServer(tc{args}) })"

/-- `TestServerRequests`: requests, some broken on purpose, sent to the server's
own routes, with the server's own status codes and field names. Path arguments
are drawn whole (a broken id in a path is a route the server may not have); the
body is broken as `TestHTTP` breaks it, without unknown keys for a lenient server. -/
def renderRouteRequests (info : ServiceInfo) (routes : RoutesInfo) (model : ModelExe) :
    Except String String := do
  let hasIds := !(renderRefTables info).isEmpty
  let mut out := "// TestServerRequests sends requests, some broken on purpose, to the server's\n" ++
    "// routes and the same operations to the reference model, and checks the server\n" ++
    "// answers as the routes say: invalidInput's status for a request the model\n" ++
    "// rejects, and else an answer the spec allows.\n" ++
    "func TestServerRequests(t *testing.T) {\n" ++
    s!"\tm := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.bin}, {goString model.exe}), specHash)\n" ++
    "\trapid.Check(t, func(t *rapid.T) {\n\t\ttc := lgs.NewCase(t)\n" ++
    (if hasIds then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, configRaw, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n" ++
      s!"\t\trefs.SeenCounts(m.Reset(t, configRaw))\n{syncClock info}"
  | none => out := out ++ s!"\t\trefs.SeenCounts(m.Reset(t, nil))\n{syncClock info}"
  out := out ++ s!"\t\tsrv := {serverURLExpr info routes}\n{syncServerClock info (routes.advance.getD "")}\t\trc := lgs.NewRouteClient(srv, &routeShape)\n"
  out := out ++ "\t\tactions := map[string]func(*rapid.T){\n"
  let mutate := if routes.lenient then "lgs.MutateKnownKeys" else "lgs.Mutate"
  let mut cases := 0
  for op in info.ops do
    let tag := op.ctor.getString!
    let (r, inPath, inBody) ← routeOf routes op
    -- A raw id in the body is counted from 0; one inside a struct cannot be told
    -- from other numbers, so such an operation is left to TestServer.
    if routes.idBase != 0 && inBody.any fun a => containsId info a.ty && !isIdTy info a.ty then
      out := out ++ s!"\t\t\t// {tag}: an id inside its body counts from {routes.idBase} on the server; TestServer covers it.\n"
      continue
    let (code, _) ← renderBody info op
    let resp := match op.resp with
      | some t => t.render
      | none => "struct{}"
    let shift (a : GoField) := if isIdTy info a.ty then routes.idBase else 0
    let pathArgs := "map[string]any{" ++ ", ".intercalate (inPath.map fun a =>
      s!"{goString a.lean.toString}: {testLocal a.lean}Raw").toList ++ "}"
    -- The body as the model reads it; CheckRoute shifts its ids for the server.
    let body := if r.method == "GET" || r.method == "DELETE" then "nil"
      else s!"{mutate}(t, map[string]any\{" ++ ", ".intercalate (inBody.map fun a =>
        s!"{goString a.lean.toString}: {testLocal a.lean}Raw").toList ++ "})"
    let idKeys := (inBody.filter (shift · != 0)).map (goString ·.lean.toString)
    let idKeysField := if idKeys.isEmpty then ""
      else s!", IDKeys: []string\{{", ".intercalate idKeys.toList}}"
    -- The path from the raw arguments, as the model reads them.
    let path ← pathExpr r.path op.args fun a => s!"lgs.RawPathArg({testLocal a.lean}Raw, {shift a})"
    out := out ++ s!"\t\t\t{goString tag}: func(t *rapid.T) \{\n" ++ code ++
      s!"\t\t\t\tc := lgs.RouteCase\{Tag: {goString tag}, Method: {goString r.method}, Path: {path}, PathArgs: {pathArgs}, Body: {body}{idKeysField}, OK: {r.statuses}}\n"
    cases := cases + 1
    let check := s!"lgs.CheckRoute[{info.error}, {resp}](t, m, rc, c, {!info.checked})"
    if answersFeedArgs info && op.resp.isSome then
      out := out ++ s!"\t\t\t\tif got, ok := {check}; ok \{\n\t\t\t\t\trefs.SeenIn(got)\n\t\t\t\t}\n"
    else
      out := out ++ s!"\t\t\t\t{check}\n"
    out := out ++ "\t\t\t},\n"
  out := out ++ renderRun info (some ("srv", routes.advance.getD ""))
  -- Every operation left to TestServer: rc is not used.
  if cases == 0 then out := out ++ "\t\t_ = rc\n"
  return out ++ "\t})\n}\n"

/-- The JSON keys of the service's `Optional` values: the fields of its types
and the arguments of its operations. A null under one of these is an absent
value on a `nullAsAbsent` server. -/
def optionalKeys (info : ServiceInfo) : Array String :=
  let isOpt (f : GoField) := f matches { ty := .optional .., .. }
  let fields := info.collected.decls.flatMap fun
    | .entity _ _ _ fs _ | .struct _ _ _ fs => fs.filter isOpt
    | _ => #[]
  let args := info.ops.flatMap fun op => op.args.filter isOpt
  (fields ++ args).foldl (init := #[]) fun acc f =>
    let k := f.lean.toString
    if acc.contains k then acc else acc.push k

/-- Each status names one error, and none is a route's success, or a client
could not tell the answers apart (and the Go map literal would not compile). -/
def checkStatuses (routes : RoutesInfo) : Except String Unit := do
  let mut seen : List Nat := []
  for (e, n) in routes.errors do
    if seen.contains n then
      throw s!"{routes.decl}: status {n} names more than one error"
    if let some r := routes.routes.find? (fun r => r.ok == n || r.empty == some n) then
      throw s!"{routes.decl}: status {n} is both the error {e} and the success of {r.op}"
    seen := n :: seen

def renderClient (info : ServiceInfo) (routes : RoutesInfo) (src : Name) (pkg : String) :
    Except String String := do
  checkStatuses routes
  let ids := info.collected.decls.filterMap fun
    | .id _ name => if name.contains '.' then none else some name
    | _ => none
  let mut out := s!"// newHTTPClient is a Handler that calls srv through the routes of\n" ++
    s!"// {routes.decl}.\n" ++
    "func newHTTPClient(srv lgs.Server) Handler {\n" ++
    "\treturn &routeHandler{rc: lgs.NewRouteClient(srv, &routeShape)}\n}\n\n" ++
    "type routeHandler struct{ rc lgs.RouteClient }\n\n"
  let errs := ", ".intercalate (routes.errors.map fun (e, n) => s!"{n}: {goString e}")
  let renames := ", ".intercalate (routes.renames.map fun (a, b) => s!"{goString a}: {goString b}")
  let shifted := routes.idBase != 0 && !ids.isEmpty
  let options := if shifted then
      let base := s!"{routes.idBase}"
      let ms := ", ".intercalate (ids.toList.map fun n =>
        s!"json.MarshalToFunc(func(enc *jsontext.Encoder, v {n}) error \{ return lgs.WriteShiftedID(enc, v, {base}) })")
      s!"json.WithMarshalers(json.JoinMarshalers({ms}))"
    else "json.JoinOptions()"
  let idTypes := ", ".intercalate (ids.toList.map (s!"reflect.TypeFor[{·}]()"))
  out := out ++ s!"var routeShape = lgs.RouteShape\{\n\tErrors: map[int]string\{{errs}},\n" ++
    s!"\tRenames: map[string]string\{{renames}},\n\tOptions: {options},\n" ++
    (if shifted then s!"\tIDBase: {routes.idBase},\n\tIDTypes: []reflect.Type\{{idTypes}},\n" else "") ++
    (if routes.ignoreKeys.isEmpty then "" else
      s!"\tIgnoreKeys: []string\{{", ".intercalate (routes.ignoreKeys.map goString)}},\n") ++
    (if routes.nullAsAbsent then
      s!"\tNullAsAbsent: true,\n\tOptionalKeys: []string\{{", ".intercalate ((optionalKeys info).map goString).toList}},\n"
     else "") ++ "}\n\n"
  out := out ++ "func routePathArg(v any) string {\n\ts, err := (lgs.RouteClient{Shape: &routeShape}).PathArg(v)\n" ++
    "\tif err != nil {\n\t\tpanic(err)\n\t}\n\treturn s\n}\n\n"
  for op in info.ops do
    let tag := op.ctor.getString!
    let (r, _, inBody) ← routeOf routes op
    if r.empty.isSome && !(match op.resp with | some (.ptr _) => true | _ => false) then
      throw s!"{routes.decl}: {tag} has an empty status but its answer is not an Option"
    if r.empty == some r.ok then
      throw s!"{routes.decl}: {tag}'s empty status is its ok status, so a client could not tell none from an answer"
    let body ← if r.method == "GET" || r.method == "DELETE" then
        if inBody.isEmpty then pure "nil"
        else throw s!"{tag}: a {r.method} route takes no body, but {inBody.map (·.lean)} are not in its path"
      else pure ("map[string]any{" ++ ", ".intercalate (inBody.map fun a =>
        s!"{goString a.lean.toString}: {adapterLocal pkg a.lean}").toList ++ "}")
    let path ← pathExpr r.path op.args fun a => s!"routePathArg({adapterLocal pkg a.lean})"
    let params := ", ".intercalate ("ctx context.Context" ::
      (op.args.map fun a => s!"{adapterLocal pkg a.lean} {a.ty.render}").toList)
    let results := match op.resp with
      | some r => s!"({r.render}, error)"
      | none => "error"
    out := out ++ s!"func (x *routeHandler) {op.name}({params}) {results} \{\n"
    let call (outArg : String) :=
      s!"lgs.CallRoute[{info.error}](ctx, x.rc, {goString r.method}, {path}, {body}, {r.statuses}, {outArg})"
    match op.resp with
    | some resp =>
      out := out ++ s!"\tvar out {resp.render}\n\terr := {call "&out"}\n\treturn out, err\n}\n\n"
    | none => out := out ++ s!"\treturn {call "nil"}\n}\n\n"
  let jsonImports := if shifted then ["encoding/json/jsontext", "encoding/json/v2", "reflect"]
    else ["encoding/json/v2"]
  return header src pkg (["context"] ++ jsonImports ++ [lgsPath]) ++ out

end LeanGoSpec.Gen
