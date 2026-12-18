import LeanGoSpec
import LeanGoSpec.Gen.SystemTest
import LeanGoSpec.Gen.HTTP
import LeanGoSpec.Gen.Client
import LeanGoSpec.Serve

/-!
`lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>] [--model-exe <exe>]`

Imports the (already built) module, finds its `@[api_service]` value and writes
the Go files. Run it with `lake exe lean-go-spec` so the module is on the path.
-/

open Lean Meta LeanGoSpec LeanGoSpec.Gen

def usage : String :=
  s!"usage: {toolName} gen <Module> --out <dir> --go-package <pkg> [--service <decl>] [--model-exe <exe>]\n" ++
  s!"       {toolName} gen <Module> --out <dir> --go-package <pkg> --callee <name>=<dir>...\n" ++
  "         (the caller of the module's @[api_system]; one --callee per callee, named by its\n" ++
  "         service name, whose package is the last element of <dir>)"

structure Args where
  module : Name := .anonymous
  out : String := ""
  pkg : String := ""
  service : Option Name := none
  /-- The lake exe of the reference model; `<service name>-model` by default. -/
  modelExe : Option String := none
  /-- For the caller of an `@[api_system]`: each callee's service name and the
  directory of its generated Go package. -/
  callees : List (String × String) := []

def parseArgs : List String → Args → Except String Args
  | [], a => if a.module.isAnonymous || a.out.isEmpty || a.pkg.isEmpty
      then .error usage
      else .ok a
  | "--out" :: d :: rest, a => parseArgs rest { a with out := d }
  | "--go-package" :: p :: rest, a => parseArgs rest { a with pkg := p }
  | "--service" :: s :: rest, a => parseArgs rest { a with service := some s.toName }
  | "--model-exe" :: e :: rest, a => parseArgs rest { a with modelExe := some e }
  | "--callee" :: c :: rest, a =>
    match c.splitOn "=" with
    | [n, d] =>
      if a.callees.any (·.1 == n) then .error s!"--callee {n} is given twice"
      -- `dir/` has no last element to name the package by.
      else parseArgs rest { a with callees := a.callees ++ [(n, String.ofList (d.toList.reverse.dropWhile (· == '/')).reverse)] }
    | _ => .error s!"--callee takes <name>=<dir>, got {c}\n{usage}"
  | m :: rest, a => parseArgs rest { a with module := m.toName }

def findService (env : Environment) (mod : Name) (wanted : Option Name) : Except String Name := do
  let some modIdx := env.getModuleIdx? mod | throw s!"module {mod} is not imported"
  let tagged := (apiServiceAttr.ext.getModuleEntries env modIdx).toList
  match wanted, tagged with
  | some w, _ => if tagged.contains w then pure w else throw s!"{w} is not an @[api_service] in {mod}"
  | none, [s] => pure s
  | none, [] => throw s!"no @[api_service] in {mod}"
  | none, ss => throw s!"several @[api_service] in {mod}, pick one with --service: {ss}"

def gofmt (path : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "gofmt", args := #["-w", path] }
  if out.exitCode != 0 then throw <| .userError s!"gofmt {path}: {out.stderr}"

/-- The Go import path of `dir`, from the nearest `go.mod` above it. -/
partial def goImportPath (dir : System.FilePath) : IO String := do
  let abs ← IO.FS.realPath dir
  let rec go (d : System.FilePath) (rel : List String) : IO String := do
    let gomod := d / "go.mod"
    if ← gomod.pathExists then
      let some line := (← IO.FS.lines gomod).find? (·.startsWith "module ")
        | throw <| .userError s!"no module line in {gomod}"
      let modPath := (line.drop "module ".length).trimAscii.toString
      return "/".intercalate (modPath :: rel)
    match d.parent, d.fileName with
    | some p, some name => if p == d then throw (.userError s!"no go.mod above {dir}") else go p (name :: rel)
    | _, _ => throw <| .userError s!"no go.mod above {dir}"
  go abs []

def findSystem (env : Environment) (mod : Name) : Except String Name := do
  let some modIdx := env.getModuleIdx? mod | throw s!"module {mod} is not imported"
  match (apiSystemAttr.ext.getModuleEntries env modIdx).toList with
  | [s] => pure s
  | [] => throw s!"no @[api_system] in {mod}"
  | ss => throw s!"several @[api_system] in {mod}: {ss}"

/-- `body` with the import of package `time` when it names the package and the
imports do not have it: the time a spec keeps (`time.Time`) reaches many files
through their types, which is easier to see in the text than to track. Comment
lines are left out, so a doc comment naming `time.Time` adds no unused import. -/
def withTimeImport (body : String) : String :=
  let code := "\n".intercalate ((body.splitOn "\n").filter fun l => !(l.trimAsciiStart.toString.startsWith "//"))
  let names := ["time.Time", "time.Duration", "time.Second", "time.Unix"].any fun n => (code.splitOn n).length > 1
  if !names || (body.splitOn "\t\"time\"\n").length > 1 then body
  else match body.splitOn "import (\n" with
    | [pre, post] => pre ++ "import (\n\t\"time\"\n" ++ post
    | _ => body

def writeGo (path : String) (body : String) : IO Unit := do
  IO.FS.writeFile path (withTimeImport body)
  gofmt path
  IO.println s!"wrote {path}"

/-- Empty `path` if the codegen wrote it (a file it no longer generates); a
file someone wrote by hand is kept. -/
def emptyGenerated (path : System.FilePath) (pkg : String) : IO Unit := do
  -- Emptied, not removed: `go generate ./...` lists a package's files before
  -- it runs them, and stops on one that a generator removed.
  let empty := s!"// Code generated by {toolName}. DO NOT EDIT.\n\n" ++
    "// The spec no longer has what this file tested; it is kept empty.\n\n" ++
    s!"package {pkg}\n"
  if ← path.pathExists then
    let body ← IO.FS.readFile path
    if body.startsWith "// Code generated by" && body != empty then
      IO.FS.writeFile path empty
      IO.println s!"emptied {path}"

/-- The path from `dir` to `to`, both existing directories. -/
def relPath (dir to : System.FilePath) : IO String := do
  let parts (p : System.FilePath) : IO (List String) := do
    return ((← IO.FS.realPath p).toString.splitOn "/").filter (!·.isEmpty)
  let (d, t) := (← parts dir, ← parts to)
  let common := (d.zip t).takeWhile (fun (x, y) => x == y) |>.length
  let up := (d.drop common).map fun _ => ".."
  return "/".intercalate (up ++ t.drop common)

/-- The reference model's lake exe, the variable that overrides its path, and
where it is from `dir`, the directory of the Go file that starts it. The model
is an executable of the spec's lake package, which lake puts in `bin` beside the
`lib/lean` that holds the spec's `.olean`s. -/
def modelExeOf (a : Args) (name : String) (dir : String) : IO ModelExe := do
  -- Found from the spec's build output rather than the working directory, so
  -- running the codegen from elsewhere cannot write a wrong path into the Go.
  let lib ← oleanRoot a.module
  let build := (lib.parent.bind (·.parent)).getD lib
  IO.FS.createDirAll dir
  return {
    exe := a.modelExe.getD s!"{name}-model"
    -- A service name like `my-svc` must still give a name a shell can set.
    env := s!"{name.map fun c => if c.isAlphanum then c.toUpper else '_'}_MODEL"
    bin := (← relPath dir build) ++ "/bin" }

/-- The caller of the module's system: its types (the callees' are referred
to), its Handler and the callees' clients, and the system test. -/
def genSystem (a : Args) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := a.module }] {} (trustLevel := 1024)
  let sys ← IO.ofExcept (findSystem env a.module)
  let ctx : Core.Context := { fileName := s!"<{toolName}>", fileMap := default }
  let field (f : Name) := mkApp (Lean.mkConst f) (Lean.mkConst sys)
  let run {α} (x : MetaM α) : IO α := do return (← (x.run').toIO ctx { env }).1
  let obsTy ← run (whnfD (field ``System.Obs))
  let calleeExprs ← run (readCallees (field ``System.callees))
  let mut callees : Array CalleeGen := #[]
  let mut configTys : Array (Option Expr) := #[]
  for e in calleeExprs do
    let info ← run (collectServiceExpr e (sys ++ `callee))
    let some (_, dir) := a.callees.find? (·.1 == info.name)
      | throw <| .userError s!"{sys} calls {info.name}: give its package with --callee {info.name}=<dir>"
    let some pkg := (System.FilePath.mk dir).fileName
      | throw <| .userError s!"--callee {info.name}={dir}: no package name in the directory"
    callees := callees.push
      { pkg := { client := goName info.name ++ "Client", pkg, path := ← goImportPath dir }, info }
    let configTy ← run (whnfD (mkApp (Lean.mkConst ``Service.Config) e))
    configTys := configTys.push (if configTy.isConstOf ``PUnit then none else some configTy)
  for (n, _) in a.callees do
    unless callees.any (·.info.name == n) do
      throw <| .userError s!"{sys} does not call a service named {n}"
  -- Exactly the types each callee's package declares are referred to there.
  let external := callees.toList.map fun c => (c.info.collected.seen, c.pkg.pkg)
  let info ← run (collectServiceExpr (mkApp (Lean.mkConst ``CallingService.toService)
      (field ``System.caller)) (sys ++ `caller) (external := external)
      (extra := #[obsTy] ++ configTys.filterMap id))
  -- The callees' config types as the caller's test names them: the extras after `Obs`.
  let mut next := 1
  for j in [0:callees.size] do
    if configTys[j]!.isSome then
      callees := callees.modify j ({ · with config := info.extras[next]? })
      next := next + 1
  let sysInfo ← run (collectSystem sys)
  for w in info.warnings do IO.eprintln s!"{toolName}: warning: {w}"
  let test ← IO.ofExcept <| renderSystemTest info sysInfo a.module a.pkg callees.toList
    (← modelExeOf a sysInfo.name a.out) (← specHash env a.module)
  let pkgs := callees.toList.map (·.pkg)
  IO.FS.createDirAll a.out
  writeGo s!"{a.out}/types_gen.go" (renderTypes info a.module a.pkg pkgs)
  writeGo s!"{a.out}/api_gen.go" (renderAPI info a.module a.pkg pkgs)
  writeGo s!"{a.out}/system_gen_test.go" test
  -- The caller's own reference model (its `send` without the calls) checks the
  -- HTTP layer's decoding.
  let callerModel ← modelExeOf a s!"{sysInfo.name}-caller" a.out
  writeGo s!"{a.out}/http_gen.go" (renderHTTP info a.module a.pkg pkgs)
  writeGo s!"{a.out}/http_gen_test.go"
    (← IO.ofExcept <| renderCallerHTTPTest info a.module a.pkg callees.toList callerModel)

def gen (a : Args) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := a.module }] {} (trustLevel := 1024)
  let svc ← IO.ofExcept (findService env a.module a.service)
  let ctx : Core.Context := { fileName := s!"<{toolName}>", fileMap := default }
  let (info, _) ← (collectService svc |>.run').toIO ctx { env }
  for w in info.warnings do IO.eprintln s!"{toolName}: warning: {w}"
  let (st, _) ← (checkStatus svc |>.run').toIO ctx { env }
  if st.needsProof && st.proofs.isEmpty then
    IO.eprintln s!"{toolName}: warning: the check of {svc} is not proved to agree with its spec \
      (no @[check_iff] theorem; see #check_spec)"
  IO.FS.createDirAll s!"{a.out}/{a.pkg}test"
  let model ← modelExeOf a info.name a.out
  let hash ← specHash env a.module
  let testModel ← modelExeOf a info.name s!"{a.out}/{a.pkg}test"
  let pkgPath ← goImportPath a.out
  -- The service's HTTP routes, if the spec declares them: a client of a real
  -- server, and tests that drive one.
  let routes ← (do
      match ← findRoutes env a.module svc with
      | some r => return some (← readRoutes r)
      | none => return none : MetaM (Option RoutesInfo)).run'.toIO ctx { env } |>.map (·.1)
  -- A service tested through its server has no Handler of its own to test,
  -- unless its routes ask for one too.
  let handlerTests := routes.all (·.alsoHandler)
  let spec ← IO.ofExcept <| if handlerTests then renderSpecTest info a.module a.pkg model hash
    else renderSpecShared info a.module a.pkg hash
  let httpTest ← if handlerTests then some <$> IO.ofExcept (renderHTTPTest info a.module a.pkg model)
    else pure none
  for (file, body) in [("types_gen.go", renderTypes info a.module a.pkg),
                       ("api_gen.go", renderAPI info a.module a.pkg),
                       ("spec_gen_test.go", spec),
                       ("http_gen.go", renderHTTP info a.module a.pkg),
                       (s!"{a.pkg}test/model_gen.go", renderModel info a.module a.pkg pkgPath testModel hash),
                       (s!"{a.pkg}test/faults_gen.go", renderFaults info a.module a.pkg pkgPath)] do
    writeGo s!"{a.out}/{file}" body
  match httpTest with
  | some body => writeGo s!"{a.out}/http_gen_test.go" body
  | none => emptyGenerated s!"{a.out}/http_gen_test.go" a.pkg
  if let some r := routes then
    writeGo s!"{a.out}/http_client_gen_test.go" (← IO.ofExcept <| renderClient info r a.module a.pkg)
    let serverTest ← IO.ofExcept <| renderSpecTest info a.module a.pkg model hash (.server (serverURLExpr info r) (r.advance.getD ""))
    let requests ← IO.ofExcept <| renderRouteRequests info r model
    writeGo s!"{a.out}/server_gen_test.go" (serverTest ++ "\n" ++ requests)
  else
    -- Routes taken out of the spec: the tests generated from them would keep
    -- driving the old routes. Only a file the codegen wrote is emptied.
    for f in ["http_client_gen_test.go", "server_gen_test.go"] do
      emptyGenerated s!"{a.out}/{f}" a.pkg

def main : List String → IO UInt32
  | "gen" :: rest => do
    match parseArgs rest {} with
    | .error e => IO.eprintln e; return 2
    | .ok a =>
      try
        if a.callees.isEmpty then gen a else genSystem a
        return 0
      catch e => IO.eprintln s!"{toolName}: {e}"; return 1
  | _ => do
    IO.eprintln usage
    return 2
