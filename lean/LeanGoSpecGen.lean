import LeanGoSpec
import LeanGoSpec.Gen.SystemTest
import LeanGoSpec.Serve

/-!
`lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>]`

Imports the (already built) module, finds its `@[api_service]` value and writes
the Go files. Run it with `lake exe lean-go-spec` so the module is on the path.
-/

open Lean Meta LeanGoSpec LeanGoSpec.Gen

def usage : String :=
  "usage: lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>]\n" ++
  "       lean-go-spec gen <Module> --out <dir> --go-package <pkg> --callee-out <dir> --callee-package <pkg>\n" ++
  "         (the caller of the module's @[api_system])"

structure Args where
  module : Name := .anonymous
  out : String := ""
  pkg : String := ""
  service : Option Name := none
  /-- The lake exe of the reference model; `<service name>-model` by default. -/
  modelExe : Option String := none
  /-- For the caller of an `@[api_system]`: the callee's generated Go package. -/
  calleeOut : Option String := none
  calleePkg : Option String := none

def parseArgs : List String → Args → Except String Args
  | [], a => if a.module.isAnonymous || a.out.isEmpty || a.pkg.isEmpty
      then .error usage
      else .ok a
  | "--out" :: d :: rest, a => parseArgs rest { a with out := d }
  | "--go-package" :: p :: rest, a => parseArgs rest { a with pkg := p }
  | "--service" :: s :: rest, a => parseArgs rest { a with service := some s.toName }
  | "--model-exe" :: e :: rest, a => parseArgs rest { a with modelExe := some e }
  | "--callee-out" :: d :: rest, a => parseArgs rest { a with calleeOut := some d }
  | "--callee-package" :: p :: rest, a => parseArgs rest { a with calleePkg := some p }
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

def writeGo (path : String) (body : String) : IO Unit := do
  IO.FS.writeFile path body
  gofmt path
  IO.println s!"wrote {path}"

/-- The reference model's lake exe, and the variable that overrides its path. -/
def modelExeOf (a : Args) (name : String) : ModelExe := {
  exe := a.modelExe.getD s!"{name}-model"
  -- A service name like `my-svc` must still give a name a shell can set.
  env := s!"{name.map fun c => if c.isAlphanum then c.toUpper else '_'}_MODEL" }

/-- The caller of the module's system: its types (the callee's are referred
to), its Handler and the callee's client, and the system test. -/
def genSystem (a : Args) (calleeOut calleePkg : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := a.module }] {} (trustLevel := 1024)
  let sys ← IO.ofExcept (findSystem env a.module)
  let ctx : Core.Context := { fileName := "<lean-go-spec>", fileMap := default }
  let field (f : Name) := mkApp (Lean.mkConst f) (Lean.mkConst sys)
  let run {α} (x : MetaM α) : IO α := do return (← (x.run').toIO ctx { env }).1
  let obsTy ← run (whnfD (field ``System.Obs))
  let calleeInfo ← run (collectServiceExpr (field ``System.callee) (sys ++ `callee))
  -- Exactly the types the callee's package declares are referred to there.
  let info ← run (collectServiceExpr (field ``System.caller) (sys ++ `caller)
    (external := some (calleeInfo.collected.seen, calleePkg)) (extra := #[obsTy]))
  let sysInfo ← run (collectSystem sys)
  for w in info.warnings do IO.eprintln s!"lean-go-spec: warning: {w}"
  let callee : CalleePkg := {
    client := goName calleeInfo.name ++ "Client", pkg := calleePkg, path := ← goImportPath calleeOut }
  let test ← IO.ofExcept <| renderSystemTest info sysInfo a.module a.pkg callee calleeInfo
    (modelExeOf a sysInfo.name) (← specHash env a.module)
  IO.FS.createDirAll a.out
  writeGo s!"{a.out}/types_gen.go" (renderTypes info a.module a.pkg callee)
  writeGo s!"{a.out}/api_gen.go" (renderAPI info a.module a.pkg callee)
  writeGo s!"{a.out}/system_gen_test.go" test

def gen (a : Args) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := a.module }] {} (trustLevel := 1024)
  let svc ← IO.ofExcept (findService env a.module a.service)
  let ctx : Core.Context := { fileName := "<lean-go-spec>", fileMap := default }
  let (info, _) ← (collectService svc |>.run').toIO ctx { env }
  for w in info.warnings do IO.eprintln s!"lean-go-spec: warning: {w}"
  IO.FS.createDirAll s!"{a.out}/{a.pkg}test"
  let model := modelExeOf a info.name
  let hash ← specHash env a.module
  let test ← IO.ofExcept <| renderSpecTest info a.module a.pkg model hash
  let pkgPath ← goImportPath a.out
  for (file, body) in [("types_gen.go", renderTypes info a.module a.pkg),
                       ("api_gen.go", renderAPI info a.module a.pkg),
                       ("spec_gen_test.go", test),
                       (s!"{a.pkg}test/model_gen.go", renderModel info a.module a.pkg pkgPath model hash),
                       (s!"{a.pkg}test/faults_gen.go", renderFaults info a.module a.pkg pkgPath)] do
    writeGo s!"{a.out}/{file}" body

def main : List String → IO UInt32
  | "gen" :: rest => do
    match parseArgs rest {} with
    | .error e => IO.eprintln e; return 2
    | .ok a =>
      try
        match a.calleeOut, a.calleePkg with
        | some o, some p => genSystem a o p
        | none, none => gen a
        | _, _ => throw <| .userError "give both --callee-out and --callee-package"
        return 0
      catch e => IO.eprintln s!"lean-go-spec: {e}"; return 1
  | _ => do
    IO.eprintln usage
    return 2
