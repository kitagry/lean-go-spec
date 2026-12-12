import LeanGoSpec
import LeanGoSpec.Gen.Test
import LeanGoSpec.Serve

/-!
`lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>]`

Imports the (already built) module, finds its `@[api_service]` value and writes
the Go files. Run it with `lake exe lean-go-spec` so the module is on the path.
-/

open Lean Meta LeanGoSpec LeanGoSpec.Gen

def usage : String :=
  "usage: lean-go-spec gen <Module> --out <dir> --go-package <pkg> [--service <decl>]"

structure Args where
  module : Name := .anonymous
  out : String := ""
  pkg : String := ""
  service : Option Name := none
  /-- The lake exe of the reference model; `<service name>-model` by default. -/
  modelExe : Option String := none

def parseArgs : List String → Args → Except String Args
  | [], a => if a.module.isAnonymous || a.out.isEmpty || a.pkg.isEmpty
      then .error usage
      else .ok a
  | "--out" :: d :: rest, a => parseArgs rest { a with out := d }
  | "--go-package" :: p :: rest, a => parseArgs rest { a with pkg := p }
  | "--service" :: s :: rest, a => parseArgs rest { a with service := some s.toName }
  | "--model-exe" :: e :: rest, a => parseArgs rest { a with modelExe := some e }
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

def gen (a : Args) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := a.module }] {} (trustLevel := 1024)
  let svc ← IO.ofExcept (findService env a.module a.service)
  let ctx : Core.Context := { fileName := "<lean-go-spec>", fileMap := default }
  let (info, _) ← (collectService svc |>.run').toIO ctx { env }
  for w in info.warnings do IO.eprintln s!"lean-go-spec: warning: {w}"
  IO.FS.createDirAll a.out
  let model : ModelExe := {
    exe := a.modelExe.getD s!"{info.name}-model"
    -- A service name like `my-svc` must still give a name a shell can set.
    env := s!"{info.name.map fun c => if c.isAlphanum then c.toUpper else '_'}_MODEL" }
  let test ← IO.ofExcept <| renderSpecTest info a.module a.pkg model (← specHash env a.module)
  for (file, body) in [("types_gen.go", renderTypes info a.module a.pkg),
                       ("api_gen.go", renderAPI info a.module a.pkg),
                       ("spec_gen_test.go", test)] do
    let path := s!"{a.out}/{file}"
    IO.FS.writeFile path body
    gofmt path
    IO.println s!"wrote {path}"

def main : List String → IO UInt32
  | "gen" :: rest => do
    match parseArgs rest {} with
    | .error e => IO.eprintln e; return 2
    | .ok a =>
      try gen a; return 0
      catch e => IO.eprintln s!"lean-go-spec: {e}"; return 1
  | _ => do
    IO.eprintln usage
    return 2
