import LeanGoSpec.Gen.Test

/-!
Rendering the `<pkg>test` package of a service:
- `model_gen.go`: the Lean reference model as the service's `Handler`. It is
  the service the tests of a caller talk to, in place of a hand-written mock,
  so the mock behaves as the spec says (compose's `paymenttest.Model`).
- `faults_gen.go`: a `Handler` that sends every call through `lgs.Net`, where
  rapid picks a fault (lost before or after it is applied, delayed, duplicated).
-/

namespace LeanGoSpec.Gen

open Lean

/-- `ty` as seen from another package that imports the service's as `pkg`. -/
partial def GoTy.qualify (pkg : String) : GoTy → GoTy
  | .prim n => .prim n
  | .named n => .named (if n.contains '.' then n else s!"{pkg}.{n}")
  | .slice t => .slice (t.qualify pkg)
  | .ptr t => .ptr (t.qualify pkg)

/-- Locals and packages of the generated methods (the service's `pkg` among
them) that an argument must not shadow. -/
def adapterLocal (pkg : String) (n : Name) : String :=
  let s := goParam n
  if [pkg, "m", "f", "ctx", "out", "err", "lgs", "isSpecErr"].contains s then s ++ "_" else s

def opParams (pkg : String) (op : GoOp) : String :=
  ", ".intercalate ("ctx context.Context" ::
    (op.args.map fun a => s!"{adapterLocal pkg a.lean} {(a.ty.qualify pkg).render}").toList)

def opResults (pkg : String) (op : GoOp) : String :=
  match op.resp with
  | some r => s!"({(r.qualify pkg).render}, error)"
  | none => "error"

def resetDoc : String :=
  "// Reset starts a new run. It returns how many rows of each table the config\n" ++
  "// created, by the Lean name of the row type.\n"

def renderModel (info : ServiceInfo) (src : Name) (pkg pkgPath : String) (model : ModelExe)
    (hash : String) : String := Id.run do
  let mut out := header src s!"{pkg}test"
    ["context", "testing", pkgPath, "github.com/kitagry/lean-go-spec/go/lgs"]
  out := out ++ s!"const specHash = {goString hash}\n\n"
  out := out ++ s!"// Model is {info.decl} served by its Lean reference model, as a {pkg}.Handler.\n" ++
    "// An error that is not the spec's means the model process misbehaved.\n" ++
    "type Model struct{ m *lgs.Model }\n\n" ++
    s!"var _ {pkg}.Handler = (*Model)(nil)\n\n" ++
    "// Start starts one model process for the whole test; call Reset for each run.\n" ++
    "func Start(t testing.TB) *Model {\n\tt.Helper()\n" ++
    s!"\treturn &Model\{m: lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.exe}), specHash)}\n}\n\n"
  match info.config with
  | some ty =>
    out := out ++ resetDoc ++ s!"func (m *Model) Reset(config {(ty.qualify pkg).render}) (map[string]uint32, error) \{ return m.m.ResetTo(config) }\n\n"
  | none =>
    out := out ++ resetDoc ++ "func (m *Model) Reset() (map[string]uint32, error) { return m.m.ResetTo(nil) }\n\n"
  for op in info.ops do
    let kvs := op.args.toList.map fun a => s!"{goString a.lean.toString}, {adapterLocal pkg a.lean}"
    let opExpr := s!"lgs.Op({", ".intercalate (goString op.ctor.getString! :: kvs)})"
    out := out ++ s!"func (m *Model) {op.name}({opParams pkg op}) {opResults pkg op} \{\n"
    match op.resp with
    | some r =>
      out := out ++ s!"\tvar out {(r.qualify pkg).render}\n" ++
        s!"\terr := lgs.Invoke[{pkg}.{info.error}](m.m, {opExpr}, &out)\n\treturn out, err\n}\n\n"
    | none =>
      out := out ++ s!"\treturn lgs.Invoke[{pkg}.{info.error}](m.m, {opExpr}, nil)\n}\n\n"
  return out

def renderFaults (info : ServiceInfo) (src : Name) (pkg pkgPath : String) : String := Id.run do
  let mut out := header src s!"{pkg}test" ["context", "errors", pkgPath, "github.com/kitagry/lean-go-spec/go/lgs"]
  out := out ++ s!"// Faulty sends every call to h through n, where rapid picks a fault. A\n" ++
    s!"// caller's test passes it to the caller as its {pkg}.Handler.\n" ++
    s!"func Faulty(h {pkg}.Handler, n *lgs.Net) {pkg}.Handler \{ return faulty\{h, n} }\n\n" ++
    s!"type faulty struct \{\n\th {pkg}.Handler\n\tn *lgs.Net\n}\n\n" ++
    s!"func isSpecErr(err error) bool \{\n\tvar e {pkg}.{info.error}\n\treturn errors.As(err, &e)\n}\n\n"
  for op in info.ops do
    let args := ", ".intercalate ("ctx" :: (op.args.map (adapterLocal pkg ·.lean)).toList)
    out := out ++ s!"func (f faulty) {op.name}({opParams pkg op}) {opResults pkg op} \{\n"
    match op.resp with
    | some r =>
      out := out ++ s!"\treturn lgs.Call(f.n, isSpecErr, func() ({(r.qualify pkg).render}, error) \{ return f.h.{op.name}({args}) })\n}\n\n"
    | none =>
      out := out ++ s!"\t_, err := lgs.Call(f.n, isSpecErr, func() (struct\{}, error) \{ return struct\{}\{}, f.h.{op.name}({args}) })\n\treturn err\n}\n\n"
  return out

end LeanGoSpec.Gen
