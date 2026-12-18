import LeanGoSpec.Gen.SystemTest

/-!
Rendering the HTTP layer of a service (`http_gen.go`) and its test
(`http_gen_test.go`).

`NewHTTPHandler(h)` serves the Handler as `POST /<operation>` with the arguments
as a JSON object, keyed by their Lean names. It answers what the reference
model's CLI answers, with an HTTP status (docs/reference.md, "HTTP"):
- `{"ok":<Resp>}`, 200,
- `{"error":"invalidInput"}`, 400, for an argument that breaks an entity's rule,
- `{"error":"<other>"}`, 422, for any other error of the spec,
- `{"protocolError":"..."}`, 400, for a malformed request (a missing or unknown
  key, `null` where no `Option` is, a number that is not a natural number), or
  413 for a body over 1 MiB,
- `{"internalError":"..."}`, 500, when the Handler fails outside the spec.

The decoding is the strict one of `types_gen.go`, which reads JSON as the Lean
model does. `TestHTTP` checks it: it sends the same requests, some of them
broken on purpose (`lgs.Mutate`), to the HTTP layer and to the reference model
and compares the answers.
-/

namespace LeanGoSpec.Gen

open Lean

/-- The request type of an operation (`createRequest`). -/
def requestName (op : GoOp) : String := op.name.decapitalize ++ "Request"

def renderHTTP (info : ServiceInfo) (src : Name) (pkg : String) (callees : List CalleePkg := []) :
    String := Id.run do
  let mut out := ""
  out := out ++ s!"// NewHTTPHandler serves h over HTTP: POST /<operation> with the arguments as a\n" ++
    "// JSON object keyed by their Lean names. It answers {\"ok\":...} (200),\n" ++
    "// {\"error\":\"invalidInput\"} (400), {\"error\":\"<another error of the spec>\"} (422),\n" ++
    "// {\"protocolError\":\"...\"} (400) for a malformed request, as the reference\n" ++
    "// model does, or {\"internalError\":\"...\"} (500) when h fails outside the spec.\n" ++
    "func NewHTTPHandler(h Handler) http.Handler {\n\tmux := http.NewServeMux()\n"
  for op in info.ops do
    let tag := op.ctor.getString!
    let args := ", ".intercalate ("r.Context()" :: (op.args.map (s!"req.{·.go.capitalize}")).toList)
    let call := s!"h.{op.name}({args})"
    out := out ++ s!"\tmux.HandleFunc({goString s!"POST /{tag}"}, func(w http.ResponseWriter, r *http.Request) \{\n" ++
      s!"\t\tvar req {requestName op}\n\t\tif !httpDecode(w, r, &req) \{\n\t\t\treturn\n\t\t}\n"
    match op.resp with
    | some _ => out := out ++ s!"\t\tgot, err := {call}\n\t\thttpReply(w, got, err)\n"
    | none => out := out ++ s!"\t\thttpReply(w, nil, {call})\n"
    out := out ++ "\t})\n"
  out := out ++ "\treturn mux\n}\n\n"
  for op in info.ops do
    let fields := op.args.map fun a => { a with go := a.go.capitalize }
    let fs := String.join (fields.map fun f => s!"\t{f.go} {f.ty.render} `json:{f.jsonTag}`\n").toList
    out := out ++ s!"// {requestName op} is the body of POST /{op.ctor.getString!}.\n" ++
      s!"type {requestName op} struct \{\n{fs}}\n\n" ++ renderStructDecode (requestName op) fields
  out := out ++ s!"// httpMaxBody bounds a request body, so one request cannot fill the memory.
const httpMaxBody = 1 << 20

func httpDecode(w http.ResponseWriter, r *http.Request, v any) bool \{
	b, err := io.ReadAll(http.MaxBytesReader(w, r.Body, httpMaxBody))
	if _, ok := errors.AsType[*http.MaxBytesError](err); ok \{
		httpWrite(w, http.StatusRequestEntityTooLarge, map[string]any\{\"protocolError\": err.Error()})
		return false
	}
	if err == nil \{
		err = json.Unmarshal(b, v)
	}
	if err == nil \{
		return true
	}
	// A broken rule of this package's types or of a callee's.
	if _, ok := errors.AsType[interface\{
		error
		RuleViolation()
	}](err); ok \{
		httpWrite(w, http.StatusBadRequest, map[string]any\{\"error\": {info.error}(\"invalidInput\")})
	} else \{
		httpWrite(w, http.StatusBadRequest, map[string]any\{\"protocolError\": err.Error()})
	}
	return false
}

func httpReply(w http.ResponseWriter, v any, err error) \{
	if err == nil \{
		httpWrite(w, http.StatusOK, map[string]any\{\"ok\": v})
		return
	}
	e, ok := errors.AsType[{info.error}](err)
	switch \{
	case ok && e == \"invalidInput\":
		httpWrite(w, http.StatusBadRequest, map[string]any\{\"error\": e})
	case ok:
		httpWrite(w, http.StatusUnprocessableEntity, map[string]any\{\"error\": e})
	default:
		httpWrite(w, http.StatusInternalServerError, map[string]any\{\"internalError\": err.Error()})
	}
}

func httpWrite(w http.ResponseWriter, status int, body any) \{
	w.Header().Set(\"Content-Type\", \"application/json\")
	w.WriteHeader(status)
	_ = json.MarshalWrite(w, body)
}
"
  -- A callee's package, when an argument has one of its types.
  let calleeImports := callees.filterMap fun c => if usesPkg out c.pkg then some c.path else none
  let argTys := info.ops.flatMap (·.args.map (·.ty))
  let jsontextImport := if argTys.any (·.hasSlice) then ["encoding/json/jsontext"] else []
  let mathImport := if argTys.any (·.usesBound) then ["math"] else []
  return header src pkg (["encoding/json/v2"] ++ jsontextImport ++ ["errors", "io"] ++ mathImport ++
    ["net/http"] ++ calleeImports) ++ out

/-- The arguments of `op` drawn in their raw form, as one body object. -/
def renderBody (info : ServiceInfo) (op : GoOp) : Except String (String × String) := do
  let mut code := ""
  let mut kvs := #[]
  for a in op.args do
    let v := testLocal a.lean
    code := code ++ s!"\t\t\t\t_, {v}Raw, _ := {← drawExpr info a.ty (goString a.lean.toString)}\n"
    kvs := kvs.push s!"{goString a.lean.toString}: {v}Raw"
  return (code, "map[string]any{" ++ ", ".intercalate kvs.toList ++ "}")

/-- The cases of `TestHTTP`, one per operation, to the end of the test: each
sends a drawn body, maybe broken (`lgs.Mutate`), to the model and the HTTP
layer. `values` is `CheckHTTP`'s; with `seen`, the ids the HTTP layer answers
are drawn from later. -/
def renderHTTPCases (info : ServiceInfo) (values seen : Bool) : Except String String := do
  let mut out := "\t\tactions := map[string]func(*rapid.T){\n"
  for op in info.ops do
    let tag := op.ctor.getString!
    let (code, body) ← renderBody info op
    let resp := match op.resp with
      | some r => r.render
      | none => "struct{}"
    -- A spec that allows more than one answer checks the HTTP layer's answer.
    let check := if values && info.checked
      then s!"lgs.CheckHTTPObserve[{resp}](t, m, {goString tag}, body, srv)"
      else s!"lgs.CheckHTTP[{resp}](t, m, {goString tag}, body, srv, {values})"
    out := out ++ s!"\t\t\t{goString tag}: func(t *rapid.T) \{\n" ++ code ++
      s!"\t\t\t\tbody := lgs.Mutate(t, {body})\n"
    if seen && op.resp.isSome then
      out := out ++ s!"\t\t\t\tif got, ok := {check}; ok \{\n\t\t\t\t\trefs.SeenIn(got)\n\t\t\t\t}\n"
    else
      out := out ++ s!"\t\t\t\t{check}\n"
    out := out ++ "\t\t\t},\n"
  return out ++ renderRun info ++ "\t})\n}\n"

/-- `TestHTTP` of a single service: the HTTP layer against the reference model,
answer for answer. -/
def renderHTTPTest (info : ServiceInfo) (src : Name) (pkg : String) (model : ModelExe) :
    Except String String := do
  let refTables := renderRefTables info
  let hasIds := !refTables.isEmpty
  let mut out := "// TestHTTP sends the same requests, some broken on purpose, to the HTTP layer\n" ++
    "// and to the reference model, and checks they answer alike.\n" ++
    "func TestHTTP(t *testing.T) {\n" ++
    s!"\tm := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.bin}, {goString model.exe}), specHash)\n" ++
    "\trapid.Check(t, func(t *rapid.T) {\n\t\ttc := lgs.NewCase(t)\n" ++
    (if hasIds then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, configRaw, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n" ++
      s!"\t\trefs.SeenCounts(m.Reset(t, configRaw))\n{syncClock info}\t\tsrv := NewHTTPHandler(newTestHandler(tc, config))\n"
  | none => out := out ++ s!"\t\trefs.SeenCounts(m.Reset(t, nil))\n{syncClock info}\t\tsrv := NewHTTPHandler(newTestHandler(tc))\n"
  out := out ++ (← renderHTTPCases info (values := true) (seen := answersFeedArgs info))
  -- The drawers and refTables are the spec test's (spec_gen_test.go, same package).
  return header src pkg ["testing", lgsPath, "pgregory.net/rapid"] ++ out

/-- `TestHTTP` of a caller: the reference model of the caller alone (its `send`
without the calls) cannot predict what a Handler that really calls answers, so
only what the request's decoding decides is compared. The callees are their
reference models, without faults. -/
def renderCallerHTTPTest (info : ServiceInfo) (src : Name) (pkg : String) (callees : List CalleeGen)
    (model : ModelExe) : Except String String := do
  let mut out := "// TestHTTP sends the same requests, some broken on purpose, to the HTTP layer\n" ++
    "// and to the reference model of this service alone, and checks they decode\n" ++
    "// them alike (malformed, invalidInput, or taken).\n" ++
    "func TestHTTP(t *testing.T) {\n"
  for c in callees do
    out := out ++ s!"\t{modelLocal c} := {c.pkg.pkg}test.Start(t)\n"
  out := out ++
    s!"\tm := lgs.StartModel(t, lgs.ModelPath({goString model.env}, {goString model.bin}, {goString model.exe}), systemSpecHash)\n" ++
    "\trapid.Check(t, func(t *rapid.T) {\n\t\ttc := lgs.NewCase(t)\n" ++
    (if !(renderRefTables info).isEmpty then "\t\trefs := lgs.NewRefs(refTables)\n" else "\t\trefs := lgs.NewRefs(nil)\n")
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
  let models := ", ".intercalate (callees.map modelLocal)
  match info.config with
  | some ty =>
    out := out ++ s!"\t\tconfig, configRaw, ok := {← drawExpr info ty "\"config\""}\n" ++
      "\t\tif !ok {\n\t\t\tt.Skip(\"the config breaks its rules\")\n\t\t}\n" ++
      s!"\t\trefs.SeenCounts(m.Reset(t, configRaw))\n{syncClock info}\t\tsrv := NewHTTPHandler(newTestHandler(tc, config, {models}))\n"
  | none => out := out ++ s!"\t\trefs.SeenCounts(m.Reset(t, nil))\n{syncClock info}\t\tsrv := NewHTTPHandler(newTestHandler(tc, {models}))\n"
  out := out ++ (← renderHTTPCases info (values := false) (seen := true))
  let calleeImports := callees.map fun c => s!"{c.pkg.path}/{c.pkg.pkg}test"
  -- A callee's package, when the test names one of its types.
  let typeImports := callees.filterMap fun c => if usesPkg out c.pkg.pkg then some c.pkg.path else none
  return header src pkg (["testing"] ++ calleeImports ++ typeImports ++
    [lgsPath, "pgregory.net/rapid"]) ++ out

end LeanGoSpec.Gen
