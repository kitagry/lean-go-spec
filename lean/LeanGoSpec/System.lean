import LeanGoSpec.Core

/-!
Composing a service with the services it calls (docs/reference.md, rules 6-9).

A calling service is declared once, as a `CallingService`: besides what a
`Service` has, it says which services it calls (`callees`, by their API), what
each user operation sends (`send`), how it takes each callee's replies and
timeouts (`links`), and what survives a restart. Its `Service` (the `step` the
tests drive) is made from `send`, so the two cannot disagree.

The models never call each other: `System.step` moves the requests and replies
through the network, where the faults happen. The service models know nothing
of the faults (compose's lesson).

One step of the whole system (`Event`) is a user operation, something the
network does to one message in flight (deliver it, in any order; lose it;
duplicate it), a timeout firing in the caller, or the caller restarting.
Messages are named by their call id and direction (rule 7), so the Go side can
name the same message later without counting positions.

The system's invariants are stated on `Obs`, which is collected from read
operations only, as `sources` says. The hole hunt collects it from the models
here, the Go test from the Handler and the callees' models: one declaration, so
the two cannot collect different things.

`System.toService` turns the whole system into a `Service` whose operations
are the events, so the hole hunt (`LeanGoSpec.Hunt`) runs on it unchanged.
-/

namespace LeanGoSpec

open Lean

/-- The API of a service without its model: what a caller is written against,
so a variant of the callee (a hole opened, say) fits the same caller. -/
structure Sig where
  Op : Type
  Resp : Op → Type
  Error : Type

def Service.sig (s : Service) : Sig := ⟨s.Op, s.Resp, s.Error⟩

/-- A request to one of the callees `gs`: the library makes the type, a caller
makes values with `Out.to`. -/
def Out : List Sig → Type
  | [] => Empty
  | g :: gs => g.Op ⊕ Out gs

namespace Out

def Resp : {gs : List Sig} → Out gs → Type
  | [], o => nomatch o
  | g :: _, .inl op => g.Resp op
  | _ :: _, .inr o => Resp o

def Error : {gs : List Sig} → Out gs → Type
  | [], o => nomatch o
  | g :: _, .inl _ => g.Error
  | _ :: _, .inr o => Error o

/-- Which callee a request goes to (its position). -/
def index : {gs : List Sig} → Out gs → Nat
  | [], o => nomatch o
  | _ :: _, .inl _ => 0
  | _ :: _, .inr o => index o + 1

end Out

/-- `To g gs`: `g` is one of the callees `gs`, and `To.to` makes a request to it. -/
class To (g : Sig) (gs : List Sig) where
  to : g.Op → Out gs

instance (priority := high) {g : Sig} {gs : List Sig} : To g (g :: gs) := ⟨Sum.inl⟩
instance {g h : Sig} {gs : List Sig} [To g gs] : To g (h :: gs) := ⟨fun op => Sum.inr (To.to op)⟩

/-- A request to the callee `s` (by its service: `Out.to Payment.service (.charge k a)`). -/
def Out.to (s : Service) {gs : List Sig} [To s.sig gs] (op : s.Op) : Out gs := To.to (g := s.sig) op

/-- How a caller with state `σ`, calling `all`, takes the replies of the callee `g` (rule 8). -/
structure Link (σ : Type) (all : List Sig) (g : Sig) where
  /-- A reply comes back, carrying the request it answers. -/
  onReply : σ → (op : g.Op) → Except g.Error (g.Resp op) → σ × List (Out all)
  /-- The caller stopped waiting for `op`. Resending is returning it again. -/
  onTimeout : σ → g.Op → σ × List (Out all) := fun s _ => (s, [])

/-- One `Link` per callee, in the order of the callees. -/
inductive Links (σ : Type) (all : List Sig) : List Sig → Type 1 where
  | nil : Links σ all []
  | cons {g : Sig} {gs : List Sig} (l : Link σ all g) (rest : Links σ all gs) : Links σ all (g :: gs)

namespace Links

def onReply {σ : Type} {all : List Sig} : {gs : List Sig} → Links σ all gs → σ → (o : Out gs) →
    Except o.Error o.Resp → σ × List (Out all)
  | _ :: _, .cons l _, s, .inl op, r => l.onReply s op r
  | _ :: _, .cons _ rest, s, .inr o, r => rest.onReply s o r

def onTimeout {σ : Type} {all : List Sig} : {gs : List Sig} → Links σ all gs → σ → Out gs →
    σ × List (Out all)
  | _ :: _, .cons l _, s, .inl op => l.onTimeout s op
  | _ :: _, .cons _ rest, s, .inr o => rest.onTimeout s o

end Links

/-- `Service.step` of a calling service: its `send` without the requests. -/
def dropSends {σ ο ε : Type} {ρ : ο → Type} {out : Type}
    (send : σ → (op : ο) → Except ε (σ × ρ op × List out)) :
    σ → (op : ο) → Except ε (σ × ρ op) :=
  fun s op => (send s op).map fun (s, r, _) => (s, r)

/-- A service that calls other services, declared once (rule 8). -/
structure CallingService where
  name : String
  Config : Type
  State : Type
  Op : Type
  Resp : Op → Type
  Error : Type
  init : Config → State
  /-- The APIs of the services it calls: `[Inventory.service.sig, Payment.service.sig]`. -/
  callees : List Sig
  /-- A user operation, and the requests to the callees it sends. -/
  send : State → (op : Op) → Except Error (State × Resp op × List (Out callees))
  links : Links State callees callees
  /-- What survives a restart (rule 6). Everything, by default. -/
  restart : State → State := id
  invariants : List (Inv State) := []
  tables : State → List (String × Nat) := by table_counts
  [configApi : Api Config]
  [opApi : Api Op]
  [errorApi : Api Error]
  respApi : (op : Op) → Api (Resp op) := by intro op; cases op <;> exact inferInstance

/-- The caller as a service: what its own tests and the reference model drive. -/
def CallingService.toService (c : CallingService) : Service :=
  let _ := c.configApi
  let _ := c.opApi
  let _ := c.errorApi
  { name := c.name, Config := c.Config, State := c.State, Op := c.Op, Resp := c.Resp,
    Error := c.Error, init := c.init, step := dropSends c.send, invariants := c.invariants,
    tables := c.tables, respApi := c.respApi }

/-- The services a caller calls, matching its `callees` by API. -/
inductive Callees : List Sig → Type 1 where
  | nil : Callees []
  | cons (s : Service) {gs : List Sig} (rest : Callees gs) : Callees (s.sig :: gs)

namespace Callees

def States : Callees gs → Type
  | .nil => Unit
  | .cons s rest => s.State × rest.States

def Configs : Callees gs → Type
  | .nil => Unit
  | .cons s rest => s.Config × rest.Configs

def init : (cs : Callees gs) → cs.Configs → cs.States
  | .nil, _ => ()
  | .cons s rest, c =>
    let c : s.Config × rest.Configs := c
    ((s.init c.1, rest.init c.2) : s.State × rest.States)

@[reducible] def configsApi : (cs : Callees gs) → Api cs.Configs
  | .nil => inferInstanceAs (Api Unit)
  | .cons s rest =>
    let _ := s.configApi
    let _ := rest.configsApi
    inferInstanceAs (Api (s.Config × rest.Configs))

/-- The callee `o` goes to answers it. -/
def step : (cs : Callees gs) → cs.States → (o : Out gs) → Except o.Error (cs.States × o.Resp)
  | .cons s rest, st, .inl op =>
    let st : s.State × rest.States := st
    (s.step st.1 op).map fun (a, r) => (((a, st.2) : s.State × rest.States), r)
  | .cons s rest, st, .inr o =>
    let st : s.State × rest.States := st
    (rest.step st.2 o).map fun (b, r) => (((st.1, b) : s.State × rest.States), r)

def tables : (cs : Callees gs) → cs.States → List (String × Nat)
  | .nil, _ => []
  | .cons s rest, st =>
    let st : s.State × rest.States := st
    s.tables st.1 ++ rest.tables st.2

def invariants : (cs : Callees gs) → List (Inv cs.States)
  | .nil => []
  | .cons s rest =>
    s.invariants.map (fun i => { i with holds := fun (st : s.State × rest.States) => i.holds st.1 }) ++
    rest.invariants.map (fun i => { i with holds := fun (st : s.State × rest.States) => i.holds st.2 })

end Callees

/-- Rule 9: only synchronous calls (a request and its reply) for now. A queue
with declared delivery properties is where asynchronous calls would go. -/
inductive Channel where
  | rpc

/-- Where one field of `Obs` comes from. Rule 4: from the read operations,
which is all a test can see. -/
inductive Source where
  /-- The caller's operation `op`, which takes no argument. -/
  | caller (op : String)
  /-- The caller's operation `op`, which takes one `Ref` named `arg`, on every
  row of the table it points at: the answers as a list. A row it rejects is an
  error, as in the Go test. -/
  | callerEach (op : String) (arg : String := "id")
  /-- The operation `op` of the callee named `callee`, which takes no argument. -/
  | callee (callee : String) (op : String)

/-- Run the read operation `op` on `s`: its answer, or the error it gave. -/
def Service.read (s : Service) (st : s.State) (op : s.Op) : Except String (s.Resp op) :=
  let _ := s.opApi
  let _ := s.errorApi
  match s.step st op with
  | .ok (_, r) => .ok r
  | .error e => .error s!"{s.name} {(Api.enc op).compress}: {(Api.enc e).compress}"

/-- Run `mk i` on every row `i` of `table` (`Service.tables` says how many there
are), as `Source.callerEach` does. A table `s` does not have is an error, not
an empty list: the Go test would still read the ids it has seen. -/
def Service.readEach (s : Service) (st : s.State) (table : String) (mk : Nat → s.Op) (β : Type)
    (cast : (i : Nat) → s.Resp (mk i) → β) : Except String (List β) :=
  match (s.tables st).lookup table with
  | none => .error s!"{s.name} has no table {table}"
  | some n => (List.range n).mapM fun i => (s.read st (mk i)).map (cast i)

/-- How the hole hunt reads `Obs` from the states: a function `derive_observer`
makes from the sources. A structure, not a plain function type, so that the
type depends on `sources`: `{ sys with sources := ... }` would otherwise keep
the old observer silently; as a structure it is a type error. -/
structure Observer (c : CallingService) (cs : Callees c.callees) (Obs : Type)
    (_sources : List (String × Source)) where
  run : c.State → cs.States → Except String Obs

section Observer

open Lean Meta Elab Tactic

private def obsStr (e : Expr) : MetaM String := do
  match ← whnfD e with
  | .lit (.strVal s) => return s
  | e => throwError "derive_observer: expected a string literal, got {e}"

private partial def obsList (e : Expr) : MetaM (List Expr) := do
  match (← whnfD e).getAppFnArgs with
  | (``List.cons, #[_, x, xs]) => return x :: (← obsList xs)
  | (``List.nil, _) => return []
  | _ => throwError "derive_observer: not a list literal: {e}"

/-- Each callee of a `Callees` value, with the list of the ones after it. -/
private partial def obsCallees (e : Expr) : MetaM (List (Expr × Expr)) := do
  match (← whnfD e).getAppFnArgs with
  | (``Callees.cons, #[s, _, rest]) => return (s, rest) :: (← obsCallees rest)
  | (``Callees.nil, _) => return []
  | _ => throwError "derive_observer: not a list of callees: {e}"

/-- The operation `op` of the service `svc`, and the types of its arguments. -/
private def obsCtor (svc : Expr) (op : String) : MetaM (Name × Array (Name × Expr)) := do
  let opTy ← whnfD (mkApp (mkConst ``Service.Op) svc)
  let .const opName _ := opTy.getAppFn
    | throwError "derive_observer: the operations of {svc} are not an inductive"
  let some (.ctorInfo c) := (← getEnv).find? (opName ++ Name.mkSimple op)
    | throwError "derive_observer: {opName} has no operation {op}"
  let args ← forallTelescopeReducing c.type fun xs _ =>
    xs.mapM fun x => do return ((← x.fvarId!.getDecl).userName, ← inferType x)
  return (c.name, args)

/-- `derive_observer` proves `Observer c cs Obs sources`: it reads each field of
`Obs` with the read operation its source names, called on the states directly
(no JSON), so the hole hunt reads what the Go test reads without paying for an
encode and decode on every step. A source that names an operation or a callee
that does not exist is an error here, when the system is declared. -/
elab "derive_observer" : tactic => withMainContext do
  let goal ← getMainGoal
  let goalTy ← instantiateMVars (← goal.getType)
  let (``Observer, #[c, cs, obs, srcs]) := goalTy.getAppFnArgs
    | throwError "derive_observer: expected an Observer, got {goalTy}"
  let callerSvc := mkApp (mkConst ``CallingService.toService) c
  let callees ← obsCallees cs
  let sources ← (← obsList srcs).mapM fun p => do
    let (``Prod.mk, #[_, _, f, src]) := (← whnfD p).getAppFnArgs
      | throwError "derive_observer: not a pair: {p}"
    return (← obsStr f, ← whnfD src)
  let obsTy ← whnfD obs
  let .const obsName _ := obsTy | throwError "derive_observer: Obs is not a structure: {obsTy}"
  unless isStructure (← getEnv) obsName do throwError "derive_observer: Obs is not a structure"
  let obsCtorName := (getStructureCtor (← getEnv) obsName).name
  let fields ← forallTelescopeReducing (← inferType (mkConst obsCtorName)) fun xs _ =>
    xs.mapM fun x => do return ((← x.fvarId!.getDecl).userName.toString, ← inferType x)
  for (f, _) in sources do
    unless fields.any (·.1 == f) do throwError "derive_observer: Obs has no field {f}"
    -- The Go test fills a field once per source, so a second one would disagree.
    if (sources.filter (·.1 == f)).length > 1 then
      throwError "derive_observer: more than one source for the field {f} of Obs"
  let callerState ← mkAppM ``CallingService.State #[c]
  let calleeStates ← mkAppM ``Callees.States #[cs]
  let value ← withLocalDeclD `a callerState fun a => withLocalDeclD `b calleeStates fun b => do
    -- The state of each callee: `b.1`, `b.2.1`, ...
    let mut states : Array (Expr × Expr) := #[]
    let mut x := b
    for (s, rest) in callees do
      let sTy ← mkAppM ``Service.State #[s]
      let restTy ← mkAppM ``Callees.States #[rest]
      states := states.push (s, ← mkAppOptM ``Prod.fst #[sTy, restTy, x])
      x ← mkAppOptM ``Prod.snd #[sTy, restTy, x]
    let reads ← fields.mapM fun (f, fTy) => do
      let some (_, src) := sources.find? (·.1 == f)
        | throwError "derive_observer: no source for the field {f} of Obs"
      match src.getAppFnArgs with
      | (``Source.caller, #[op]) =>
        let (ctor, args) ← obsCtor callerSvc (← obsStr op)
        unless args.isEmpty do throwError "derive_observer: the caller's {ctor} takes arguments"
        mkAppM ``Service.read #[callerSvc, a, mkConst ctor]
      | (``Source.callerEach, #[op, arg]) =>
        let (ctor, args) ← obsCtor callerSvc (← obsStr op)
        let arg ← obsStr arg
        let #[(argName, argTy)] := args
          | throwError "derive_observer: {ctor} must take exactly one argument, a Ref"
        unless argName.toString == arg do
          throwError "derive_observer: {ctor} takes {argName}, not {arg} as the source says"
        let (``Ref, #[row]) := argTy.getAppFnArgs
          | throwError "derive_observer: {ctor} does not take a Ref"
        let some table := row.getAppFn.constName? | throwError "derive_observer: {argTy}"
        let (``List, #[β]) := (← whnfD fTy).getAppFnArgs
          | throwError "derive_observer: the field {f} of Obs is not a list"
        let mk ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          mkLambdaFVars #[i] (mkApp (mkConst ctor) (mkApp2 (mkConst ``Ref.mk) row i))
        let cast ← withLocalDeclD `i (mkConst ``Nat) fun i => do
          let respTy ← mkAppM ``Service.Resp #[callerSvc, mkApp mk i |>.headBeta]
          withLocalDeclD `r respTy fun r => mkLambdaFVars #[i, r] r
        mkAppOptM ``Service.readEach
          #[callerSvc, a, mkStrLit table.toString, mk, β, cast]
      | (``Source.callee, #[name, op]) =>
        let name ← obsStr name
        let some (s, st) ← states.findM? fun (s, _) => do
            return (← obsStr (mkApp (mkConst ``Service.name) s)) == name
          | throwError "derive_observer: no callee named {name}"
        let (ctor, args) ← obsCtor s (← obsStr op)
        unless args.isEmpty do throwError "derive_observer: {name}'s {ctor} takes arguments"
        mkAppM ``Service.read #[s, st, mkConst ctor]
      | _ => throwError "derive_observer: not a Source: {src}"
    -- do let f₁ ← read₁; ...; return ⟨f₁, ...⟩
    let rec bindAll (i : Nat) (vals : Array Expr) : MetaM Expr := do
      if h : i < fields.size then
        let (f, fTy) := fields[i]
        withLocalDeclD (Name.mkSimple f) fTy fun v => do
          let k ← mkLambdaFVars #[v] (← bindAll (i + 1) (vals.push v))
          mkAppOptM ``Except.bind #[mkConst ``String, fTy, obsTy, reads[i]!, k]
      else
        mkAppOptM ``Except.pure #[mkConst ``String, obsTy, mkAppN (mkConst obsCtorName) vals]
    mkAppOptM ``Observer.mk #[c, cs, obs, srcs, ← mkLambdaFVars #[a, b] (← bindAll 0 #[])]
  unless ← isDefEq (← inferType value) goalTy do
    throwError "derive_observer: made {← inferType value}, expected {goalTy}"
  goal.assign value

end Observer

/-- A caller, the services it calls, and the invariants of them together,
stated on what tests can observe (`Obs`). -/
structure System where
  name : String
  caller : CallingService
  callees : Callees caller.callees
  channel : Channel := .rpc
  Obs : Type
  /-- For each field of `Obs`, the read operation it comes from. -/
  sources : List (String × Source)
  /-- How the hole hunt reads `Obs`: made from `sources` when the system is
  declared. `{ sys with sources := ... }` does not remake it (a type error);
  declare the system again instead. -/
  observe : Observer caller callees Obs sources := by derive_observer
  invariants : List (Inv Obs) := []
  [obsApi : Api Obs]

namespace System

inductive Dir where
  | req
  | resp
  deriving DecidableEq, Repr

structure Msg (sys : System) where
  call : Nat
  op : Out sys.caller.callees
  /-- `none` for the request, the callee's answer for the reply. -/
  reply : Option (Except op.Error op.Resp)

def Msg.dir (m : Msg sys) : Dir := if m.reply.isSome then .resp else .req

structure World (sys : System) where
  caller : sys.caller.State
  callees : sys.callees.States
  net : List (Msg sys)
  nextCall : Nat
  /-- Calls the caller still waits for: a timeout can fire for them. -/
  waiting : List (Nat × Out sys.caller.callees)
  /-- `Obs` of this world, made once per step by `toService` (every system
  invariant reads it). -/
  obs : Except String sys.Obs := .error "not observed yet"

inductive Event (sys : System) where
  | user (op : sys.caller.Op)
  /-- Deliver a message in flight. Any one may go first: reordering. -/
  | deliver (call : Nat) (dir : Dir)
  /-- Lose a message: a request lost before it is applied, or a reply lost after. -/
  | drop (call : Nat) (dir : Dir)
  /-- The network delivers a message twice. -/
  | dup (call : Nat) (dir : Dir)
  /-- The caller stops waiting for a call. -/
  | timeout (call : Nat)
  /-- The caller's process restarts. Only what `restart` keeps survives. -/
  | restart

abbrev Config (sys : System) : Type := sys.caller.Config × sys.callees.Configs

def init (sys : System) (c : sys.Config) : World sys :=
  { caller := sys.caller.init c.1, callees := sys.callees.init c.2, net := [], nextCall := 0, waiting := [] }

def sendAll (w : World sys) (outs : List (Out sys.caller.callees)) : World sys :=
  outs.foldl (init := w) fun w op =>
    { w with net := w.net ++ [⟨w.nextCall, op, none⟩], nextCall := w.nextCall + 1,
             waiting := w.waiting ++ [(w.nextCall, op)] }

def findMsg (w : World sys) (call : Nat) (dir : Dir) : Option (Nat × Msg sys) :=
  (w.net.zipIdx.find? fun (m, _) => m.call == call && m.dir == dir).map fun (m, i) => (i, m)

def removeAt (xs : List α) (i : Nat) : List α := xs.take i ++ xs.drop (i + 1)

def deliver (w : World sys) (call : Nat) (dir : Dir) : World sys :=
  match findMsg w call dir with
  | none => w
  | some (i, m) =>
    let w := { w with net := removeAt w.net i }
    match m.reply with
    | none =>
      let (b, r) := match sys.callees.step w.callees m.op with
        | .ok (b, r) => (b, Except.ok r)
        | .error e => (w.callees, .error e)
      { w with callees := b, net := w.net ++ [⟨m.call, m.op, some r⟩] }
    | some r =>
      let (a, outs) := sys.caller.links.onReply w.caller m.op r
      sendAll { w with caller := a, waiting := w.waiting.filter (·.1 != call) } outs

/-- Events always succeed; one that names nothing does nothing. -/
def step (w : World sys) : Event sys → World sys
  | .user op =>
    match sys.caller.send w.caller op with
    | .ok (a, _, outs) => sendAll { w with caller := a } outs
    | .error _ => w
  | .deliver c d => deliver w c d
  | .drop c d =>
    match findMsg w c d with
    | some (i, _) => { w with net := removeAt w.net i }
    | none => w
  | .dup c d =>
    match findMsg w c d with
    | some (_, m) => { w with net := w.net ++ [m] }
    | none => w
  | .timeout c =>
    match w.waiting.find? (·.1 == c) with
    | some (_, op) =>
      let (a, outs) := sys.caller.links.onTimeout w.caller op
      sendAll { w with caller := a, waiting := w.waiting.filter (·.1 != c) } outs
    | none => w
  | .restart => { w with caller := sys.caller.restart w.caller, waiting := [] }

/-- `w` with its `Obs`. -/
def observed (w : World sys) : World sys := { w with obs := sys.observe.run w.caller w.callees }

/-- Each side's own invariants and the system's, on one world (`observed`). An
`Obs` the sources cannot make breaks a pseudo-invariant, so a wrong `sources`
shows. -/
def allInvariants (sys : System) : List (Inv (World sys)) :=
  sys.caller.invariants.map (fun i => { i with holds := fun w => i.holds w.caller }) ++
  sys.callees.invariants.map (fun i => { i with holds := fun w => i.holds w.callees }) ++
  [⟨"sources", fun w => w.obs.isOk, false⟩] ++
  sys.invariants.map (fun i => { i with holds := fun w => match w.obs with
    | .ok o => i.holds o
    | .error _ => true })

instance : Api Dir where
  enc | .req => "req" | .resp => "resp"
  dec
    | .str "req" => .ok .req
    | .str "resp" => .ok .resp
    | j => .error (.shape s!"not a direction: {j.compress}")

/-- Events are printed (counterexamples); the hunt never decodes them. -/
instance (sys : System) : Api (Event sys) where
  enc
    | .user op =>
      let _ := sys.caller.opApi
      Api.enc op
    | .deliver c d => Json.mkObj [(tagKey, "deliver"), ("call", toJson c), ("dir", Api.enc d)]
    | .drop c d => Json.mkObj [(tagKey, "drop"), ("call", toJson c), ("dir", Api.enc d)]
    | .dup c d => Json.mkObj [(tagKey, "dup"), ("call", toJson c), ("dir", Api.enc d)]
    | .timeout c => Json.mkObj [(tagKey, "timeout"), ("call", toJson c)]
    | .restart => Json.mkObj [(tagKey, "restart")]
  dec _ := .error (.shape "events are not decoded")

/-- The whole system as one service whose operations are the events. -/
def toService (sys : System) : Service :=
  let _ := sys.caller.configApi
  let _ := sys.callees.configsApi
  { name := sys.name
    Config := sys.Config
    State := World sys
    Op := Event sys
    Resp := fun _ => Unit
    Error := Unit
    init := fun c => observed (sys.init c)
    step := fun w e => .ok (observed (step w e), ())
    invariants := sys.allInvariants
    tables := fun w => sys.caller.tables w.caller ++ sys.callees.tables w.callees
    respApi := fun _ => inferInstance }

end System

end LeanGoSpec
