import LeanGoSpec.Core

/-!
Composing a service with the service it calls (docs/dsl.md rules 6-9).

A calling service writes, besides its `Service`, how it talks to the callee:
`send` (a user operation and the requests it sends), `onReply`, `onTimeout`
and `restart`. The models never call each other: `System.step` moves the
requests and replies through the network, where the faults happen. The service
models know nothing of the faults (compose's lesson).

One step of the whole system (`Event`) is a user operation, something the
network does to one message in flight (deliver it, in any order; lose it;
duplicate it), a timeout firing in the caller, or the caller restarting.
Messages are named by their call id and direction (rule 7), so the Go side can
name the same message later without counting positions.

`System.toService` turns the whole system into a `Service` whose operations
are the events, so the hole hunt (`LeanGoSpec.Hunt`) runs on it unchanged.
-/

namespace LeanGoSpec

open Lean

/-- How `svc` calls a service with operations `Out` (rule 8). Indexed by the
callee's API types rather than the callee, so the same `Calls` works with a
variant of the callee (one with a hole opened, say). -/
structure Calls (svc : Service) (Out : Type) (OutResp : Out → Type) (OutError : Type) where
  /-- A user operation, and the requests to the callee it sends. -/
  send : svc.State → (op : svc.Op) → Except svc.Error (svc.State × svc.Resp op × List Out)
  /-- A reply comes back, carrying the request it answers. -/
  onReply : svc.State → (out : Out) → Except OutError (OutResp out) → svc.State × List Out
  /-- The caller stopped waiting for `out`. Resending is returning it again. -/
  onTimeout : svc.State → Out → svc.State × List Out := fun s _ => (s, [])
  /-- What survives a restart (rule 6). Everything, by default. -/
  restart : svc.State → svc.State := id

/-- `Service.step` of a calling service: its `send` without the requests. -/
def dropSends {σ ο ε : Type} {ρ : ο → Type} {out : Type}
    (send : σ → (op : ο) → Except ε (σ × ρ op × List out)) :
    σ → (op : ο) → Except ε (σ × ρ op) :=
  fun s op => (send s op).map fun (s, r, _) => (s, r)

/-- Rule 9: only synchronous calls (a request and its reply) for now. A queue
with declared delivery properties is where asynchronous calls would go. -/
inductive Channel where
  | rpc

/-- How the Go test of the caller collects one field of `Obs`. Rule 4: through
the read operations, which is all a test can see. -/
inductive Source where
  /-- Call the caller's operation `op` (it takes one `Ref`) on every id the test
  has seen, and collect the answers. -/
  | callerEach (op : String)
  /-- Call the callee's operation `op` (it takes no argument) once, on the
  callee's reference model. -/
  | callee (op : String)

/-- A caller, the callee it calls, and the invariants of the two together,
stated on what both sides let tests observe (`Obs`). -/
structure System where
  name : String
  caller : Service
  callee : Service
  calls : Calls caller callee.Op callee.Resp callee.Error
  channel : Channel := .rpc
  Obs : Type
  observe : caller.State → callee.State → Obs
  invariants : List (Inv Obs) := []
  /-- For each field of `Obs`, how the Go test collects it. They must agree with
  `observe`, which is how the hole hunt collects it. -/
  sources : List (String × Source) := []
  [obsApi : Api Obs]

namespace System

inductive Dir where
  | req
  | resp
  deriving DecidableEq, Repr

structure Msg (sys : System) where
  call : Nat
  op : sys.callee.Op
  /-- `none` for the request, the callee's answer for the reply. -/
  reply : Option (Except sys.callee.Error (sys.callee.Resp op))

def Msg.dir (m : Msg sys) : Dir := if m.reply.isSome then .resp else .req

structure World (sys : System) where
  caller : sys.caller.State
  callee : sys.callee.State
  net : List (Msg sys)
  nextCall : Nat
  /-- Calls the caller still waits for: a timeout can fire for them. -/
  waiting : List (Nat × sys.callee.Op)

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

def init (sys : System) (c : sys.caller.Config × sys.callee.Config) : World sys :=
  ⟨sys.caller.init c.1, sys.callee.init c.2, [], 0, []⟩

def sendAll (w : World sys) (outs : List sys.callee.Op) : World sys :=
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
      let (b, r) := match sys.callee.step w.callee m.op with
        | .ok (b, r) => (b, Except.ok r)
        | .error e => (w.callee, .error e)
      { w with callee := b, net := w.net ++ [⟨m.call, m.op, some r⟩] }
    | some r =>
      let (a, outs) := sys.calls.onReply w.caller m.op r
      sendAll { w with caller := a, waiting := w.waiting.filter (·.1 != call) } outs

/-- Events always succeed; one that names nothing does nothing. -/
def step (w : World sys) : Event sys → World sys
  | .user op =>
    match sys.calls.send w.caller op with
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
      let (a, outs) := sys.calls.onTimeout w.caller op
      sendAll { w with caller := a, waiting := w.waiting.filter (·.1 != c) } outs
    | none => w
  | .restart => { w with caller := sys.calls.restart w.caller, waiting := [] }

/-- Each side's own invariants and the system's, on one world. -/
def allInvariants (sys : System) : List (Inv (World sys)) :=
  sys.caller.invariants.map (fun i => ⟨i.name, fun w => i.holds w.caller⟩) ++
  sys.callee.invariants.map (fun i => ⟨i.name, fun w => i.holds w.callee⟩) ++
  sys.invariants.map (fun i => ⟨i.name, fun w => i.holds (sys.observe w.caller w.callee)⟩)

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

instance [Api α] [Api β] : Api (α × β) where
  enc p := .arr #[Api.enc p.1, Api.enc p.2]
  dec j := do
    let arr ← liftShape j.getArr?
    match arr.toList with
    | [a, b] => return (← Api.dec a, ← Api.dec b)
    | _ => .error (.shape "expected a pair")

/-- The whole system as one service whose operations are the events. -/
def toService (sys : System) : Service :=
  let _ := sys.caller.configApi
  let _ := sys.callee.configApi
  { name := sys.name
    Config := sys.caller.Config × sys.callee.Config
    State := World sys
    Op := Event sys
    Resp := fun _ => Unit
    Error := Unit
    init := sys.init
    step := fun w e => .ok (step w e, ())
    invariants := sys.allInvariants
    respApi := fun _ => inferInstance }

end System

end LeanGoSpec
