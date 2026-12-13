import LeanGoSpecTest.Shelf

/-!
A system for the library's own checks: a caller (`Buyer`) that calls two
services, a shelf whose rows the config makes, and a bank. A buy picks from a
row and charges at once. The bank's hole (`Holes.dupCharge`) charges a key again
when a request is delivered twice.
-/

namespace Mall

open LeanGoSpec

namespace Bank

structure Key where
  n : Nat
  deriving Api, DecidableEq

structure Entry where
  key : Key
  deriving Api

structure State where
  entries : Table Entry

inductive Err where
  | invalidInput
  deriving Api

inductive Op where
  | charge (key : Key)
  | ledger
  deriving Api

abbrev Op.Resp : Op → Type
  | .charge _ => Unit
  | .ledger => List Entry

def step (dupCharge : Bool) (s : State) : (op : Op) → Except Err (State × op.Resp)
  | .charge k =>
    if s.entries.rows.any (·.key = k) && !dupCharge then return (s, ())
    else return (⟨(s.entries.insert ⟨k⟩).1⟩, ())
  | .ledger => return (s, s.entries.rows)

def withHoles (dupCharge : Bool) : Service where
  name := "bank"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  step := step dupCharge

def service : Service := withHoles false

end Bank

namespace Buyer

inductive Status where
  | buying
  | done
  deriving Api, DecidableEq

structure Buy where
  row : Ref Shelf.Row
  status : Status

structure State where
  buys : Table Buy

inductive Err where
  | invalidInput
  | notFound
  deriving Api

structure BuyView where
  id : Ref Buy
  row : Ref Shelf.Row
  status : Status
  deriving Api

inductive Op where
  | buy (row : Ref Shelf.Row)
  | get (id : Ref Buy)
  | list
  deriving Api

abbrev Op.Resp : Op → Type
  | .buy _ => Ref Buy
  | .get _ => BuyView
  | .list => List BuyView

abbrev Callees : List Sig := [Shelf.service.sig, Bank.service.sig]

def send (s : State) : (op : Op) → Except Err (State × op.Resp × List (Out Callees))
  | .buy r =>
    let (t, id) := s.buys.insert ⟨r, .buying⟩
    return (⟨t⟩, id, [Out.to Shelf.service (.pick ⟨id.idx⟩ r), Out.to Bank.service (.charge ⟨id.idx⟩)])
  | .get id => do
    let b ← (s.buys.find id).orThrow .notFound
    return (s, ⟨id, b.row, b.status⟩, [])
  | .list => return (s, s.buys.rows.zipIdx.map (fun (b, i) => ⟨⟨i⟩, b.row, b.status⟩), [])

def onShelf (s : State) : (op : Shelf.Op) → Except Shelf.Err op.Resp → State × List (Out Callees)
  | .pick k _, .ok _ =>
    match s.buys.find ⟨k.n⟩ with
    | some b => (⟨s.buys.set ⟨k.n⟩ { b with status := .done }⟩, [])
    | none => (s, [])
  | _, _ => (s, [])

def service : CallingService where
  name := "buyer"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := Err
  callees := Callees
  send := send
  links := .cons ⟨onShelf, fun s _ => (s, [])⟩ (.cons ⟨fun s _ _ => (s, []), fun s _ => (s, [])⟩ .nil)

end Buyer

structure Obs where
  buys : List Buyer.BuyView
  ledger : List Bank.Entry
  deriving Api

/-- M1: one charge per buy. -/
def oneCharge (o : Obs) : Bool :=
  o.buys.all fun v => (o.ledger.filter (·.key.n == v.id.idx)).length ≤ 1

structure Holes where
  dupCharge : Bool := false

def system (h : Holes) : System where
  name := "mall"
  caller := Buyer.service
  callees := .cons Shelf.service (.cons (Bank.withHoles h.dupCharge) .nil)
  Obs := Obs
  sources := [("buys", .caller "list"), ("ledger", .callee "bank" "ledger")]
  invariants := [inv "M1 oneCharge" oneCharge]

@[api_system] def mall : System := system {}

end Mall
