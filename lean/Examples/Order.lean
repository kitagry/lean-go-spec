import Examples.Inventory
import Examples.Payment

/-!
The order service of phase 2: it calls two services, the stock service (to
hold the order's lines) and the payment service (to charge its amount).

`place` sends both requests at once (a saga). Each one is a leg of the order:

  pending --(ok)--> done --(undo sent)--> undoing --(ok)--> undone
     \--(error)--> rejected

When both legs are done the order is `confirmed`. When one is rejected, the
order waits for the other and undoes it if it went through (`compensating`),
then `failed`. `cancel` undoes both legs of a confirmed order (`cancelling`,
then `cancelled`). A leg whose outcome is unknown is resent with the same key
when its call times out, or by `resume`.
-/

namespace Examples.Order

open LeanGoSpec

inductive Leg where
  | pending
  | done
  | rejected
  | undoing
  | undone
  deriving Api, DecidableEq

inductive Status where
  | placing
  | confirmed
  | compensating
  | failed
  | cancelling
  | cancelled
  deriving Api, DecidableEq

structure Order where
  lines : List Inventory.Line
  amount : Payment.Amount
  status : Status
  stock : Leg
  pay : Leg

structure State where
  orders : Table Order

inductive ApiError where
  | invalidInput
  | notFound
  | invalidTransition
  deriving Api

structure OrderView where
  id : Ref Order
  lines : List Inventory.Line
  amount : Payment.Amount
  status : Status
  stock : Leg
  pay : Leg
  deriving Api

inductive Op where
  /-- Hold the lines and charge the amount. -/
  | place (lines : List Inventory.Line) (amount : Payment.Amount)
  /-- Undo both legs of a confirmed order. -/
  | cancel (id : Ref Order)
  /-- Resend the calls whose outcome is not known yet. -/
  | resume (id : Ref Order)
  | get (id : Ref Order)
  | list
  deriving Api

abbrev Op.Resp : Op → Type
  | .place .. => Ref Order
  | .get _ => OrderView
  | .list => List OrderView
  | _ => Unit

/-- It calls the stock service and the payment service. -/
abbrev Callees : List Sig := [Inventory.service.sig, Payment.service.sig]

def toStock (op : Inventory.Op) : Out Callees := Out.to Inventory.service op
def toPay (op : Payment.Op) : Out Callees := Out.to Payment.service op

/-- The keys of an order's calls. One per order: a resend reuses it. -/
def holdKey (id : Ref Order) : Inventory.HoldKey := ⟨id.idx, 0⟩
def payKey (id : Ref Order) : Payment.Key := ⟨id.idx, 0⟩

def find (s : State) (id : Ref Order) : Except ApiError Order :=
  (s.orders.find id).orThrow .notFound

def update (s : State) (id : Ref Order) (o : Order) : State :=
  { s with orders := s.orders.set id o }

def view (id : Ref Order) (o : Order) : OrderView := ⟨id, o.lines, o.amount, o.status, o.stock, o.pay⟩

/-- The planted holes on the order side. `{}` is the fixed spec. -/
structure Holes where
  /-- H1: when the stock is rejected the order fails at once, without waiting
  for the charge (or refunding it). -/
  h1 : Bool := false
  /-- H3: a charge that times out is taken as rejected. It may have been applied
  and only its reply lost. -/
  h3 : Bool := false

/-- Send the undo of every leg that went through. -/
def undo (id : Ref Order) (o : Order) : Order × List (Out Callees) :=
  let (stock, s) := if o.stock = .done then (Leg.undoing, [toStock (.release (holdKey id))]) else (o.stock, [])
  let (pay, p) := if o.pay = .done then (Leg.undoing, [toPay (.refund (payKey id))]) else (o.pay, [])
  ({ o with stock, pay }, s ++ p)

/-- Move the order on once its legs say so. -/
def settle (h : Holes) (id : Ref Order) (o : Order) : Order × List (Out Callees) :=
  match o.status with
  | .placing =>
    if o.stock = .done && o.pay = .done then ({ o with status := .confirmed }, [])
    else if h.h1 && o.stock = .rejected then ({ o with status := .failed }, [])
    else if o.stock = .rejected || o.pay = .rejected then
      if o.stock = .pending || o.pay = .pending then (o, [])
      else
        let (o, outs) := undo id o
        ({ o with status := if outs.isEmpty then .failed else .compensating }, outs)
    else (o, [])
  | .compensating | .cancelling =>
    if o.stock = .undoing || o.pay = .undoing then (o, [])
    else ({ o with status := if o.status = .compensating then .failed else .cancelled }, [])
  | _ => (o, [])

/-- The calls of an order whose outcome is not known yet, to send again. -/
def unknown (id : Ref Order) (o : Order) : List (Out Callees) :=
  (match o.stock with
    | .pending => [toStock (.reserve (holdKey id) o.lines)]
    | .undoing => [toStock (.release (holdKey id))]
    | _ => []) ++
  (match o.pay with
    | .pending => [toPay (.charge (payKey id) o.amount)]
    | .undoing => [toPay (.refund (payKey id))]
    | _ => [])

def send (s : State) : (op : Op) →
    Except ApiError (State × op.Resp × List (Out Callees))
  | .place lines amount =>
    let (t, id) := s.orders.insert ⟨lines, amount, .placing, .pending, .pending⟩
    return ({ s with orders := t }, id,
      [toStock (.reserve (holdKey id) lines), toPay (.charge (payKey id) amount)])
  | .cancel id => do
    let o ← find s id
    match o.status with
    | .confirmed =>
      let (o, outs) := undo id o
      return (update s id { o with status := .cancelling }, (), outs)
    | _ => throw .invalidTransition
  | .resume id => do
    let o ← find s id
    return (s, (), unknown id o)
  | .get id => do
    let o ← find s id
    return (s, view id o, [])
  | .list => return (s, s.orders.rows.zipIdx.map fun (o, i) => view ⟨i⟩ o, [])

/-- Apply `f` to the order `idx` and settle it. A reply for an order that does
not exist is ignored. -/
def onOrder (h : Holes) (s : State) (idx : Nat) (f : Order → Order) : State × List (Out Callees) :=
  match s.orders.find ⟨idx⟩ with
  | some o =>
    let (o, outs) := settle h ⟨idx⟩ (f o)
    (update s ⟨idx⟩ o, outs)
  | none => (s, [])

/-- Set a leg that is `fr` to `to`; a reply for a leg that moved on is stale. -/
def move (leg : Leg) (fr to : Leg) : Leg := if leg = fr then to else leg

def onStock (h : Holes) (s : State) : (op : Inventory.Op) →
    Except Inventory.ApiError op.Resp → State × List (Out Callees)
  | .reserve k _, .ok .held => onOrder h s k.order fun o => { o with stock := move o.stock .pending .done }
  | .reserve k _, _ => onOrder h s k.order fun o => { o with stock := move o.stock .pending .rejected }
  | .release k, .ok _ => onOrder h s k.order fun o => { o with stock := move o.stock .undoing .undone }
  | _, _ => (s, [])

def onPay (h : Holes) (s : State) : (op : Payment.Op) →
    Except Payment.ApiError op.Resp → State × List (Out Callees)
  | .charge k _, .ok _ => onOrder h s k.res fun o => { o with pay := move o.pay .pending .done }
  | .charge k _, .error _ => onOrder h s k.res fun o => { o with pay := move o.pay .pending .rejected }
  | .refund k, .ok _ => onOrder h s k.res fun o => { o with pay := move o.pay .undoing .undone }
  | _, _ => (s, [])

/-- A call timed out: send it again while its leg still waits for it. -/
def onStockTimeout (s : State) : Inventory.Op → State × List (Out Callees)
  | .reserve k ls =>
    match s.orders.find ⟨k.order⟩ with
    | some o => (s, if o.stock = .pending then [toStock (.reserve k ls)] else [])
    | none => (s, [])
  | .release k =>
    match s.orders.find ⟨k.order⟩ with
    | some o => (s, if o.stock = .undoing then [toStock (.release k)] else [])
    | none => (s, [])
  | _ => (s, [])

def onPayTimeout (h : Holes) (s : State) : Payment.Op → State × List (Out Callees)
  | .charge k a =>
    match s.orders.find ⟨k.res⟩ with
    | some o =>
      if o.pay = .pending then
        if h.h3 then onOrder h s k.res fun o => { o with pay := .rejected }
        else (s, [toPay (.charge k a)])
      else (s, [])
    | none => (s, [])
  | .refund k =>
    match s.orders.find ⟨k.res⟩ with
    | some o => (s, if o.pay = .undoing then [toPay (.refund k)] else [])
    | none => (s, [])
  | _ => (s, [])

def withHoles (h : Holes) : CallingService where
  name := "order"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  callees := Callees
  send := send
  links := .cons ⟨onStock h, onStockTimeout⟩ (.cons ⟨onPay h, onPayTimeout h⟩ .nil)

def service : CallingService := withHoles {}

end Examples.Order
