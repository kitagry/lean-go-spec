import LeanGoSpec

/-!
The stock service of phase 2: an order holds stock for its lines, and gives
the hold back when the order fails or is cancelled.

The items exist from the start: the config lists the stock of each, and item
`i` is the `i`-th of the list. `reserve key lines` holds the stock of all the
lines at once or none of them, once per key: a second reserve with the same key
answers the first outcome instead of holding again. `release key` gives a hold
back. A release that arrives before its reserve (reordered or delayed delivery)
voids the key, so the late reserve holds nothing.

The holds are a ledger (rule 5): a hold is never removed, it changes status.
-/

namespace Examples.Inventory

open LeanGoSpec

def maxStock : Nat := 5
def maxQty : Nat := 3

/-- The stock an item starts with. -/
structure Stock where
  val : Nat
  h : val ≤ maxStock
  deriving Api

/-- How many of an item a line takes. -/
structure Qty where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxQty
  deriving Api

/-- An item in the state: the stock it started with and what is left. -/
structure Item where
  initial : Nat
  left : Nat

/-- One line of an order: an item and how many. -/
structure Line where
  sku : Ref Item
  qty : Qty
  deriving Api

/-- The idempotency key. The caller picks it: `order` is the caller's entity and
`attempt` separates holds the caller deliberately wants to be different. -/
structure HoldKey where
  order : Nat
  attempt : Nat
  deriving Api, DecidableEq

inductive HoldStatus where
  | held
  | released
  /-- Not enough stock: nothing was held, and a retry with the key holds nothing either. -/
  | rejected
  /-- Released before any reserve arrived; a later reserve with the key holds nothing. -/
  | voided
  deriving Api, DecidableEq

structure Hold where
  key : HoldKey
  /-- What the hold took (or would have taken). Empty for a voided key. -/
  lines : List Line
  status : HoldStatus
  deriving Api

structure State where
  items : Table Item
  holds : Table Hold

inductive ApiError where
  | invalidInput
  /-- A line names an item that does not exist. -/
  | notFound
  deriving Api

inductive HoldOutcome where
  | held
  | outOfStock
  /-- The key was voided by an earlier release. -/
  | voided
  deriving Api

inductive ReleaseOutcome where
  | released
  /-- No hold was found and the key is now voided. -/
  | voided
  deriving Api

structure ItemView where
  id : Ref Item
  initial : Nat
  left : Nat
  deriving Api

inductive Op where
  /-- Hold the stock of all the lines, or none, once per key. -/
  | reserve (key : HoldKey) (lines : List Line)
  /-- Give a hold back. -/
  | release (key : HoldKey)
  | item (sku : Ref Item)
  /-- Every item, so tests can check that no stock is made or lost. -/
  | items
  /-- The whole ledger of holds, so tests can check where the stock is. -/
  | holds
  deriving Api

abbrev Op.Resp : Op → Type
  | .reserve .. => HoldOutcome
  | .release _ => ReleaseOutcome
  | .item _ => ItemView
  | .items => List ItemView
  | .holds => List Hold

def find? (s : State) (k : HoldKey) : Option Hold := s.holds.rows.find? (·.key = k)

def setStatus (s : State) (k : HoldKey) (st : HoldStatus) : State :=
  { s with holds := ⟨s.holds.rows.map fun h => if h.key = k then { h with status := st } else h⟩ }

def append (s : State) (h : Hold) : State := { s with holds := (s.holds.insert h).1 }

/-- Take the lines from the items, in order; `none` when one runs short. -/
def take (items : Table Item) : List Line → Option (Table Item)
  | [] => some items
  | l :: ls => do
    let it ← items.find l.sku
    if l.qty.val ≤ it.left then take (items.set l.sku { it with left := it.left - l.qty.val }) ls
    else none

/-- Give the lines back to the items. -/
def give (items : Table Item) (ls : List Line) : Table Item :=
  ls.foldl (init := items) fun items l =>
    match items.find l.sku with
    | some it => items.set l.sku { it with left := it.left + l.qty.val }
    | none => items

def outcome : HoldStatus → HoldOutcome
  | .held | .released => .held
  | .rejected => .outOfStock
  | .voided => .voided

/-- The planted hole of the stock service. `{}` is the fixed spec. -/
structure Holes where
  /-- H2 (stock side): releasing a hold that is already released gives its
  stock back again. Harmless while every release is sent once. -/
  releaseTwice : Bool := false

def step (h : Holes) (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .reserve k ls =>
    match find? s k with
    | some hold => return (s, outcome hold.status)
    | none =>
      if ls.any (s.items.find ·.sku |>.isNone) then throw .notFound
      else match take s.items ls with
        | some items => return (append { s with items } ⟨k, ls, .held⟩, .held)
        | none => return (append s ⟨k, ls, .rejected⟩, .outOfStock)
  | .release k =>
    match find? s k with
    | some { status := .held, lines, .. } =>
      return (setStatus { s with items := give s.items lines } k .released, .released)
    | some { status := .released, lines, .. } =>
      if h.releaseTwice then return ({ s with items := give s.items lines }, .released)
      else return (s, .released)
    | some { status := .rejected, .. } => return (s, .released)
    | some { status := .voided, .. } => return (s, .voided)
    | none => return (append s ⟨k, [], .voided⟩, .voided)
  | .item id => do
    let it ← s.items.find id |>.orThrow .notFound
    return (s, ⟨id, it.initial, it.left⟩)
  | .items => return (s, s.items.rows.zipIdx.map fun (it, i) => ⟨⟨i⟩, it.initial, it.left⟩)
  | .holds => return (s, s.holds.rows)

/-- How many of item `i` the held holds take. -/
def heldOf (s : State) (i : Nat) : Nat :=
  s.holds.rows.foldl (init := 0) fun n h =>
    if h.status = .held then
      h.lines.foldl (init := n) fun n l => if l.sku.idx = i then n + l.qty.val else n
    else n

/-- V1: no stock is made or lost: what is left and what is held add up to
what the item started with. -/
def stockConserved (s : State) : Bool :=
  (List.range s.items.size).all fun i =>
    match s.items.rows[i]? with
    | some it => it.left + heldOf s i == it.initial
    | none => true

/-- V2: one hold per key. -/
def keysUnique (s : State) : Bool :=
  let ks := s.holds.rows.map (·.key)
  ks.length == ks.eraseDups.length

def init (stocks : List Stock) : State :=
  ⟨⟨stocks.map fun st => ⟨st.val, st.val⟩⟩, .empty⟩

def withHoles (h : Holes) : Service where
  name := "inventory"
  Config := List Stock
  State := State
  init := init
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step h
  invariants := [inv "V1 stockConserved" stockConserved, inv "V2 keysUnique" keysUnique]

@[api_service] def service : Service := withHoles {}

end Examples.Inventory
