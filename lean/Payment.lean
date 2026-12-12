import Lean.Data.Json

/-!
Payment service with idempotency keys.

`charge key amount` charges once per key: a second charge with the same key
returns the first result instead of charging again. `refund key` refunds that
charge. A refund that arrives before its charge (reordered or delayed delivery)
voids the key, so the late charge is rejected instead of going through.

The ledger has one entry per key and is never shrunk, so "how many times was
this reservation charged" can be read off the state.
-/

namespace Payment

open Lean (ToJson FromJson)

/-- The caller picks the key. `res` is the caller's entity (a reservation id) and
`attempt` separates keys the caller deliberately wants to be different charges. -/
structure Key where
  res : Nat
  attempt : Nat
  deriving DecidableEq, Repr, ToJson, FromJson

inductive EntryStatus where
  | charged
  | refunded
  /-- Refunded before any charge arrived; a later charge with this key fails. -/
  | voided
  deriving DecidableEq, Repr, ToJson, FromJson

structure Entry where
  key : Key
  amount : Nat
  status : EntryStatus
  deriving DecidableEq, Repr, ToJson, FromJson

structure State where
  entries : List Entry
  deriving Repr, ToJson, FromJson

def State.init : State := ⟨[]⟩

inductive ApiError where
  | invalidAmount
  /-- The key was voided by an earlier refund. -/
  | voided
  /-- Only the holey spec returns this (refund of an unknown key). -/
  | notFound
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Op where
  | charge (key : Key) (amount : Nat)
  | refund (key : Key)
  /-- Read-only, so tests can check the ledger at the end. -/
  | ledger
  deriving DecidableEq, Repr, ToJson, FromJson

inductive Response where
  | charged (amount : Nat)
  | refunded
  /-- The refund found no charge and voided the key. -/
  | voided
  | ledger (entries : List Entry)
  deriving DecidableEq, Repr, ToJson, FromJson

abbrev Step := State → Op → Except ApiError (State × Response)

def runStep (step : Step) (s : State) (op : Op) : State × Except ApiError Response :=
  match step s op with
  | .ok (s', r) => (s', .ok r)
  | .error e => (s, .error e)

def find? (s : State) (k : Key) : Option Entry :=
  s.entries.find? (·.key == k)

def setStatus (s : State) (k : Key) (st : EntryStatus) : State :=
  ⟨s.entries.map fun e => if e.key = k then { e with status := st } else e⟩

def charge (s : State) (k : Key) (amount : Nat) : Except ApiError (State × Response) :=
  match find? s k with
  -- Same key again: answer with the first result, even if `amount` differs.
  | some { amount := a, status := .charged, .. } | some { amount := a, status := .refunded, .. } =>
    .ok (s, .charged a)
  | some { status := .voided, .. } => .error .voided
  | none =>
    if amount = 0 then .error .invalidAmount
    else .ok (⟨s.entries ++ [⟨k, amount, .charged⟩]⟩, .charged amount)

def refund (s : State) (k : Key) : Except ApiError (State × Response) :=
  match find? s k with
  | some { status := .charged, .. } => .ok (setStatus s k .refunded, .refunded)
  | some { status := .refunded, .. } => .ok (s, .refunded)
  | some { status := .voided, .. } => .ok (s, .voided)
  | none => .ok (⟨s.entries ++ [⟨k, 0, .voided⟩]⟩, .voided)

def step : Step
  | s, .charge k a => charge s k a
  | s, .refund k => refund s k
  | s, .ledger => .ok (s, .ledger s.entries)

end Payment
