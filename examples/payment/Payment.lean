import LeanGoSpec

/-!
The payment service of the compose experiment (`lean/Payment.lean`) in the DSL.

`charge key amount` charges once per key: a second charge with the same key
returns the first result instead of charging again. `refund key` refunds that
charge. A refund that arrives before its charge (reordered or delayed delivery)
voids the key, so the late charge is rejected instead of going through.

The ledger has one entry per key and never loses one (rule 5), so "how many
times was this reservation charged" can be read off the `ledger` operation.
-/

namespace Examples.Payment

open LeanGoSpec

def maxAmount : Nat := 100

/-- An amount to charge. A zero charge is not a charge (compose's
`invalidAmount` is the spec's `invalidInput` now). -/
structure Amount where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ maxAmount
  deriving Api

/-- The idempotency key. The caller picks it: `res` is the caller's entity and
`attempt` separates keys the caller deliberately wants to be different charges. -/
structure Key where
  res : Nat
  attempt : Nat
  deriving Api, DecidableEq

inductive EntryStatus where
  | charged
  | refunded
  /-- Refunded before any charge arrived; a later charge with this key fails. -/
  | voided
  deriving Api, DecidableEq

structure Entry where
  key : Key
  /-- 0 for a voided key. -/
  amount : Nat
  status : EntryStatus
  deriving Api

structure State where
  entries : Table Entry

inductive ApiError where
  | invalidInput
  /-- The key was voided by an earlier refund. -/
  | voided
  deriving Api

inductive RefundOutcome where
  | refunded
  /-- No charge was found and the key is now voided. -/
  | voided
  deriving Api

inductive Op where
  /-- Charge `amount` once per key. Returns the charged amount (the first one
  for a key seen before). -/
  | charge (key : Key) (amount : Amount)
  | refund (key : Key)
  /-- The whole ledger, so tests can check where the money is. -/
  | ledger
  deriving Api

abbrev Op.Resp : Op → Type
  | .charge .. => Nat
  | .refund _ => RefundOutcome
  | .ledger => List Entry

def find? (s : State) (k : Key) : Option Entry := s.entries.rows.find? (·.key = k)

def setStatus (s : State) (k : Key) (st : EntryStatus) : State :=
  ⟨⟨s.entries.rows.map fun e => if e.key = k then { e with status := st } else e⟩⟩

def append (s : State) (e : Entry) : State := ⟨(s.entries.insert e).1⟩

def step (s : State) : (op : Op) → Except ApiError (State × op.Resp)
  | .charge k amount =>
    match find? s k with
    | some { amount := a, status := .charged, .. } | some { amount := a, status := .refunded, .. } =>
      return (s, a)
    | some { status := .voided, .. } => throw .voided
    | none => return (append s ⟨k, amount.val, .charged⟩, amount.val)
  | .refund k =>
    match find? s k with
    | some { status := .charged, .. } => return (setStatus s k .refunded, .refunded)
    | some { status := .refunded, .. } => return (s, .refunded)
    | some { status := .voided, .. } => return (s, .voided)
    | none => return (append s ⟨k, 0, .voided⟩, .voided)
  | .ledger => return (s, s.entries.rows)

/-- Each key is charged at most once: the ledger never has two entries for a key. -/
def keysUnique (s : State) : Bool :=
  let ks := s.entries.rows.map (·.key)
  ks.length == ks.eraseDups.length

@[api_service]
def service : Service where
  name := "payment"
  Config := Unit
  State := State
  init _ := ⟨.empty⟩
  Op := Op
  Resp := Op.Resp
  Error := ApiError
  step := step
  invariants := [inv "P1 keysUnique" keysUnique]

end Examples.Payment
