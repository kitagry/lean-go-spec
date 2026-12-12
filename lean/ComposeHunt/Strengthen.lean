import Compose
import ComposeHunt.Exhaustive
open Compose

/-! A candidate strengthened invariant for proving the fixed spec, tested by BFS
before trying to prove it inductive. Per reservation it ties the status to the
ledger entry of its key and to the messages about it in flight. -/

def keyOf (n : Nat) : Payment.Key := ⟨n, 0⟩

def msgKey : Msg → Option Payment.Key
  | .req (.charge k _) | .req (.refund k) | .resp (.charge k _) _ | .resp (.refund k) _ => some k
  | _ => none

def entryStatus (s : State) (n : Nat) : Option Payment.EntryStatus :=
  (Payment.find? s.payment (keyOf n)).map (·.status)

def isRefundMsg : Msg → Bool
  | .req (.refund _) | .resp (.refund _) _ => true
  | _ => false

/-- Facts about one in-flight message for reservation `r`. -/
def msgOk (s : State) (r : Res) : Msg → Bool
  | .resp (.charge _ _) (.ok _) => entryStatus s r.id == some .charged || entryStatus s r.id == some .refunded
  | .resp (.charge _ _) (.error _) =>
    entryStatus s r.id == some .voided && (r.status == .refunding || r.status == .refunded)
  | .resp (.refund _) (.ok _) => entryStatus s r.id == some .refunded || entryStatus s r.id == some .voided
  | .resp (.refund _) (.error _) => false
  | .req (.refund _) => r.status == .refunding || r.status == .refunded
  | _ => true

def resOk (s : State) (r : Res) : Bool :=
  let msgs := s.net.filter (msgKey · == some (keyOf r.id))
  let e := entryStatus s r.id
  r.attempt == 0 && msgs.all (msgOk s r) &&
  match r.status with
  | .pending | .cancelled => e == none && msgs.isEmpty
  | .paying => (e == none || e == some .charged) && !(msgs.any isRefundMsg)
  | .confirmed => e == some .charged && !(msgs.any isRefundMsg)
  | .refunding => true
  | .refunded => e == some .refunded || e == some .voided

def sinv (s : State) : Bool :=
  -- ids are positions, every key in the ledger or the network is attempt 0 of an existing reservation,
  -- and the ledger has one entry per key
  (s.reservations.zipIdx.all fun (r, i) => r.id == i) &&
  (s.payment.entries.all fun e => e.key.attempt == 0 && e.key.res < s.reservations.length) &&
  (s.net.all fun m => match msgKey m with
    | some k => k.attempt == 0 && k.res < s.reservations.length
    | none => true) &&
  (s.payment.entries.map (·.key)).Nodup &&
  s.reservations.all (resOk s)
