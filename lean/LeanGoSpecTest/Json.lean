import LeanGoSpec
open Lean LeanGoSpec

namespace JsonTest

structure Seats where
  val : Nat
  hpos : 1 ≤ val
  hmax : val ≤ 10
  deriving Api

structure Key where
  res : Nat
  attempt : Nat
  deriving Api

inductive Status | pending | confirmed
  deriving Api

structure View where
  id : Ref Status
  seats : Seats
  status : Status
  deriving Api

inductive Op
  | create (seats : Seats)
  | charge (key : Key) (seats : Seats)
  | ledger
  deriving Api

def parse! (s : String) : Json := (Json.parse s).toOption.get!

def roundTrips [Api α] (s : String) : Bool :=
  match Api.dec (α := α) (parse! s) with
  | .ok v => (Api.enc v).compress == s
  | .error _ => false

def isInvalid [Api α] (s : String) : Bool :=
  match Api.dec (α := α) (parse! s) with
  | .error (.invalid _) => true
  | _ => false

def isShape [Api α] (s : String) : Bool :=
  match Api.dec (α := α) (parse! s) with
  | .error (.shape _) => true
  | _ => false

-- An enum is a string.
#guard (Api.enc Status.confirmed).compress == "\"confirmed\""
#guard roundTrips (α := Status) "\"pending\""
-- An entity with one data field is the value itself, and decoding validates it.
#guard (Api.enc (⟨3, by decide, by decide⟩ : Seats)).compress == "3"
#guard isInvalid (α := Seats) "0"
#guard isInvalid (α := Seats) "11"
#guard isShape (α := Seats) "\"x\""
-- A plain structure is an object keyed by field names.
#guard roundTrips (α := Key) "{\"attempt\":1,\"res\":2}"
#guard roundTrips (α := View) "{\"id\":0,\"seats\":2,\"status\":\"pending\"}"
-- An inductive with arguments is always an object tagged by `$tag`.
#guard roundTrips (α := Op) "{\"$tag\":\"create\",\"seats\":3}"
#guard roundTrips (α := Op) "{\"$tag\":\"charge\",\"key\":{\"attempt\":0,\"res\":1},\"seats\":1}"
#guard roundTrips (α := Op) "{\"$tag\":\"ledger\"}"
#guard isInvalid (α := Op) "{\"$tag\":\"create\",\"seats\":11}"
#guard isShape (α := Op) "{\"$tag\":\"nope\"}"
#guard isShape (α := Op) "{\"$tag\":\"create\"}"
-- The generated validator names the broken rule.
#guard match Seats.validate 11 with | .error msg => msg == "hmax: val ≤ 10" | .ok _ => false

end JsonTest
