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

/-- Decode `s` as a `T`, and say how it went: `ok`, `shape` or `invalid`. -/
def kind (T : Type) [Api T] (s : String) : String :=
  match Json.parse s with
  | .error _ => "parse"
  | .ok j => match (Api.dec j : Except DecodeError T) with
    | .ok _ => "ok"
    | .error (.shape _) => "shape"
    | .error (.invalid _) => "invalid"

-- A key the type does not have is a shape error, as on the Go side (Q2 of the B plan).
#guard kind Key "{\"res\":1,\"attempt\":2}" == "ok"
#guard kind Key "{\"res\":1,\"attempt\":2,\"x\":0}" == "shape"
#guard kind Key "{\"res\":1}" == "shape"
#guard kind Op "{\"$tag\":\"ledger\",\"x\":0}" == "shape"
#guard kind Op "{\"$tag\":\"create\",\"seats\":1,\"x\":0}" == "shape"
-- Numbers Go cannot hold break a rule; numbers that are not integers are shape errors.
#guard kind Key "{\"res\":18446744073709551615,\"attempt\":0}" == "ok"
#guard kind Key "{\"res\":18446744073709551616,\"attempt\":0}" == "invalid"
#guard kind Key "{\"res\":1.5,\"attempt\":0}" == "shape"
#guard kind Key "{\"res\":-1,\"attempt\":0}" == "shape"
#guard kind Key "{\"res\":1e2,\"attempt\":0}" == "ok"
#guard kind Seats "4294967296" == "invalid"
#guard kind (Ref Status) "4294967295" == "ok"
#guard kind (Ref Status) "4294967296" == "invalid"
#guard kind Int "9223372036854775807" == "ok"
#guard kind Int "9223372036854775808" == "invalid"
#guard kind Int "-9223372036854775809" == "invalid"

/-! `Optional`: a key that may be left out, unlike `Option` (a key that may be null). -/

structure Memo where
  text : String
  title : Optional String
  due : Option Nat
  deriving Api, BEq

def memoOf (s : String) : Except DecodeError Memo :=
  match Json.parse s with
  | .ok j => Api.dec j
  | .error e => .error (.shape e)

-- Left out: absent; there: present. An absent value is left out when encoding.
#guard (memoOf "{\"text\":\"a\",\"due\":null}").toOption == some ⟨"a", ⟨none⟩, none⟩
#guard (memoOf "{\"text\":\"a\",\"title\":\"t\",\"due\":1}").toOption == some ⟨"a", ⟨some "t"⟩, some 1⟩
#guard (Api.enc (Memo.mk "a" ⟨none⟩ none)).compress == "{\"due\":null,\"text\":\"a\"}"
-- A null Optional is malformed; an Option key must be there.
#guard (memoOf "{\"text\":\"a\",\"title\":null,\"due\":null}" matches .error (.shape _))
#guard (memoOf "{\"text\":\"a\"}" matches .error (.shape _))

end JsonTest
