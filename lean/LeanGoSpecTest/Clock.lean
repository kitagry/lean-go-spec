import LeanGoSpec
import LeanGoSpec.Hunt
import LeanGoSpecTest.Serve

/-!
The clock: a daily limit whose days begin at 04:00 in Tokyo. A spec whose days
begin at midnight instead lets the limit be passed between 00:00 and 04:00,
which only a clock that moves can reach.
-/

namespace ClockTest

open LeanGoSpec LeanGoSpec.Hunt

structure Limit where
  val : Nat
  max : val ≤ 3
  deriving Api

structure State where
  now : Time
  limit : Nat
  /-- Takes on the day `day`, as the spec counts days. -/
  taken : Nat
  day : Int
  /-- When each take happened. -/
  log : List Time

inductive Err where
  | invalidInput
  | limitReached
  deriving Api

inductive Op where
  | take
  deriving Api

/-- The day `t` falls in, days beginning `dayStart` seconds after midnight in Tokyo. -/
def dayOf (dayStart : Nat) (t : Time) : Int := t.dayIndex (offset := 9 * 3600) (dayStart := dayStart)

def step (dayStart : Nat) (s : State) : (op : Op) → Except Err (State × Unit)
  | .take => do
    let d := dayOf dayStart s.now
    let taken := if d = s.day then s.taken else 0
    if taken ≥ s.limit then throw .limitReached
    return ({ s with taken := taken + 1, day := d, log := s.now :: s.log }, ())

/-- At most `limit` takes in a day that begins at 04:00. -/
def withinLimit (s : State) : Bool :=
  s.log.all fun t => (s.log.filter (dayOf (4 * 3600) · = dayOf (4 * 3600) t)).length ≤ s.limit

/-- 2027-01-01T14:00:00Z, 23:00 in Tokyo: an hour before midnight there. -/
def start : Time := ⟨1798761600 + 14 * 3600⟩

def clock : Clock State := { now := (·.now), advance := fun s d => { s with now := s.now + d } }

def withDayStart (dayStart : Nat) : Service where
  name := "daily"
  Config := Limit
  State := State
  init c := { now := start, limit := c.val, taken := 0, day := dayOf dayStart start, log := [] }
  Op := Op
  Resp := fun _ => Unit
  Error := Err
  step := step dayStart
  invariants := [inv "withinLimit" withinLimit]
  clock := some clock

@[api_service] def service : Service := withDayStart (4 * 3600)
def midnight : Service := withDayStart 0

derive_hunt_gens ClockTest.service

def gens : service.Gens := hunt_gens% ClockTest.service

def midnightGens : midnight.Gens := gens

-- With the clock moving, the hunt finds the limit passed between 00:00 and 04:00.
#guard (huntSeed (midnight.ticking clock) (withTicks midnightGens clock) midnight.invariants 1000 1).isSome
#guard (huntSeed (service.ticking clock) (withTicks gens clock) service.invariants 1000 1).isNone
-- With the clock standing still, it cannot.
#guard (huntSeed midnight midnightGens midnight.invariants 1000 1).isNone

-- #hunt moves the clock, and shows how far.
#guard match huntText midnight midnightGens 1000 with
  | .ok s => (s.splitOn "withinLimit breaks").length > 1 && (s.splitOn "advance seconds=").length > 1
  | .error _ => false

-- The model's clock moves with $advance; a spec without a clock refuses it.
#guard (ServeTest.replies service [
    "{\"$reset\":1}",
    "\"take\"",
    "\"take\"",
    "{\"$advance\":86400}",
    "\"take\""]).drop 1 ==
  ["{\"ok\":null}", "{\"error\":\"limitReached\"}", "{\"ok\":{\"broken\":[]}}", "{\"ok\":null}"]
#guard (ServeTest.replies Pick.service ["{\"$reset\":null}", "{\"$advance\":60}"]).getLast!.startsWith
  "{\"protocolError\""

-- RFC 3339: written in UTC to the second; read with a fraction and an offset.
#guard start.toRFC3339 == "2027-01-01T14:00:00Z"
#guard (Time.ofRFC3339 "2027-01-01T23:00:00.5+09:00").toOption == some start
#guard (Time.ofRFC3339 "2024-02-29T00:00:00Z").isOk
#guard (Time.ofRFC3339 "2023-02-29T00:00:00Z" matches .error (.shape _))
#guard (Time.ofRFC3339 "2027-01-01 00:00:00Z" matches .error (.shape _))
#guard (Time.ofRFC3339 "1969-12-31T23:59:59Z" matches .error (.invalid _))
-- As Go's strict reading: what `time.Parse` alone lets through is malformed.
#guard (Time.ofRFC3339 "2027-01-01T23:00:00+24:00" matches .error (.shape _))
#guard (Time.ofRFC3339 "2027-01-01T23:00:00,5Z" matches .error (.shape _))
#guard (Time.ofRFC3339 "2027-01-01T5:00:00Z" matches .error (.shape _))

-- Civil dates both ways, before year 0 too (Lean's `/` on `Int` rounds down).
#guard Time.civilOfDays (-719470) == (0, 2, 28)
#guard Time.daysOfCivil (-1) 3 1 - Time.daysOfCivil (-2) 3 1 == 365
#guard (List.range 2000).all fun i =>
  let z : Int := Int.ofNat i * 997 - 1000000
  let (y, m, d) := Time.civilOfDays z
  Time.daysOfCivil y m d == z

end ClockTest
