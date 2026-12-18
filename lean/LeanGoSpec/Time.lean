import LeanGoSpec.Json

/-!
Time in a spec: seconds since 1970-01-01T00:00:00Z, written as RFC 3339 on the
wire (`2026-01-01T04:00:00Z`). Reading takes a fraction of a second (dropped)
and an offset (`+09:00`), as Go's `time.Time` reads JSON; writing is UTC to the
second, as Go's `time.RFC3339` writes it.

A spec keeps the time it is at in its state and says how the state moves when
the clock does (`Service.clock`); the tests and the hunt move it.
-/

namespace LeanGoSpec

structure Time where
  sec : Nat
  deriving Repr, DecidableEq, BEq, Inhabited, Hashable

namespace Time

instance : LT Time := ⟨fun a b => a.sec < b.sec⟩
instance : LE Time := ⟨fun a b => a.sec ≤ b.sec⟩
instance (a b : Time) : Decidable (a < b) := inferInstanceAs (Decidable (a.sec < b.sec))
instance (a b : Time) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.sec ≤ b.sec))
instance : Max Time := ⟨fun a b => if a ≤ b then b else a⟩
instance : Min Time := ⟨fun a b => if a ≤ b then a else b⟩

/-- `t` and `d` seconds. -/
instance : HAdd Time Nat Time := ⟨fun t d => ⟨t.sec + d⟩⟩

def minute : Nat := 60
def hour : Nat := 3600
def day : Nat := 86400

def addMinutes (t : Time) (m : Nat) : Time := t + m * minute
def addHours (t : Time) (h : Nat) : Time := t + h * hour
def addDays (t : Time) (d : Nat) : Time := t + d * day

/-- Seconds from `a` to `b`, 0 if `b` is not later. -/
def secondsUntil (a b : Time) : Nat := b.sec - a.sec

/-- The day `t` falls in, counted from 1970-01-01: days begin `dayStart`
seconds after midnight, in the zone `offset` seconds east of UTC. A day that
begins at 04:00 in Tokyo is `t.dayIndex (offset := 9 * 3600) (dayStart := 4 * 3600)`. -/
def dayIndex (t : Time) (offset : Int := 0) (dayStart : Nat := 0) : Int :=
  (Int.ofNat t.sec + offset - Int.ofNat dayStart) / Int.ofNat day

/-- Year, month, day of the day `z` days after 1970-01-01 (H. Hinnant's
`civil_from_days`). -/
def civilOfDays (z : Int) : Int × Nat × Nat :=
  let z := z + 719468
  -- Lean's `/` on `Int` rounds down, so negative days need no correction (the
  -- C original subtracts 146096 because its `/` rounds toward zero).
  let era := z / 146097
  let doe := (z - era * 146097).toNat
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := Int.ofNat yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

/-- Days from 1970-01-01 to year `y`, month `m`, day `d` (`days_from_civil`). -/
def daysOfCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := (y - era * 400).toNat
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + Int.ofNat doe - 719468

def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysIn (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

private def pad (n : Nat) (w : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- `t` in RFC 3339, UTC, to the second. -/
def toRFC3339 (t : Time) : String :=
  let days := t.sec / day
  let rest := t.sec % day
  let (y, m, d) := civilOfDays days
  s!"{pad y.toNat 4}-{pad m 2}-{pad d 2}T{pad (rest / 3600) 2}:{pad (rest % 3600 / 60) 2}:{pad (rest % 60) 2}Z"

private def digits (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

/-- Reads RFC 3339 as Go's strict reading does (`time.Time`'s `UnmarshalJSON`
and `UnmarshalText`): a `T`, an optional fraction of a second after a dot
(dropped), and `Z` or an offset `±hh:mm` within `00:00`..`23:59`. A string of
another shape is malformed; a time before 1970 breaks the rule that a `Time`
counts from it. `time.Parse(time.RFC3339, ...)` is laxer: it also takes a
one-digit hour, a comma before the fraction, and an offset of `24` hours or
`60` minutes, which this rejects. -/
def ofRFC3339 (s : String) : Except DecodeError Time := do
  let shape := fun (why : String) => DecodeError.shape s!"{s.quote} is not an RFC 3339 time: {why}"
  let cs := s.toList
  let num (i n : Nat) : Except DecodeError Nat :=
    match digits ((cs.drop i).take n) with
    | some v => .ok v
    | none => .error (shape "expected digits")
  if cs.length < 20 then throw (shape "too short")
  unless cs[4]! == '-' && cs[7]! == '-' && cs[10]! == 'T' && cs[13]! == ':' && cs[16]! == ':' do
    throw (shape "expected YYYY-MM-DDThh:mm:ss")
  let y ← num 0 4
  let mo ← num 5 2
  let d ← num 8 2
  let h ← num 11 2
  let mi ← num 14 2
  let se ← num 17 2
  unless 1 ≤ mo && mo ≤ 12 do throw (shape "month out of range")
  unless 1 ≤ d && d ≤ daysIn y mo do throw (shape "day out of range")
  unless h < 24 && mi < 60 && se < 60 do throw (shape "time out of range")
  -- A fraction: a dot and at least one digit, dropped.
  let rest := cs.drop 19
  let rest ← match rest with
    | '.' :: more =>
      let fr := more.takeWhile Char.isDigit
      if fr.isEmpty then throw (shape "expected digits after the dot") else pure (more.drop fr.length)
    | _ => pure rest
  let offset : Int ← match rest with
    | ['Z'] => pure 0
    | [sign, h1, h2, ':', m1, m2] =>
      unless sign == '+' || sign == '-' do throw (shape "expected Z or an offset")
      let some oh := digits [h1, h2] | throw (shape "expected an offset")
      let some om := digits [m1, m2] | throw (shape "expected an offset")
      unless oh < 24 && om < 60 do throw (shape "offset out of range")
      pure ((if sign == '-' then -1 else 1) * Int.ofNat (oh * 3600 + om * 60))
    | _ => throw (shape "expected Z or an offset")
  let secs := daysOfCivil y mo d * Int.ofNat day + Int.ofNat (h * 3600 + mi * 60 + se) - offset
  if secs < 0 then throw (.invalid s!"{s.quote} is before 1970")
  return ⟨secs.toNat⟩

end Time

instance : Api Time where
  enc t := Lean.Json.str t.toRFC3339
  dec j := do
    let s : String ← Api.dec j
    Time.ofRFC3339 s

instance : ToString Time := ⟨Time.toRFC3339⟩

/-- How a spec's state moves with the clock: the time it is at, and the state
`d` seconds later. The tests and the hunt move the clock between operations by
one of `steps` (seconds). -/
structure Clock (σ : Type) where
  now : σ → Time
  advance : σ → Nat → σ
  steps : List Nat := [Time.minute, 10 * Time.minute, Time.hour, Time.day]

end LeanGoSpec
