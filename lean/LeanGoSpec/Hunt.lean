import Plausible
import LeanGoSpec.Core
import LeanGoSpec.System
import LeanGoSpec.Prop
import LeanGoSpec.Derive
import LeanGoSpec.Gen.Collect

/-!
Hunting for holes in a spec: random scenarios (a config and a list of
operations) run through the model, checking every invariant after every step.

The generators come from the spec, as phase 0 found they must (`deriving
Arbitrary` alone finds the deep holes 0 times in 10000):
- an entity's `Nat` field is drawn from `0..min(bound + 1, 20)` until the
  entity's rules accept it,
- a `Ref α` from `0..refRange` (existing rows and a few that do not exist),
- any other `Nat` from `0..smallNat`.
`derive_hunt_gens svc` defines these generators for every type the service's
operations and config reach; `#hunt svc` runs them and prints the shrunk
counterexample and the invariant it breaks.

The loop and the shrinking are our own rather than Plausible's `Testable`, so
the output names the broken invariant and shrinking can renumber references
when it drops the operation that created a row.
-/

namespace LeanGoSpec.Hunt

open Plausible Lean

def refRange : Nat := 3
def smallNat : Nat := 3

/-- How many rows each table has before the first operation (the rows a config
creates), by the row type's name: `Service.tables` of the initial state. -/
abbrev Rows := List (String × Nat)

class HuntGen (α : Type) where
  /-- Draws a value; a `Ref` inside is drawn knowing the rows of `Rows`. -/
  genWith : Rows → Gen α
  /-- Rewrites every `Ref` inside a value; shrinking renumbers with it. -/
  mapRefs : (Nat → Nat) → α → α := fun _ a => a

/-- Draws a value without knowing any rows (a config, which makes them). -/
def HuntGen.gen (g : HuntGen α) : Gen α := g.genWith []

def genNatUpTo (hi : Nat) : Gen Nat := return (← Gen.choose Nat 0 hi (Nat.zero_le _)).val

def genRef : Gen (Ref α) := return ⟨← genNatUpTo refRange⟩

/-- A `Ref` into `table`. A table the config filled with `n` rows: seven times
in eight one of them, else from `0..n + refRange` (rows the operations create,
and ids that do not exist), close to the Go tests, which draw from the rows
they have seen and one id past them. Phase 2 drew `0..refRange` whatever the
config made, so most order lines named an item that did not exist and few
orders got far enough for the deep holes (with one in two, H2 was found in
41 of 50 seeds at 1000 cases; one in four, 47; seven in eight, 50). A table that
starts empty is drawn as before (`genRef`), so the specs without such a config
draw exactly what they drew in phase 1. -/
def genRefIn (rows : Rows) (table : String) : Gen (Ref α) := do
  match rows.lookup table with
  | some n =>
    if n == 0 then genRef
    else if (← genNatUpTo 7) != 0 then return ⟨← genNatUpTo (n - 1)⟩
    else return ⟨← genNatUpTo (n + refRange)⟩
  | none => genRef

/-- `0..small`, and one time in ten `bound` or `bound + 1`: see `Gen.edgeBound`. -/
def genNatNear (small bound : Nat) : Gen Nat := do
  if (← genNatUpTo 9) == 0 then return bound + (← genNatUpTo 1) else genNatUpTo small

/-- A list of up to 2 elements, and one time in ten of `bound` or `bound + 1`
(a rule on its length then decides). -/
def genListNear [HuntGen α] (rows : Rows) (bound : Nat) : Gen (List α) := do
  let n ← if (← genNatUpTo 9) == 0 then pure (bound + (← genNatUpTo 1)) else genNatUpTo 2
  (List.range n).mapM fun _ => HuntGen.genWith rows

/-- Draws until the entity's rules accept the value. -/
def genValid (draw : Gen (Except String α)) : Gen α := go 50
where
  go : Nat → Gen α
    | 0 => throw (.genError "no value satisfied the entity's rules")
    | n + 1 => do
      match ← draw with
      | .ok a => return a
      | .error _ => go n

def genElement (xs : Array α) (h : 0 < xs.size) : Gen α := do
  let i ← Gen.choose Nat 0 (xs.size - 1) (Nat.zero_le _)
  return xs[i.val]'(by have := i.property.2; omega)

instance : HuntGen Nat := ⟨fun _ => genNatUpTo smallNat, fun _ n => n⟩
instance : HuntGen Int := ⟨fun _ => return Int.ofNat (← genNatUpTo (2 * smallNat)) - smallNat, fun _ n => n⟩
instance : HuntGen Bool := ⟨fun _ => return (← genNatUpTo 1) == 1, fun _ b => b⟩
/-- Few strings, so two drawn strings are often equal; with the spaces a trim
drops, a comma, and a word of two letters, so rules and steps on them are
reached (a tag that is one word of 2 or more). -/
instance : HuntGen String :=
  ⟨fun _ => genElement #["", "a", "あ", " ", " a", "a,b", "ab"] (by decide), fun _ s => s⟩
instance : HuntGen Unit := ⟨fun _ => return (), fun _ u => u⟩
/-- The values a spec's `candidates` make up for an `Echo` are its business; a
spec that numbers them `v0`, `v1`, ... has its arguments drawn among them, up
to `v5`. -/
instance : HuntGen Echo :=
  ⟨fun _ => genElement #[⟨"v0"⟩, ⟨"v1"⟩, ⟨"v2"⟩, ⟨"v3"⟩, ⟨"v4"⟩, ⟨"v5"⟩, ⟨""⟩] (by decide), fun _ e => e⟩

instance [HuntGen α] : HuntGen (List α) where
  genWith rows := do (List.range (← genNatUpTo 2)).mapM fun _ => HuntGen.genWith rows
  mapRefs f xs := xs.map (HuntGen.mapRefs f)

instance [HuntGen α] [HuntGen β] : HuntGen (α × β) where
  genWith rows := return (← HuntGen.genWith rows, ← HuntGen.genWith rows)
  mapRefs f p := (HuntGen.mapRefs f p.1, HuntGen.mapRefs f p.2)

instance [HuntGen α] : HuntGen (Optional α) where
  genWith rows := do if (← genNatUpTo 1) == 0 then return ⟨none⟩ else (⟨some ·⟩) <$> HuntGen.genWith rows
  mapRefs f o := ⟨o.val.map (HuntGen.mapRefs f)⟩

instance [HuntGen α] : HuntGen (Option α) where
  genWith rows := do if (← genNatUpTo 1) == 0 then return none else some <$> HuntGen.genWith rows
  mapRefs f o := o.map (HuntGen.mapRefs f)

/-! ## Scenarios -/

structure Scenario (svc : Service) where
  config : svc.Config
  ops : List svc.Op

/-- The generators of a service's config and operations. `hunt_gens% svc`
builds them. Indexed by the types, not the service, so a variant of a spec
(holes opened, say) shares the generators of the spec. -/
structure Gens (Config Op : Type) where
  config : HuntGen Config
  op : HuntGen Op
  /-- Draws the whole list of operations, knowing the rows the config made. A
  `System` replaces it, because its operations can only be chosen well knowing
  the state (the messages in flight). -/
  ops : Rows → Config → Gen (List Op) := fun rows _ => Gen.listOf (op.genWith rows)
  /-- Renumbers a second kind of id that dropping an operation shifts (the call
  ids of a `System`), separately from the `Ref`s. -/
  mapCalls : (Nat → Nat) → Op → Op := fun _ o => o
  /-- How far shrinking renumbers call ids with `mapCalls`; 0 when there are none.
  Unlike `Ref`s they are not drawn from a small range. -/
  callRange : Nat := 0

abbrev _root_.LeanGoSpec.Service.Gens (svc : Service) := Hunt.Gens svc.Config svc.Op

def genScenario {svc : Service} (g : svc.Gens) : Gen (Scenario svc) := do
  let c ← g.config.gen
  return ⟨c, ← g.ops (svc.tables (svc.init c)) c⟩

structure Violation where
  inv : String
  /-- How many operations ran before it broke (0: the initial state). -/
  after : Nat
  deriving Repr, BEq

/-- The first invariant of `invs` to break along the scenario. -/
def check (svc : Service) (invs : List (Inv svc.State)) (sc : Scenario svc) : Option Violation :=
  go (svc.init sc.config) 0 sc.ops
where
  broken (s : svc.State) (i : Nat) : Option Violation :=
    (invs.find? (!·.holds s)).map fun iv => ⟨iv.name, i⟩
  go (s : svc.State) (i : Nat) : List svc.Op → Option Violation
    | [] => broken s i
    | op :: rest =>
      match broken s i with
      | some v => some v
      | none =>
        let s' := match svc.step s op with
          | .ok (s', _) => s'
          | .error _ => s
        go s' (i + 1) rest

/-- Smaller scenarios to try: drop one operation, and also renumber the
references after it (`n > c` becomes `n - 1`), which is what dropping the
create of row `c` needs. References never exceed `refRange`, so `c = refRange`
would renumber nothing. Call ids are renumbered the same way, up to `callRange`. -/
def candidates {svc : Service} (g : svc.Gens) (sc : Scenario svc) : Array (Scenario svc) := Id.run do
  let mut out := #[]
  for i in (List.range sc.ops.length).reverse do
    let before := sc.ops.take i
    let after := sc.ops.drop (i + 1)
    out := out.push ⟨sc.config, before ++ after⟩
    for (range, map) in [(refRange, g.op.mapRefs), (g.callRange, g.mapCalls)] do
      for c in List.range range do
        let dec := fun n => if n > c then n - 1 else n
        out := out.push ⟨sc.config, before ++ after.map (map dec)⟩
  return out

/-- Greedy shrinking that keeps the same invariant broken. Only that invariant
is checked: with all of `invs`, a candidate where another one breaks first
would be rejected even though this one breaks too. -/
partial def shrink (svc : Service) (g : svc.Gens) (invs : List (Inv svc.State))
    (sc : Scenario svc) (v : Violation) : Scenario svc × Violation :=
  let sc := { sc with ops := sc.ops.take v.after }
  let target := invs.filter (·.name == v.inv)
  match (candidates g sc).findSome? fun c => (check svc target c).map (c, ·) with
  | some (c, v') => shrink svc g target c v'
  | none => (sc, v)

/-- One seed: `cases` scenarios with sizes growing from 0 to 99 as Plausible's
`checkIO` does. The first violation, shrunk, and how many scenarios could be
drawn: a config generator that never satisfies its rules draws none, and then
no violation means nothing. -/
def huntSeedN (svc : Service) (g : svc.Gens) (invs : List (Inv svc.State)) (cases seed : Nat) :
    Option (Scenario svc × Violation) × Nat := Id.run do
  let mut rng := mkStdGen seed
  let mut drawn := 0
  for i in [0:cases] do
    let size := i * 100 / cases
    match ReaderT.run (StateT.run (genScenario g) (ULift.up rng)) (ULift.up size) with
    -- A failed draw hands back no generator; without a fresh one every later
    -- case would redraw the same failing config.
    | .error _ => rng := (RandomGen.split rng).2; continue
    | .ok (sc, ⟨rng'⟩) =>
      rng := rng'
      drawn := drawn + 1
      if let some v := check svc invs sc then
        return (some (shrink svc g invs sc v), drawn)
  return (none, drawn)

def huntSeed (svc : Service) (g : svc.Gens) (invs : List (Inv svc.State)) (cases seed : Nat) :
    Option (Scenario svc × Violation) :=
  (huntSeedN svc g invs cases seed).1

/-! ## Printing -/

def fmtJson : Json → String
  | .str s => s
  | .obj kvs =>
    let tag := match kvs.get? "$tag" with
      | some (.str t) => t
      | _ => ""
    let args := kvs.toList.filter (·.1 != "$tag") |>.map fun (k, v) => s!"{k}={v.compress}"
    " ".intercalate (tag :: args) |>.trimAscii.toString
  | j => j.compress

/-- A counterexample: the broken invariant, the config, and a line per operation. -/
def reportLines (svc : Service) (config : svc.Config) (v : Violation) (ops : List String) : String :=
  let _ := svc.configApi
  s!"{v.inv} breaks after {v.after} operation(s)\n  config: {(Api.enc config).compress}\n" ++
    String.join (ops.map (s!"  {·}\n"))

def report (svc : Service) (sc : Scenario svc) (v : Violation) : String :=
  let _ := svc.opApi
  reportLines svc sc.config v (sc.ops.map fun op => fmtJson (Api.enc op))

/-! ## Choices

A service with choices (`Service.stepWith`) is hunted as `chooser`: each
operation comes with a pick `k` among the candidate choices of the state it runs
in, so the hunt tries the implementations' freedom too (which card to show,
which timestamp), not one fixed choice. -/

/-- `svc` with each operation paired with a pick among its candidate choices
(`k` modulo their number). A pick the spec does not allow does nothing; an
operation with no candidates takes the spec's own answer (`step`). -/
def _root_.LeanGoSpec.Service.chooser (svc : Service) : Service :=
  let _ := svc.configApi
  let _ := svc.opApi
  { name := svc.name
    Config := svc.Config
    State := svc.State
    init := svc.init
    Op := svc.Op × Nat
    Resp := fun _ => Unit
    Error := Unit
    step := fun s (op, k) =>
      let cs := svc.candidates s op
      match cs[k % cs.length]? with
      | some c =>
        match svc.stepChoice s op c with
        | some (.ok (s', _)) => .ok (s', ())
        | _ => .error ()
      -- No candidates: the spec's own answer, so a service that does not list
      -- them is still hunted (with one choice) rather than never moving.
      | none =>
        match svc.step s op with
        | .ok (s', _) => .ok (s', ())
        | .error _ => .error ()
    invariants := svc.invariants
    tables := svc.tables
    opApi := { enc := fun (op, k) => (Api.enc op).mergeObj (Json.mkObj [("$pick", toJson k)]),
               dec := fun _ => .error (.shape "picks are not decoded") }
    respApi := fun _ => inferInstance
    choiceApi := fun _ => inferInstanceAs (Api Unit) }

/-- The generators of `svc.chooser`: `svc`'s, and a pick among the candidates.
`g.ops` is kept (a `System` draws its operations knowing the state), each
operation it draws then given a pick. -/
def withChoices {svc : Service} (g : svc.Gens) : svc.chooser.Gens :=
  -- Taken modulo the number of candidates, so any of up to 256 can be picked.
  let pick := fun op => return (op, ← genNatUpTo 255)
  { config := g.config
    op := ⟨fun rows => do pick (← g.op.genWith rows), fun f (op, k) => (g.op.mapRefs f op, k)⟩
    ops := fun rows c => do (← g.ops rows c).mapM pick
    mapCalls := fun f (op, k) => (g.mapCalls f op, k)
    callRange := g.callRange }

/-- A counterexample of `svc.chooser`, each operation shown with the choice its
pick made in the state it ran in. A pick the spec does not allow (the operation
did nothing) is marked so. -/
def reportChosen (svc : Service) (sc : Scenario svc.chooser) (v : Violation) : String := Id.run do
  let _ := svc.opApi
  let mut s := svc.init sc.config
  let mut lines := #[]
  for (op, k) in sc.ops do
    let cs := svc.candidates s op
    let (shown, s') := match cs[k % cs.length]? with
      | some c =>
        let enc := (@Api.enc _ (svc.choiceApi op) c).compress
        match svc.stepChoice s op c with
        | some (.ok (s', _)) => (s!"[choice {enc}]", s')
        | some (.error _) => (s!"[choice {enc}]", s)
        | none => (s!"[choice {enc}, not allowed]", s)
      | none => ("[no candidates: the spec's own answer]", match svc.step s op with
          | .ok (s', _) => s'
          | .error _ => s)
    lines := lines.push s!"{fmtJson (Api.enc op)} {shown}"
    s := s'
  return reportLines svc sc.config v lines.toList

def huntTextOf (svc : Service) (g : svc.Gens) (cases : Nat)
    (describe : Scenario svc → Violation → String) : Except String String :=
  match huntSeedN svc g svc.invariants cases 1 with
  | (some (sc, v), _) => .ok (describe sc v)
  | (none, 0) => .error s!"no scenario could be drawn in {cases} tries: the config's \
      generator never satisfied its rules"
  | (none, n) => .ok s!"no invariant broke in {n} scenarios"

/-! ## The clock

A service with a clock (`Service.clock`) is hunted as `ticking`: between its
operations the clock moves by one of the clock's steps, so states that only
time reaches (a day that begins again, an item due again) are hunted too. -/

/-- `svc` with an operation `.inr d` more: the clock moves `d` seconds. -/
def _root_.LeanGoSpec.Service.ticking (svc : Service) (c : Clock svc.State) : Service :=
  let _ := svc.configApi
  let _ := svc.opApi
  let _ := svc.errorApi
  { name := svc.name
    Config := svc.Config
    State := svc.State
    init := svc.init
    Op := svc.Op ⊕ Nat
    Resp := fun | .inl op => svc.Resp op | .inr _ => Unit
    Error := svc.Error
    step := fun s op => match op with
      | .inl op => svc.step s op
      | .inr d => .ok (c.advance s d, ())
    invariants := svc.invariants
    tables := svc.tables
    clock := some c
    opApi := { enc := fun | .inl op => Api.enc op
                          | .inr d => Json.mkObj [(tagKey, "advance"), ("seconds", toJson d)],
               dec := fun _ => .error (.shape "a ticking operation is not decoded") }
    respApi := fun | .inl op => svc.respApi op | .inr _ => inferInstanceAs (Api Unit)
    Choice := fun | .inl op => svc.Choice op | .inr _ => Unit
    stepWith := svc.stepWith.map fun f s op ch => match op, ch with
      | .inl op, ch => f s op ch
      | .inr d, () => some (.ok (c.advance s d, ()))
    candidates := fun s op => match op with
      | .inl op => svc.candidates s op
      | .inr _ => [()]
    reveal := fun op r => match op with
      | .inl op => svc.reveal op r
      | .inr _ => none
    choiceApi := fun | .inl op => svc.choiceApi op | .inr _ => inferInstanceAs (Api Unit)
    answerEq := fun | .inl op => svc.answerEq op | .inr _ => fun _ _ => true
    errorEq := svc.errorEq
    checkWith := svc.checkWith.map fun f s op out => match op, out with
      | .inl op, out => f s op out
      | .inr d, _ => some (c.advance s d) }

/-- The generators of `svc.ticking c`: `svc`'s operations, and one time in four
before one of them, the clock moving by one of `c.steps`. -/
def withTicks {svc : Service} (g : svc.Gens) (c : Clock svc.State) : (svc.ticking c).Gens :=
  let steps := if c.steps.isEmpty then #[Time.minute] else c.steps.toArray
  let tick : Gen Nat := do
    let i ← genNatUpTo (steps.size - 1)
    return steps[i]!
  let lift : svc.Op → (svc.ticking c).Op := .inl
  { config := g.config
    op := ⟨fun rows => do
        if (← genNatUpTo 3) == 0 then return .inr (← tick) else return lift (← g.op.genWith rows),
      fun f op => match op with
        | .inl o => .inl (g.op.mapRefs f o)
        | .inr d => .inr d⟩
    ops := fun rows cfg => do
      let xs ← g.ops rows cfg
      let mut out : Array (svc.ticking c).Op := #[]
      for x in xs do
        if (← genNatUpTo 3) == 0 then out := out.push (.inr (← tick))
        out := out.push (lift x)
      return out.toList
    mapCalls := fun f op => match op with
      | .inl o => .inl (g.mapCalls f o)
      | .inr d => .inr d
    callRange := g.callRange }

/-- The hunt of a service without a clock, with its choices if it has any. -/
def huntTextNoClock (svc : Service) (g : svc.Gens) (cases : Nat) : Except String String :=
  if svc.stepWith.isSome then huntTextOf svc.chooser (withChoices g) cases (reportChosen svc)
  else huntTextOf svc g cases (report svc)

/-- What `#hunt` prints: a service with choices is hunted with its choices, and
one with a clock with the clock moving. -/
def huntText (svc : Service) (g : svc.Gens) (cases : Nat) : Except String String :=
  match svc.clock with
  | some c => huntTextNoClock (svc.ticking c) (withTicks g c) cases
  | none => huntTextNoClock svc g cases

/-! ## Deriving the generators -/

section Derive

open Elab Command Term Meta Gen

/-- The `Gen` term for a field of type `ty`; `hi` is how far an entity's `Nat`
field is drawn. Any other `Nat` comes from `HuntGen Nat` (`0..smallNat`). -/
def fieldGen (rows : Ident) (ty : Expr) (hi : Option Nat) (edge : Option Nat := none) :
    TermElabM Term := do
  match ty.getAppFnArgs, hi, edge with
  | (``Ref, #[row]), _, _ =>
    match row.getAppFn.constName? with
    | some n => `(LeanGoSpec.Hunt.genRefIn $rows $(quote n.toString))
    | none => `(LeanGoSpec.Hunt.genRef)
  | (``Nat, #[]), some hi, some b => `(LeanGoSpec.Hunt.genNatNear $(quote hi) $(quote b))
  | (``Nat, #[]), some hi, none => `(LeanGoSpec.Hunt.genNatUpTo $(quote hi))
  | (``List, #[_]), some _, some b => `(LeanGoSpec.Hunt.genListNear $rows $(quote b))
  | _, _, _ => `(LeanGoSpec.Hunt.HuntGen.genWith $rows)

def fieldMap (f : Ident) (ty : Expr) (x : Term) : TermElabM Term := do
  match ty.getAppFnArgs with
  | (``Ref, #[_]) => `(⟨$f ($x).idx⟩)
  | _ => `(LeanGoSpec.Hunt.HuntGen.mapRefs $f $x)

def mkHuntGenInstance (n : Name) : TermElabM Command := do
  let env ← getEnv
  let tyId := mkIdent n
  let f := mkIdent `f
  let x := mkIdent `x
  let rows := mkIdent `rows
  if isStructure env n then
    let ctor := getStructureCtor env n
    let (data, rules) ← forallTelescopeReducing ctor.type fun xs _ => do
      let mut data := #[]
      let mut rules := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        if ← isProp d.type then
          if let .ok p ← PExpr.parse d.type then
            rules := rules.push { field := d.userName, text := "", expr := p : LeanGoSpec.Gen.GoRule }
        else data := data.push (d.userName, d.type)
      return (data, rules)
    let isEntity ← LeanGoSpec.Derive.isEntity n
    let vars : Array Ident := data.map fun (fld, _) => mkIdent (Name.mkSimple s!"f_{fld}")
    let gens ← data.mapM fun (fld, ty) => do
      if isEntity then
        -- A list's edge is its length bound, up to 20 (as in the Go tests): a
        -- longer list's elements would mostly decide, and it is slow to draw.
        let edge := if ty.isAppOf ``List then
            (LeanGoSpec.Gen.upperBound fld (LeanGoSpec.Gen.byLength rules)).filter (· ≤ 20)
          else LeanGoSpec.Gen.edgeBound fld rules
        fieldGen rows ty (some (LeanGoSpec.Gen.drawBound fld rules)) edge
      else fieldGen rows ty none
    if isEntity then
      let validate := mkIdent (n ++ `validate)
      `(instance : LeanGoSpec.Hunt.HuntGen $tyId where
          genWith := fun $rows => LeanGoSpec.Hunt.genValid do
            $[let $vars:ident ← $gens:term]*
            return $validate $vars*)
    else
      let maps ← data.mapM fun (fld, ty) => do fieldMap f ty (← `($x.$(mkIdent fld)))
      let fields := data.map fun (fld, _) => mkIdent fld
      `(instance : LeanGoSpec.Hunt.HuntGen $tyId where
          genWith := fun $rows => do
            $[let $vars:ident ← $gens:term]*
            return { $[$fields:ident := $vars],* }
          mapRefs := fun $f $x => { $[$fields:ident := $maps],* })
  else
    let ind ← getConstInfoInduct n
    let alts ← ind.ctors.toArray.mapM fun c => do
      let info ← getConstInfoCtor c
      forallTelescopeReducing info.type fun xs _ => do
        let args ← xs.mapM fun x => do
          let d ← x.fvarId!.getDecl
          return ((mkIdent (Name.mkSimple s!"a_{d.userName}") : Ident), d.type)
        let gens ← args.mapM fun (_, ty) => fieldGen rows ty none
        let vars : Array Ident := args.map (·.1)
        let gen ← `(do
          $[let $vars:ident ← $gens:term]*
          return $(mkIdent c):ident $vars*)
        let maps ← args.mapM fun (v, ty) => fieldMap f ty v
        let alt ← `(Lean.Parser.Term.matchAltExpr| | @$(mkIdent c):ident $vars:ident* =>
          @$(mkIdent c):ident $maps*)
        return (gen, alt)
    let gens := alts.map (·.1)
    let mapAlts := alts.map (·.2)
    `(instance : LeanGoSpec.Hunt.HuntGen $tyId where
        genWith := fun $rows => do
          let gs : Array (Plausible.Gen $tyId) := #[$[$gens],*]
          let i ← LeanGoSpec.Hunt.genNatUpTo (gs.size - 1)
          gs[i]!
        mapRefs := fun $f $x => match $x:ident with $mapAlts:matchAlt*)

/-- The named types reached from `tys`, dependencies first. -/
partial def reachable (tys : Array Expr) : MetaM (Array Name) := do
  let mut out := #[]
  for ty in tys do out ← go ty [] out
  return out
where
  /-- `path`: the types being visited, so a recursive type is an error instead of a loop. -/
  go (ty : Expr) (path : List Name) (acc : Array Name) : MetaM (Array Name) := do
    match ty.getAppFnArgs with
    | (``Ref, _) | (``Nat, _) | (``Int, _) | (``String, _) | (``Bool, _) | (``PUnit, _) | (``Echo, _)
    | (``Unit, _) => return acc
    | (``List, #[a]) | (``Option, #[a]) | (``Optional, #[a]) => go a path acc
    | (n, #[]) =>
      if acc.contains n then return acc
      if path.contains n then throwError "derive_hunt_gens: {n} is recursive"
      let some (.inductInfo ind) := (← getEnv).find? n | throwError "derive_hunt_gens: {n}"
      let mut acc := acc
      for c in ind.ctors do
        let info ← getConstInfoCtor c
        let argTys ← forallTelescopeReducing info.type fun xs _ =>
          xs.filterMapM fun x => do
            let t ← inferType x
            return if ← isProp t then none else some t
        for t in argTys do acc ← go t (n :: path) acc
      return acc.push n
    | _ => throwError "derive_hunt_gens: no generator for {ty}"

/-- The config and operation types of `svc`, a `Service` or a `CallingService`. -/
def serviceTypes (svc : Name) : MetaM (Expr × Expr) := do
  let some info := (← getEnv).find? svc | throwError "unknown constant {svc}"
  let (config, op) := if info.type.isConstOf ``CallingService
    then (``CallingService.Config, ``CallingService.Op) else (``Service.Config, ``Service.Op)
  let field (f : Name) := whnfD (mkApp (Lean.mkConst f) (Lean.mkConst svc))
  return (← field config, ← field op)

/-- `derive_hunt_gens svc`: generators for every type `svc`'s config and operations reach. -/
elab "derive_hunt_gens " svc:ident : command => do
  let names ← liftTermElabM do
    let (config, op) ← serviceTypes svc.getId
    reachable #[config, op]
  for n in names do
    unless ← liftTermElabM (do
        return (← synthInstance? (mkApp (Lean.mkConst ``HuntGen) (Lean.mkConst n))).isSome) do
      elabCommand (← liftTermElabM (mkHuntGenInstance n))

/-- `hunt_gens% svc : svc.Gens`, from the instances `derive_hunt_gens` made. -/
elab "hunt_gens% " svc:ident : term => do
  let (config, op) ← serviceTypes svc.getId
  let inst (ty : Expr) := do
    Term.exprToSyntax (← synthInstance (mkApp (Lean.mkConst ``HuntGen) ty))
  let c ← inst config
  let o ← inst op
  Term.elabTerm (← `(({ config := $c, op := $o } : LeanGoSpec.Hunt.Gens _ _))) none

end Derive

end LeanGoSpec.Hunt

namespace LeanGoSpec.Hunt

open Lean Elab Command

/-- `#hunt svc [with gens] [cases n]`: run `n` (1000) scenarios and print the
shrunk counterexample of the first invariant that breaks. -/
syntax "#hunt " term:max (" with " term:max)? (&" cases " num)? : command

macro_rules
  | `(#hunt $svc $[with $g]? $[cases $n]?) => do
    let g ← match g with
      | some g => pure g
      | none => match svc with
        | `($id:ident) => `(hunt_gens% $id)
        | _ => Macro.throwError "#hunt: give the generators with `with` for a service that is not a constant"
    let n := n.getD (Syntax.mkNumLit "1000")
    `(#eval do IO.println (← IO.ofExcept (LeanGoSpec.Hunt.huntText $svc $g $n)))

end LeanGoSpec.Hunt
