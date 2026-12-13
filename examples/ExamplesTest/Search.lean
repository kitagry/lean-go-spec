import Search
import LeanGoSpec.Check

/-! The search example: its check is written by hand and proved to agree with its spec. -/

open LeanGoSpec Examples.Search

/-- info: Examples.Search.service: checked by hand (checkWith); proved by [Examples.Search.check_iff] -/
#guard_msgs in
#check_spec Examples.Search.service

-- The name resolves as any other, through the opened namespace.
/-- info: Examples.Search.service: checked by hand (checkWith); proved by [Examples.Search.check_iff] -/
#guard_msgs in
#check_spec service

def tagA : ItemDef := ⟨["a"], false, 0, 10⟩
def hiddenA : ItemDef := ⟨["a"], true, 0, 10⟩
def st : State := service.init ⟨[tagA, hiddenA, tagA], 5⟩
def page2 : Page := ⟨0, 2, by decide, by decide, by decide⟩

-- Any order of the two shown hits is allowed; the hidden one never is.
#guard (service.check st (.search "a" page2) (.ok ⟨[⟨2⟩, ⟨0⟩], 2⟩)).isSome
#guard (service.check st (.search "a" page2) (.ok ⟨[⟨0⟩, ⟨2⟩], 2⟩)).isSome
#guard (service.check st (.search "a" page2) (.ok ⟨[⟨0⟩, ⟨1⟩], 2⟩)).isNone
#guard (service.check st (.search "a" page2) (.ok ⟨[⟨0⟩], 2⟩)).isNone
#guard (service.check st (.search "a" page2) (.ok ⟨[⟨0⟩, ⟨2⟩], 3⟩)).isNone
