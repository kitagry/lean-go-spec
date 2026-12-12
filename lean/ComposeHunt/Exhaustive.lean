import Compose
open Compose

/-! Breadth-first search over every event sequence from a small alphabet, for the
shortest run that breaks an invariant. Bounded by length, not by state. -/

/-- One reservation and a network of at most three messages is enough for all
three holes; bigger alphabets only make the search slower. -/
def alphabet : List Event :=
  [.user (.create 1), .user (.confirm 0), .user (.cancel 0), .user (.refund 0),
   .deliver 0, .deliver 1, .deliver 2, .drop 0, .drop 1, .dup 0, .retry 0, .crash 0]

/-- Shortest event sequence (up to `maxLen`) whose last state fails `p`, and the
number of sequences tried. Earlier prefixes passed, so the violation is new. -/
partial def shortest (h : Holes) (p : State → Bool) (maxLen : Nat) :
    Option (List Event) × Nat := Id.run do
  let mut frontier : Array (List Event × State) := #[([], .init)]
  let mut tried := 0
  for len in [0:maxLen] do
    -- The last level is only checked: keeping it would hold the largest
    -- frontier in memory for nothing.
    let last := len + 1 == maxLen
    let mut next := #[]
    for (evs, s) in frontier do
      for e in alphabet do
        tried := tried + 1
        let s' := (step h s e).1
        if !p s' then return (some (evs ++ [e]), tried)
        if !last then next := next.push (evs ++ [e], s')
    frontier := next
  return (none, tried)
