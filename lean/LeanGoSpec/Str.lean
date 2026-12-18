/-!
String functions an entity's rules may use, defined the way Go's standard
library defines them, so a rule means the same on both sides (Lean's
`String.trim` drops only ASCII whitespace; Go's `strings.TrimSpace` drops
Unicode's).
-/

namespace LeanGoSpec.Str

/-- Go's `unicode.IsSpace`: the ASCII spaces, U+0085, U+00A0, and Unicode's
space separators (category Z). -/
def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0B' || c == '\x0C' || c == '\r' ||
  c.toNat == 0x85 || c.toNat == 0xA0 || c.toNat == 0x1680 ||
  (0x2000 ≤ c.toNat && c.toNat ≤ 0x200A) ||
  c.toNat == 0x2028 || c.toNat == 0x2029 || c.toNat == 0x202F || c.toNat == 0x205F ||
  c.toNat == 0x3000

/-- `s` without the spaces at either end, as Go's `strings.TrimSpace`. -/
def trim (s : String) : String :=
  String.ofList ((s.toList.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- `s` has none of the characters of `cs`, as Go's `!strings.ContainsAny(s, cs)`. -/
abbrev NoneOf (s cs : String) : Prop := s.toList.all (fun c => !cs.toList.contains c) = true

end LeanGoSpec.Str
