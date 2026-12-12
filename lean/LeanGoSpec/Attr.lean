import Lean

/-! Tags the codegen looks for. -/

namespace LeanGoSpec

open Lean

initialize apiServiceAttr : TagAttribute ←
  registerTagAttribute `api_service "a `LeanGoSpec.Service` to generate Go code for"

initialize apiSystemAttr : TagAttribute ←
  registerTagAttribute `api_system "a `LeanGoSpec.System`: the Go tests check its invariants"

end LeanGoSpec
