import Lean

/-! Tags the codegen looks for. -/

namespace LeanGoSpec

open Lean

initialize apiServiceAttr : TagAttribute ←
  registerTagAttribute `api_service "a `LeanGoSpec.Service` to generate Go code for"

end LeanGoSpec
