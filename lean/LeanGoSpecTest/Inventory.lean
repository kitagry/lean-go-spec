import Examples.Inventory
import LeanGoSpec.Serve
import LeanGoSpec.Hunt

/-! The stock example: a config that creates rows, and `Ref`s inside a list argument. -/

open LeanGoSpec LeanGoSpec.Hunt Examples.Inventory

namespace InventoryTest

def replies (lines : List String) : List String :=
  (lines.foldl (fun (st, out) l =>
    let (st', r) := handleLine service "h" st l
    (st', out ++ [r.compress])) ((none : Option service.State), [])).2

-- The reset answers the rows the config created, so the tests can refer to them.
#guard replies ["{\"$reset\":[2,3]}"] ==
  ["{\"ok\":{\"Examples.Inventory.Hold\":0,\"Examples.Inventory.Item\":2}}"]
-- All lines or none; the same key answers the first outcome.
#guard (replies [
    "{\"$reset\":[2,3]}",
    "{\"$tag\":\"reserve\",\"key\":{\"order\":0,\"attempt\":0},\"lines\":[{\"sku\":1,\"qty\":3},{\"sku\":0,\"qty\":3}]}",
    "{\"$tag\":\"item\",\"sku\":1}",
    "{\"$tag\":\"reserve\",\"key\":{\"order\":1,\"attempt\":0},\"lines\":[{\"sku\":1,\"qty\":3}]}",
    "{\"$tag\":\"reserve\",\"key\":{\"order\":0,\"attempt\":0},\"lines\":[]}",
    "{\"$tag\":\"reserve\",\"key\":{\"order\":2,\"attempt\":0},\"lines\":[{\"sku\":2,\"qty\":1}]}",
    "{\"$tag\":\"release\",\"key\":{\"order\":1,\"attempt\":0}}",
    "{\"$tag\":\"item\",\"sku\":1}"]).drop 1 ==
  ["{\"ok\":\"outOfStock\"}", "{\"ok\":{\"id\":1,\"initial\":3,\"left\":3}}", "{\"ok\":\"held\"}",
   "{\"ok\":\"outOfStock\"}", "{\"error\":\"notFound\"}", "{\"ok\":\"released\"}",
   "{\"ok\":{\"id\":1,\"initial\":3,\"left\":3}}"]

derive_hunt_gens Examples.Inventory.service

def gens : service.Gens := hunt_gens% Examples.Inventory.service

#guard (huntSeed (withHoles { releaseTwice := true }) gens
  ((withHoles {}).invariants.filter (·.name == "V1 stockConserved")) 1000 1).isSome
#guard (huntSeed service gens service.invariants 1000 1).isNone

-- `#hunt` itself elaborates and prints the result.
/-- info: no invariant broke in 1000 scenarios -/
#guard_msgs in
#hunt Examples.Inventory.service

end InventoryTest
