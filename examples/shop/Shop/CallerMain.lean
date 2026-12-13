import Shop
import LeanGoSpec.Serve

/-- The caller alone (its `send` without the calls), for the HTTP test of its decoding. -/
def main : IO UInt32 :=
  LeanGoSpec.serve Examples.Shop.shop.caller.toService (spec_hash% Shop)
