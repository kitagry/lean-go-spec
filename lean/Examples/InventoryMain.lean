import Examples.Inventory
import LeanGoSpec.Serve

def main : IO UInt32 :=
  LeanGoSpec.serve Examples.Inventory.service (spec_hash% Examples.Inventory)
