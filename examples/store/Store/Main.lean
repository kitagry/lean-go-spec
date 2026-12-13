import Store
import LeanGoSpec.ServeSystem

def main : IO UInt32 :=
  LeanGoSpec.serveSystem Examples.Store.store (spec_hash% Store)
