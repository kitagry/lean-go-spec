import Store
import LeanGoSpec.Serve

/-- The caller alone (its `send` without the calls), for the HTTP test of its decoding. -/
def main : IO UInt32 :=
  LeanGoSpec.serve Examples.Store.store.caller.toService (spec_hash% Store)
