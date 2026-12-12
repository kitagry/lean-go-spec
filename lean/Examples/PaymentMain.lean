import Examples.Payment
import LeanGoSpec.Serve

def main : IO UInt32 :=
  LeanGoSpec.serve Examples.Payment.service (spec_hash% Examples.Payment)
