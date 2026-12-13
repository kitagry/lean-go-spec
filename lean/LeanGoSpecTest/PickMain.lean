import LeanGoSpecTest.Pick
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Pick.service (spec_hash% LeanGoSpecTest.Pick)
