import LeanGoSpecTest.Fixture
import LeanGoSpec.Serve

def main : IO UInt32 :=
  LeanGoSpec.serve Fixture.service (spec_hash% LeanGoSpecTest.Fixture)
