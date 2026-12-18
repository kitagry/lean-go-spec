import LeanGoSpecTest.Notes
import LeanGoSpec.Serve

def main : IO UInt32 := LeanGoSpec.serve Notes.service (spec_hash% LeanGoSpecTest.Notes)
