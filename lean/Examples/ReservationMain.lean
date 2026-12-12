import Examples.Reservation
import LeanGoSpec.Serve

def main : IO UInt32 :=
  LeanGoSpec.serve Examples.Reservation.service (spec_hash% Examples.Reservation)
