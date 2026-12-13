import Shop
import LeanGoSpec.ServeSystem

def main : IO UInt32 :=
  LeanGoSpec.serveSystem Examples.Shop.shop (spec_hash% Shop)
