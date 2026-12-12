package reservation

import "flag"

// Compose experiment only: with -compose.invariantsOnly the spec test does not
// compare with the composed model and checks J1..J3 alone, to measure how much
// the composed model adds over "the payment model as a mock + invariants".
var invariantsOnly = flag.Bool("compose.invariantsOnly", false, "check only J1..J3, not the composed model")
