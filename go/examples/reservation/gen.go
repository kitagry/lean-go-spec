// Package reservation is the phase 0 reservation service generated from
// lean/Examples/Reservation.lean.
package reservation

//go:generate sh -c "cd ../../../lean && lake build Examples lean-go-spec reservation-model && lake exe lean-go-spec gen Examples.Reservation --out ../go/examples/reservation --go-package reservation"
