package lgs

import (
	"errors"
	"testing"

	"pgregory.net/rapid"
)

// Each fault applies the call the number of times it should, and a call whose
// reply is lost answers ErrTimeout.
func TestNetFaults(t *testing.T) {
	rapid.Check(t, func(t *rapid.T) {
		n := NewNet(t)
		applied := 0
		got, err := Call(n, func(error) bool { return true }, func() (int, error) {
			applied++
			return 7, nil
		})
		switch f := n.Faults[len(n.Faults)-1]; f {
		case FaultNone:
			if applied != 1 || err != nil || got != 7 {
				t.Fatalf("%s: applied %d, got %d, %v", f, applied, got, err)
			}
		case FaultLostBeforeApply, FaultDelayed:
			if applied != 0 || !errors.Is(err, ErrTimeout) {
				t.Fatalf("%s: applied %d, %v", f, applied, err)
			}
			n.DeliverHeld(t)
			if want := map[Fault]int{FaultLostBeforeApply: 0, FaultDelayed: 1}[f]; applied != want {
				t.Fatalf("%s: applied %d after DeliverHeld, want %d", f, applied, want)
			}
		case FaultLostAfterApply:
			if applied != 1 || !errors.Is(err, ErrTimeout) {
				t.Fatalf("%s: applied %d, %v", f, applied, err)
			}
		case FaultDuplicated:
			if applied != 2 || err != nil || got != 7 {
				t.Fatalf("%s: applied %d, got %d, %v", f, applied, got, err)
			}
		default:
			t.Fatalf("unknown fault %s", f)
		}
	})
}
