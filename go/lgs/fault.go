package lgs

import (
	"errors"

	"pgregory.net/rapid"
)

// Fault is what the network does to one call between a caller and a callee.
// The five kinds are compose's, and every call of every API can get any of them.
type Fault string

const (
	FaultNone            Fault = "none"
	FaultLostBeforeApply Fault = "lostBeforeApply"
	FaultLostAfterApply  Fault = "lostAfterApply"
	// FaultDelayed holds the request: the caller times out, and the callee
	// applies it later, when the test runs DeliverHeld.
	FaultDelayed    Fault = "delayed"
	FaultDuplicated Fault = "duplicated"
)

// No fault is drawn more often, so that runs also get far enough to refund.
var faults = []Fault{FaultNone, FaultNone, FaultNone, FaultLostBeforeApply, FaultLostAfterApply, FaultDelayed, FaultDuplicated}

// ErrTimeout is what a caller sees when the reply does not come back: it is
// not one of the callee's spec errors, so the outcome is unknown.
var ErrTimeout = errors.New("lgs: timeout (injected)")

// Net is the network between a caller and a callee for one rapid run.
type Net struct {
	t      *rapid.T
	held   []func()
	Faults []Fault
}

func NewNet(t *rapid.T) *Net { return &Net{t: t} }

// Call runs do, the call to the callee, through a fault rapid picks. An error
// from do that isSpecErr does not accept means the callee (a model process)
// misbehaved, and fails the test.
func Call[T any](n *Net, isSpecErr func(error) bool, do func() (T, error)) (T, error) {
	var zero T
	apply := func() (T, error) {
		v, err := do()
		if err != nil && !isSpecErr(err) {
			n.t.Fatalf("callee: %v", err)
		}
		return v, err
	}
	f := rapid.SampledFrom(faults).Draw(n.t, "fault")
	n.Faults = append(n.Faults, f)
	switch f {
	case FaultLostBeforeApply:
		return zero, ErrTimeout
	case FaultLostAfterApply:
		_, _ = apply()
		return zero, ErrTimeout
	case FaultDelayed:
		n.held = append(n.held, func() { _, _ = apply() })
		return zero, ErrTimeout
	case FaultDuplicated:
		_, _ = apply()
		return apply()
	default:
		return apply()
	}
}

// DeliverHeld applies one delayed request, if there is one. Its reply is
// dropped: the caller stopped waiting long ago.
func (n *Net) DeliverHeld(t *rapid.T) {
	if len(n.held) == 0 {
		return
	}
	i := rapid.IntRange(0, len(n.held)-1).Draw(t, "held")
	apply := n.held[i]
	n.held = append(n.held[:i], n.held[i+1:]...)
	apply()
}
