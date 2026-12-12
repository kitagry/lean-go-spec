package reservation

import "context"

// stub pins the Handler's method set: one method per Op constructor, with the
// argument types of the constructor and the result type of Op.Resp.
type stub struct{}

func (stub) Create(context.Context, Seats) (ReservationID, error) { return 0, nil }
func (stub) Confirm(context.Context, ReservationID) error         { return nil }
func (stub) Cancel(context.Context, ReservationID) error          { return nil }
func (stub) Refund(context.Context, ReservationID) error          { return nil }
func (stub) Get(context.Context, ReservationID) (ReservationView, error) {
	return ReservationView{}, nil
}

var _ Handler = stub{}
