package reservation

import (
	"context"
	"sync"
)

// MemoryHandler is the hand-written implementation of Handler, kept in memory.
type MemoryHandler struct {
	mu           sync.Mutex
	capacity     Capacity
	reservations []reservation
}

type reservation struct {
	seats  Seats
	status Status
}

var _ Handler = (*MemoryHandler)(nil)

func NewMemoryHandler(c Capacity) *MemoryHandler {
	return &MemoryHandler{capacity: c}
}

func (h *MemoryHandler) Create(_ context.Context, seats Seats) (ReservationID, error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	h.reservations = append(h.reservations, reservation{seats: seats, status: StatusPending})
	return ReservationID(len(h.reservations) - 1), nil
}

func (h *MemoryHandler) Confirm(_ context.Context, id ReservationID) error {
	h.mu.Lock()
	defer h.mu.Unlock()
	r, err := h.find(id)
	if err != nil {
		return err
	}
	if r.status != StatusPending {
		return ErrInvalidTransition
	}
	if !hasRoom(h.confirmedSeats()+r.seats.Val(), h.capacity.Val()) {
		return ErrSoldOut
	}
	r.status = StatusConfirmed
	return nil
}

func (h *MemoryHandler) Cancel(_ context.Context, id ReservationID) error {
	h.mu.Lock()
	defer h.mu.Unlock()
	r, err := h.find(id)
	if err != nil {
		return err
	}
	if !canCancel(r.status) {
		return ErrInvalidTransition
	}
	r.status = StatusCancelled
	return nil
}

func (h *MemoryHandler) Refund(_ context.Context, id ReservationID) error {
	h.mu.Lock()
	defer h.mu.Unlock()
	r, err := h.find(id)
	if err != nil {
		return err
	}
	if r.status != StatusConfirmed {
		return ErrInvalidTransition
	}
	r.status = refundedStatus()
	return nil
}

func (h *MemoryHandler) Get(_ context.Context, id ReservationID) (ReservationView, error) {
	h.mu.Lock()
	defer h.mu.Unlock()
	r, err := h.find(id)
	if err != nil {
		return ReservationView{}, err
	}
	return ReservationView{ID: id, Seats: r.seats.Val(), Status: r.status}, nil
}

func (h *MemoryHandler) find(id ReservationID) (*reservation, error) {
	// uint64 because int(id) wraps negative on 32-bit platforms and would pass the check.
	if uint64(id) >= uint64(len(h.reservations)) {
		return nil, ErrNotFound
	}
	return &h.reservations[id], nil
}

func (h *MemoryHandler) confirmedSeats() uint32 {
	var sum uint32
	for _, r := range h.reservations {
		if countsAgainstCapacity(r.status) {
			sum += r.seats.Val()
		}
	}
	return sum
}
