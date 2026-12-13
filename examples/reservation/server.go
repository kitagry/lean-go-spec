package reservation

import (
	"context"
	"encoding/json/v2"
	"errors"
	"net/http"
	"strconv"
	"sync"
)

// NewServer serves h as a REST API with routes of its own, unlike the
// generated NewHTTPHandler: what an existing service might look like.
//
//	POST /reservations {"seats":n}          201 n (the new id, counted from 1)
//	POST /reservations/{id}/confirm|cancel|refund   200
//	GET  /reservations/{id}                 200 {"reservation_id":..,"seats":..,"status":..}
//
// Errors: 400 bad input, 404 not found, 409 sold out, 422 invalid transition.
func NewServer(h Handler) http.Handler {
	mux := http.NewServeMux()
	mux.HandleFunc("POST /reservations", func(w http.ResponseWriter, r *http.Request) {
		var req struct {
			Seats uint32 `json:"seats"`
		}
		if err := json.UnmarshalRead(r.Body, &req); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		seats, err := NewSeats(req.Seats)
		if err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		id, err := h.Create(r.Context(), seats)
		if err != nil {
			writeError(w, err)
			return
		}
		w.WriteHeader(http.StatusCreated)
		_ = json.MarshalWrite(w, uint64(id)+1)
	})
	for name, call := range map[string]func(context.Context, ReservationID) error{
		"confirm": h.Confirm, "cancel": h.Cancel, "refund": h.Refund,
	} {
		mux.HandleFunc("POST /reservations/{id}/"+name, func(w http.ResponseWriter, r *http.Request) {
			id, ok := pathID(w, r)
			if !ok {
				return
			}
			if err := call(r.Context(), id); err != nil {
				writeError(w, err)
			}
		})
	}
	mux.HandleFunc("GET /reservations/{id}", func(w http.ResponseWriter, r *http.Request) {
		id, ok := pathID(w, r)
		if !ok {
			return
		}
		v, err := h.Get(r.Context(), id)
		if err != nil {
			writeError(w, err)
			return
		}
		_ = json.MarshalWrite(w, map[string]any{
			"reservation_id": uint64(v.ID) + 1, "seats": v.Seats.Val(), "status": v.Status,
		})
	})
	return mux
}

// pathID reads the id of the path, counted from 1; an id that names no
// reservation is a 404.
func pathID(w http.ResponseWriter, r *http.Request) (ReservationID, bool) {
	n, err := strconv.ParseUint(r.PathValue("id"), 10, 32)
	if err != nil || n == 0 {
		http.Error(w, "no such reservation", http.StatusNotFound)
		return 0, false
	}
	return ReservationID(n - 1), true
}

func writeError(w http.ResponseWriter, err error) {
	status := http.StatusInternalServerError
	switch {
	case errors.Is(err, ErrNotFound):
		status = http.StatusNotFound
	case errors.Is(err, ErrSoldOut):
		status = soldOutStatus()
	case errors.Is(err, ErrInvalidTransition):
		status = http.StatusUnprocessableEntity
	case errors.Is(err, ErrInvalidInput):
		status = http.StatusBadRequest
	}
	http.Error(w, err.Error(), status)
}

// NewResettableServer is NewServer plus POST /reset, which starts it over with
// a fresh Handler for the capacity in the body: a server the generated tests
// can drive from outside (-base-url), resetting it before each case.
func NewResettableServer(newHandler func(Capacity) Handler) http.Handler {
	var (
		mu  sync.RWMutex
		cur = NewServer(newHandler(Capacity{}))
	)
	mux := http.NewServeMux()
	mux.HandleFunc("POST /reset", func(w http.ResponseWriter, r *http.Request) {
		var val uint32
		if err := json.UnmarshalRead(r.Body, &val); err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		c, err := NewCapacity(val)
		if err != nil {
			http.Error(w, err.Error(), http.StatusBadRequest)
			return
		}
		mu.Lock()
		cur = NewServer(newHandler(c))
		mu.Unlock()
	})
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		mu.RLock()
		h := cur
		mu.RUnlock()
		h.ServeHTTP(w, r)
	})
	return mux
}
