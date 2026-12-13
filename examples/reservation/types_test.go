package reservation

import (
	"encoding/json/v2"
	"errors"
	"testing"
)

func TestNewSeatsChecksEachRule(t *testing.T) {
	for _, tc := range []struct {
		in   uint32
		rule string
	}{
		{0, "hpos: 1 ≤ val"},
		{11, "hmax: val ≤ maxSeats"},
	} {
		_, err := NewSeats(tc.in)
		var verr *ValidationError
		if !errors.As(err, &verr) || verr.Rule != tc.rule || verr.Type != "Seats" {
			t.Errorf("NewSeats(%d) = %v, want a ValidationError for %q", tc.in, err, tc.rule)
		}
	}
	s, err := NewSeats(MaxSeats)
	if err != nil || s.Val() != 10 {
		t.Errorf("NewSeats(MaxSeats) = %v, %v", s, err)
	}
}

func TestViewJSONMatchesLean(t *testing.T) {
	s, _ := NewSeats(3)
	got, err := json.Marshal(ReservationView{ID: 1, Seats: s, Status: StatusConfirmed})
	if err != nil {
		t.Fatal(err)
	}
	// The form Examples.Reservation's `deriving Api` writes. Lean sorts keys and Go
	// keeps field order; they agree here only because the fields are in key order.
	if want := `{"id":1,"seats":3,"status":"confirmed"}`; string(got) != want {
		t.Errorf("got %s, want %s", got, want)
	}
	var v ReservationView
	if err := json.Unmarshal([]byte(`{"id":1,"seats":11,"status":"confirmed"}`), &v); err == nil {
		t.Errorf("decoding 11 seats succeeded: %+v", v)
	}
}

func TestAPIError(t *testing.T) {
	var err error = ErrSoldOut
	if err.Error() != "soldOut" || !errors.Is(err, ErrSoldOut) {
		t.Errorf("ErrSoldOut = %v", err)
	}
	if _, err := NewCapacity(MaxCapacity + 1); err == nil {
		t.Error("NewCapacity accepted more than MaxCapacity")
	}
}

func TestEnumRejectsUnknownValue(t *testing.T) {
	var s Status
	if err := json.Unmarshal([]byte(`"nope"`), &s); err == nil {
		t.Errorf("decoding an unknown Status succeeded: %q", s)
	}
	if err := json.Unmarshal([]byte(`"refunded"`), &s); err != nil || s != StatusRefunded {
		t.Errorf("decoding refunded = %q, %v", s, err)
	}
}
