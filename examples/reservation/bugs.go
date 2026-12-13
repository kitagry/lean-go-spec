package reservation

// Experiment only (phase 0 bugs, now against the generated test): bugs planted on purpose to see whether the spec
// tests catch them. Select one with RESERVATION_BUG=<name> when running tests.
// Only test code sets this (bugs_test.go), so a production binary never
// changes behavior because of the environment.
var injectedBug string

// hasRoom: bug "offByOne" rejects a confirm that fills the capacity exactly.
func hasRoom(seatsAfter, capacity uint32) bool {
	if injectedBug == "offByOne" {
		return seatsAfter < capacity
	}
	return seatsAfter <= capacity
}

// canCancel: bug "cancelConfirmed" lets a confirmed reservation be cancelled.
func canCancel(s Status) bool {
	if injectedBug == "cancelConfirmed" {
		return s == StatusPending || s == StatusConfirmed
	}
	return s == StatusPending
}

// countsAgainstCapacity: bug "refundKeepsSeats" keeps holding a refunded
// reservation's seats, so later confirms are sold out too early.
func countsAgainstCapacity(s Status) bool {
	if injectedBug == "refundKeepsSeats" {
		return s == StatusConfirmed || s == StatusRefunded
	}
	return s == StatusConfirmed
}

// refundedStatus: bug "refundToCancelled" records a refund as a cancellation.
func refundedStatus() Status {
	if injectedBug == "refundToCancelled" {
		return StatusCancelled
	}
	return StatusRefunded
}

// soldOutStatus: bug "soldOutAs422" answers a sold-out confirm with
// 422 (as an invalid transition) instead of 409, in the REST server only.
func soldOutStatus() int {
	if injectedBug == "soldOutAs422" {
		return 422
	}
	return 409
}
