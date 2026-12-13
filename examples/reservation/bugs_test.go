package reservation

import (
	"fmt"
	"os"
)

func init() {
	injectedBug = os.Getenv("RESERVATION_BUG")
	switch injectedBug {
	case "", "offByOne", "cancelConfirmed", "refundKeepsSeats", "refundToCancelled", "soldOutAs422":
	default:
		// A typo would otherwise run the bug-free handler and look like an undetected bug.
		panic(fmt.Sprintf("unknown RESERVATION_BUG %q", injectedBug))
	}
}
