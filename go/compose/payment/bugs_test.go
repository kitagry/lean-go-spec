package payment

import (
	"fmt"
	"os"
)

func init() {
	injectedBug = os.Getenv("PAYMENT_BUG")
	switch injectedBug {
	case "", "refundUnknownNotFound", "refundForgetsKey":
	default:
		// A typo would otherwise run the bug-free service and look like an undetected bug.
		panic(fmt.Sprintf("unknown PAYMENT_BUG %q", injectedBug))
	}
}
