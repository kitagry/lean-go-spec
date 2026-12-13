package store

import (
	"fmt"
	"os"
)

func init() {
	injectedBug = os.Getenv("ORDER_BUG")
	switch injectedBug {
	case "", "noRefundOnStockOut", "newKeyPerRetry", "timeoutIsFailure", "cancelOnlyStock":
	default:
		// A typo would otherwise run the bug-free service and look like an undetected bug.
		panic(fmt.Sprintf("unknown ORDER_BUG %q", injectedBug))
	}
}
