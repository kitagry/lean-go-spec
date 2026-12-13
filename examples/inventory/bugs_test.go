package inventory

import (
	"fmt"
	"os"
)

func init() {
	injectedBug = os.Getenv("INVENTORY_BUG")
	switch injectedBug {
	case "", "partialReserve", "releaseTwice":
	default:
		// A typo would otherwise run the bug-free service and look like an undetected bug.
		panic(fmt.Sprintf("unknown INVENTORY_BUG %q", injectedBug))
	}
}
