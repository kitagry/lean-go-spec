package store

import (
	"os"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestHandler(_ *lgs.Case, inventory InventoryClient, payment PaymentClient) Handler {
	// go test keys its result cache only on environment variables read while a
	// test runs, and bugs_test.go reads ORDER_BUG in init, which it does not
	// see. Without this read, `ORDER_BUG=<name> go test` replays a cached
	// bug-free pass and the bug looks undetected.
	_ = os.Getenv("ORDER_BUG")
	return NewMemory(inventory, payment)
}
