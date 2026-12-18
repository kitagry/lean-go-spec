package inventory

import (
	"os"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestHandler(_ *lgs.Case, config []Stock) Handler {
	// go test keys its result cache only on environment variables read while a
	// test runs, and bugs_test.go reads INVENTORY_BUG in init, which it does not
	// see. Without this read, `INVENTORY_BUG=<name> go test` replays a cached
	// bug-free pass and the bug looks undetected.
	_ = os.Getenv("INVENTORY_BUG")
	return NewMemory(config)
}
