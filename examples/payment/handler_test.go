package payment

import (
	"os"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestHandler(*lgs.Case) Handler {
	// go test keys its result cache only on environment variables read while a
	// test runs, and bugs_test.go reads PAYMENT_BUG in init, which it does not
	// see. Without this read, `PAYMENT_BUG=<name> go test` replays a cached
	// bug-free pass and the bug looks undetected.
	_ = os.Getenv("PAYMENT_BUG")
	return NewMemory()
}
