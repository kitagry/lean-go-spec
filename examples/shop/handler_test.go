package shop

import (
	"os"

	"github.com/kitagry/lean-go-spec/go/lgs"
)

func newTestHandler(_ *lgs.Case, payment PaymentClient) Handler {
	// go test keys its result cache only on environment variables read while a
	// test runs, and bugs_test.go reads RESERVATION_BUG in init, which it does
	// not see. Without this read, `RESERVATION_BUG=<name> go test` replays a
	// cached bug-free pass and the bug looks undetected.
	_ = os.Getenv("RESERVATION_BUG")
	return NewMemory(payment)
}
