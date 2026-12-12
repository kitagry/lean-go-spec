package paymenttest_test

import (
	"errors"
	"testing"

	"github.com/google/go-cmp/cmp"
	"github.com/kitagry/lean-go-spec/go/examples/payment"
	"github.com/kitagry/lean-go-spec/go/examples/payment/paymenttest"
)

// The Lean model behaves as a payment.Handler: what another service's test
// talks to in place of a hand-written mock.
func TestModelIsAHandler(t *testing.T) {
	var h payment.Handler = paymenttest.Start(t)
	if _, err := h.(*paymenttest.Model).Reset(); err != nil {
		t.Fatal(err)
	}
	ctx := t.Context()
	k := payment.Key{Res: 1, Attempt: 0}
	three, _ := payment.NewAmount(3)
	five, _ := payment.NewAmount(5)
	if got, err := h.Charge(ctx, k, three); err != nil || got != 3 {
		t.Fatalf("Charge = %d, %v", got, err)
	}
	// Same key again: the first result, not a second charge.
	if got, err := h.Charge(ctx, k, five); err != nil || got != 3 {
		t.Fatalf("second Charge = %d, %v", got, err)
	}
	// A refund before its charge voids the key, and the late charge fails.
	late := payment.Key{Res: 2}
	if got, err := h.Refund(ctx, late); err != nil || got != payment.RefundOutcomeVoided {
		t.Fatalf("Refund = %v, %v", got, err)
	}
	if _, err := h.Charge(ctx, late, three); !errors.Is(err, payment.ErrVoided) {
		t.Fatalf("late Charge = %v, want ErrVoided", err)
	}
	ledger, err := h.Ledger(ctx)
	if err != nil {
		t.Fatal(err)
	}
	want := []payment.Entry{
		{Key: k, Amount: 3, Status: payment.EntryStatusCharged},
		{Key: late, Amount: 0, Status: payment.EntryStatusVoided},
	}
	if diff := cmp.Diff(want, ledger); diff != "" {
		t.Errorf("ledger (-want +got):\n%s", diff)
	}
}
