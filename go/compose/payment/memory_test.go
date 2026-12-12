package payment_test

import "github.com/kitagry/lean-go-spec/go/compose/payment"

func newTestService() payment.Service { return payment.NewMemory() }
