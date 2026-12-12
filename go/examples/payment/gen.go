// Package payment is the payment service of the compose experiment, generated
// from lean/Examples/Payment.lean.
package payment

//go:generate sh -c "cd ../../../lean && lake build Examples lean-go-spec payment-model && lake exe lean-go-spec gen Examples.Payment --out ../go/examples/payment --go-package payment"
