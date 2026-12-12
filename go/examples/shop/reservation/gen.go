// Package reservation is the reservation service of the compose experiment, a
// caller of the payment service, generated from lean/Examples/Shop.lean.
package reservation

//go:generate sh -c "cd ../../../../lean && lake build Examples lean-go-spec shop-model payment-model && lake exe lean-go-spec gen Examples.Shop --out ../go/examples/shop/reservation --go-package reservation --callee-out ../go/examples/payment --callee-package payment"
