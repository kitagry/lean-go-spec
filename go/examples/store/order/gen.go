// Package order is the order service of phase 2, a caller of the stock and
// payment services, generated from lean/Examples/Store.lean.
package order

//go:generate sh -c "cd ../../../../lean && lake build Examples lean-go-spec store-model inventory-model payment-model && lake exe lean-go-spec gen Examples.Store --out ../go/examples/store/order --go-package order --callee inventory=../go/examples/inventory --callee payment=../go/examples/payment"
