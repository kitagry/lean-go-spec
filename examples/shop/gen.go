// Package shop is the reservation service of the compose experiment, a caller
// of the payment service, generated from Shop.lean.
package shop

//go:generate ../gen.sh Shop shop shop shop-model shop-caller-model payment-model -- --callee payment=payment
