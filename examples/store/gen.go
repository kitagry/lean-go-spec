// Package store is the order service of phase 2, a caller of the stock and
// payment services, generated from Store.lean.
package store

//go:generate ../gen.sh Store store store store-model store-caller-model inventory-model payment-model -- --callee inventory=inventory --callee payment=payment
