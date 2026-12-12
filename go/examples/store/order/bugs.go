package order

// Experiment only: bugs planted on purpose to see whether the system test
// catches them. Select one with ORDER_BUG=<name>; only test code reads it.
//
//   - noRefundOnStockOut: when the stock is rejected the order fails at once,
//     keeping the charge (hole H1).
//   - newKeyPerRetry: a resend after a timeout uses a fresh idempotency key.
//   - timeoutIsFailure: a charge that times out is taken as rejected, though it
//     may have been applied (hole H3).
//   - cancelOnlyStock: cancelling an order gives the stock back but keeps the charge.
var injectedBug string
