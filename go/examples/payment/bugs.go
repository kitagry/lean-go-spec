package payment

// Experiment only (compose's bugs, now against the generated test): bugs
// planted on purpose to see whether the spec tests catch them. Select one with
// PAYMENT_BUG=<name>; only test code reads it.
//
//   - refundUnknownNotFound: a refund of an unknown key records nothing (hole c).
//   - refundForgetsKey: a refund deletes the ledger entry, so the same key can charge again.
var injectedBug string
