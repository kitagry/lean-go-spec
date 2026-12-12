package reservation

// Experiment only (compose's bugs, now against the generated test): bugs
// planted on purpose to see whether the spec tests catch them. Select one with
// RESERVATION_BUG=<name>; only test code reads it.
//
//   - newKeyPerRetry: every retry inside one Confirm uses a fresh idempotency key (hole a).
//   - newKeyPerConfirm: a Confirm that resumes an unknown charge uses a fresh key (hole b).
//   - refundSkipsUnknown: Refund on a charge with unknown outcome assumes nothing
//     was charged and skips the payment service (hole c, on the caller's side).
//   - pendingOnTimeout: after the last timeout the reservation goes back to
//     pending, as if `paying` were not persisted.
var injectedBug string
