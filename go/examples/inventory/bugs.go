package inventory

// Experiment only: bugs planted on purpose to see whether the spec tests catch
// them. Select one with INVENTORY_BUG=<name>; only test code reads it.
//
//   - partialReserve: a line that runs short leaves the lines before it taken.
//   - releaseTwice: releasing a released hold gives its stock back again (the
//     stock side of hole H2).
var injectedBug string
