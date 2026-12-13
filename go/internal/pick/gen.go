// Package pick is generated from lean/LeanGoSpecTest/Pick.lean: a service whose
// answer the spec does not fix (next shows any item that can be shown), to
// check the codegen's tests for such specs.
package pick

//go:generate sh -c "cd ../../../lean && lake build LeanGoSpecTest lean-go-spec pick-model && lake exe lean-go-spec gen LeanGoSpecTest.Pick --out ../go/internal/pick --go-package pick"
