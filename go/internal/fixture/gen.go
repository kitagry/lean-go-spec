// Package fixture is generated from lean/LeanGoSpecTest/Fixture.lean to test
// the codegen paths the examples do not reach.
package fixture

//go:generate sh -c "cd ../../../lean && lake build LeanGoSpecTest lean-go-spec fixture-model && lake exe lean-go-spec gen LeanGoSpecTest.Fixture --out ../go/internal/fixture --go-package fixture"
