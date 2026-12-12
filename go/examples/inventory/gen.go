// Package inventory is the stock service of phase 2, generated from
// lean/Examples/Inventory.lean.
package inventory

//go:generate sh -c "cd ../../../lean && lake build Examples lean-go-spec inventory-model && lake exe lean-go-spec gen Examples.Inventory --out ../go/examples/inventory --go-package inventory"
