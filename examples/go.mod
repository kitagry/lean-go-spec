module github.com/kitagry/lean-go-spec/examples

go 1.27.3

require (
	github.com/google/go-cmp v0.7.0
	github.com/kitagry/lean-go-spec/go v0.0.0
	pgregory.net/rapid v1.3.0
)

// The library is the module in ../go of this repository.
replace github.com/kitagry/lean-go-spec/go => ../go
