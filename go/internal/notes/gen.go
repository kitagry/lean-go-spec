// Package notes is generated from lean/LeanGoSpecTest/Notes.lean: a service
// with a REST API of its own (server.go), to check the codegen's tests for an
// existing HTTP API.
package notes

//go:generate sh -c "cd ../../../lean && lake build LeanGoSpecTest lean-go-spec notes-model && lake exe lean-go-spec gen LeanGoSpecTest.Notes --out ../go/internal/notes --go-package notes"
