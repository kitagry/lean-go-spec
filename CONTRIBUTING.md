# Contributing

## Repository layout

| Path | What |
|---|---|
| `lean/` | The lake package `lean-go-spec`: the Lean library `LeanGoSpec` (the DSL, the hole hunt, the reference model), the codegen (`LeanGoSpecGen`, the `lean-go-spec` executable), and the library's own checks (`LeanGoSpecTest`, on small fixtures) |
| `go/` | The Go module: `lgs`, the library the generated tests use (model processes, faults, generators, the HTTP check), and `internal/fixture`, `internal/pick` and `internal/notes`, generated from fixtures to check the codegen (`pick` for a spec that allows more than one answer, `notes` for a REST server with routes of its own) |
| `examples/` | A lake package and a Go module of their own. Each example is a directory with its Lean spec and its Go code side by side: `reservation`, `payment`, `inventory`, and the systems `shop` (reservations calling payments) and `store` (orders calling stock and payments). `ExamplesTest` holds the examples' checks |
| `docs/` | The tutorial and the reference. `docs/notes-ja/` keeps the development notes (Japanese) |
| `scripts/ci.sh` | Everything CI checks |

## Building and testing

You need elan, Go 1.27 and, for linting, golangci-lint v2.

```sh
(cd lean && lake build)                       # the library and its checks
(cd examples && lake build)                   # the examples and their checks
(cd go && go generate ./... && go test ./...)
(cd examples && go generate ./... && go test ./...)
scripts/ci.sh                                 # all of the above, lint, and the checks below
```

`go generate` rebuilds the specs with lake and regenerates the `*_gen.go` files.
Commit them: CI fails when `go generate` would change them.

The hole hunts of the examples print their detection tables:

```sh
cd examples
lake build reservation-hunt inventory-hunt shop-hunt store-hunt
.lake/build/bin/store-hunt          # --naive adds the table of naive generators
```

The planted bugs of an example are chosen with an environment variable, for
example `RESERVATION_BUG=offByOne go test ./reservation/`; each example's
`bugs.go` lists its bugs.

## CI

`.github/workflows/ci.yml` runs `scripts/ci.sh` on every push and pull request.
It checks:

1. both lake packages build, with their `#guard` checks and the hunt executables;
2. `go generate` leaves the generated Go as it is;
3. golangci-lint and the tests pass in both Go modules;
4. the tool's name appears only where the Renaming list of
   [docs/reference.md](docs/reference.md#renaming) says.

## Releasing

A release is two tags on the same commit of `main`: `vX.Y.Z` for the lake
package (`rev = "vX.Y.Z"`) and `go/vX.Y.Z` for the Go module, which lives in
`go/` (Go looks up a module in a subdirectory by a tag with its path).

```sh
git tag -a vX.Y.Z -m "vX.Y.Z" <commit>
git tag -a go/vX.Y.Z -m "go/vX.Y.Z" <commit>
git push origin vX.Y.Z go/vX.Y.Z
# check from a module outside the repository
go get github.com/kitagry/lean-go-spec/go@vX.Y.Z
```

A release that breaks a generated test's contract (`newTestHandler`,
`newTestServer`, a flag) raises the minor version while it is below 1.

## Changes to the codegen

Every edit under `lean/LeanGoSpec` changes the spec hash of the codegen's own
fixtures (`go/internal/fixture`, `go/internal/pick`, `go/internal/notes`), so run `go generate` there
too. A change to the generated code shows in the `*_gen.go` files of those
fixtures and of every example; review those diffs with the change.
