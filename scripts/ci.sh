#!/bin/sh
# Everything CI checks, in the order it checks it. Run it locally the same way:
#
#   scripts/ci.sh
#
# Needs elan (lake), Go and golangci-lint on the PATH.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

step() { printf '\n== %s\n' "$*"; }

step "lean: the library and its checks"
(cd lean && lake build)

step "examples: the specs and their checks"
# The hunt executables are not default targets; build them so they keep compiling.
(cd examples && lake build && lake build reservation-hunt inventory-hunt shop-hunt store-hunt)

step "the generated Go code matches the specs"
# Only the generated files: a spec being edited is not a failure here.
gen_files() {
  git "$@" -- ':(glob)go/**/*_gen.go' ':(glob)go/**/*_gen_test.go' \
    ':(glob)examples/**/*_gen.go' ':(glob)examples/**/*_gen_test.go'
}
# Compared before and after rather than against HEAD, so a local run passes
# with regenerated files that are not committed yet; in CI the tree is clean.
gen_state() {
  gen_files diff --no-ext-diff HEAD
  gen_files ls-files --others --exclude-standard | while IFS= read -r f; do
    printf '%s %s\n' "$(git hash-object "$f")" "$f"
  done
}
before=$(gen_state)
(cd go && go generate ./...)
(cd examples && go generate ./...)
if [ "$(gen_state)" != "$before" ]; then
  echo "go generate changed these files; regenerate and commit them:"
  gen_files status --porcelain
  exit 1
fi

for mod in go examples; do
  step "$mod: lint, test"
  # golangci-lint runs go vet (govet). examples/ has no config of its own.
  # A test without its model would skip; here the models are built, so it must not.
  (cd "$mod" && golangci-lint run --config "$root/go/.golangci.yml" ./... && LGS_REQUIRE_MODEL=1 go test ./...)
done

step "the project's name appears only where docs/reference.md (Renaming) lists it"
allowed='^(lean/LeanGoSpec/Gen/Names\.lean|lean/LeanGoSpecGen\.lean|lean/lakefile\.toml|lean/lake-manifest\.json|examples/lakefile\.toml|examples/lake-manifest\.json|examples/gen\.sh|examples/go\.mod|examples/.*\.go|go/go\.mod|go/lgs/proc\.go|go/internal/fixture/gen\.go|go/internal/pick/gen\.go|go/internal/notes/gen\.go|go/internal/notes/server_test\.go|go/internal/(fixture|pick)/handler_test\.go|.*_gen(_test)?\.go|README\.md|CONTRIBUTING\.md|docs/.*|scripts/ci\.sh)$'
stray=$(git grep -l -e 'lean-go-spec' | grep -Ev "$allowed" || true)
if [ -n "$stray" ]; then
  echo "the name is in files the Renaming list does not name:"
  echo "$stray"
  exit 1
fi

step "ok"
