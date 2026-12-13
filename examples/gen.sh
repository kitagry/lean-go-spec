#!/bin/sh
# Regenerates the Go code of one example from its Lean spec. Each example's
# gen.go calls it from `go generate`:
#
#   gen.sh <Lean module> <out dir> <go package> <lake targets...> [-- <codegen args...>]
#
# It runs from this directory, the lake package of the examples, so the
# codegen finds the specs and writes the paths of their reference models.
set -eu
cd "$(dirname "$0")"
module=$1 out=$2 pkg=$3
shift 3
targets=""
while [ $# -gt 0 ] && [ "$1" != "--" ]; do targets="$targets $1"; shift; done
[ $# -gt 0 ] && shift
# shellcheck disable=SC2086 # $targets is a list of lake targets, one word each.
lake build "$module" lean-go-spec $targets
lake exe lean-go-spec gen "$module" --out "$out" --go-package "$pkg" "$@"
