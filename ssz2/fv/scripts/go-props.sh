#!/usr/bin/env bash
# Runs the Go tests of go/props on the pinned source of package ssz2: properties that the Lean
# models cannot express (docs/MODELS.md).
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)

WORK=$(mktemp -d /tmp/fvssz2-props.XXXXXX)
trap 'rm -rf "$WORK"' EXIT
"$ROOT/scripts/go-source.sh" "$WORK"
# The tests of the package itself need the rest of go-ethereum.
rm -f "$WORK"/ssz2/*_test.go
cp "$ROOT/go/props/props_test.go" "$WORK/ssz2/zz_fvssz2_props_test.go"
cd "$WORK"
for tags in "" purego; do
  echo "go test -tags '$tags' ($(GOTOOLCHAIN=auto go env GOVERSION))"
  GOTOOLCHAIN=auto go test -tags "$tags" -count=1 -run '^TestProps' -v ./ssz2/ | grep -E '^(=== RUN|--- |ok|FAIL|PASS|panic)' 
done
GOTOOLCHAIN=auto go vet ./ssz2/
echo "go vet: ok"
