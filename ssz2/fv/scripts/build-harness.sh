#!/usr/bin/env bash
# Build the binary under verification, build/harness-amd64, from go/harness with the pinned
# toolchain and flags, and compare it with scripts/harness.sha256.
# usage: scripts/build-harness.sh [--update-hashes]
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$root"
GO="${GO:-$(command -v go || true)}"
[ -n "$GO" ] && [ -x "$GO" ] || { echo "error: no Go toolchain: set GO=/path/to/go (any Go >= 1.21 fetches go1.26.10 itself)" >&2; exit 2; }
mkdir -p build
(cd go/harness && GOTOOLCHAIN=go1.26.10 CGO_ENABLED=0 GOOS=linux GOARCH=amd64 GOAMD64=v1 GOFLAGS=-mod=readonly \
  "$GO" build -trimpath -buildvcs=false -o ../../build/harness-amd64 .) || { echo "harness build failed" >&2; exit 2; }
if [ "${1:-}" = --update-hashes ]; then
  { sed -n '/^#/p' scripts/harness.sha256 2>/dev/null || true; (cd build && sha256sum harness-amd64); } > scripts/harness.sha256.new
  mv scripts/harness.sha256.new scripts/harness.sha256
  echo "updated scripts/harness.sha256"; exit 0
fi
bad=0
while read -r h name; do
  case "$h" in ''|\#*) continue;; esac
  got="$(sha256sum "build/$name" | awk '{print $1}')"
  [ "$got" = "$h" ] || { echo "HARNESS MISMATCH: build/$name has sha256 $got, expected $h (scripts/harness.sha256)" >&2; bad=1; }
done < scripts/harness.sha256
[ $bad = 0 ] && echo "harness OK (build/harness-amd64 matches scripts/harness.sha256)"
exit $bad
