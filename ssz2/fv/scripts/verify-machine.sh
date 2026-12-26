#!/usr/bin/env bash
# Rerun the machine-code verification of docs/MACHINE.md from the pinned harness:
# rebuild the harness binary and compare its hash, extract the symbol from it, and have
# `janus verify` check the main theorem together with its non-vacuity witness.
# usage: scripts/verify-machine.sh [row...]   rows: kernel chunkCount treeDepth kindSize (default: all)
#   JANUS=/path/to/janus    the janus binary (v0.4.0), unless `janus` is on the PATH
#   JANUS_CACHE_DIR=<dir>   an empty directory there makes janus rebuild its framework and every
#                           module from source instead of reusing ~/.cache/janus (about 15 minutes more)
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; cd "$root"
JANUS="${JANUS:-$(command -v janus || true)}"
[ -x "$JANUS" ] || { echo "error: no janus binary: put janus on the PATH or set JANUS=/path/to/janus" >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
# The caller's Lean search paths must not reach the build: every module comes from the sources.
unset LEAN_PATH LEAN_SRC_PATH
export JANUS_MEM_MAX="${JANUS_MEM_MAX:-12G}" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

# The harness has a copy of the Go packages. It has to be the code of the checkout.
scripts/go-source.sh
scripts/build-harness.sh

# The Janus framework sources of the package (machine/.lake/packages/janus), at the pinned revision.
[ -d machine/.lake/packages/janus ] || (cd machine && lake update janus)

rows=" ${*:-kernel chunkCount treeDepth kindSize} "

# row: <name> <symbol> <proof module> <theorem>...   (main theorems and their witnesses, one run;
# a theorem of another module of the package is written <file>::<theorem>)
verify_row() {
  case "$rows" in *" $1 "*) ;; *) return 0;; esac
  local name="$1" sym="$2" proof="$3" out="machine/verified/$1" t; shift 3
  local flags=(); for t in "$@"; do flags+=(--theorem "$t"); done
  mkdir -p "$out"
  "$JANUS" extract build/harness-amd64 "$sym" "$out"
  "$JANUS" verify "$out" --proof "$proof" --proof-root machine --allow-path-deps "${flags[@]}" 2>&1 |
    tee "machine/verified/$name.verify.txt"
  [ "${PIPESTATUS[0]}" = 0 ] || { echo "VERIFY FAILED: $name" >&2; exit 1; }
  for t in "$@"; do
    grep -q "^Verified: ${t##*::}\$" "machine/verified/$name.verify.txt" ||
      { echo "VERIFY FAILED: $name (no Verified: line for ${t##*::})" >&2; exit 1; }
  done
}

pkg=github.com/ethereum/go-ethereum/ssz2
verify_row kernel "$pkg.keccakF1600x4.abi0" machine/FvSsz2Machine/Kernel.lean \
  FvSsz2Machine.Kernel.correctness FvSsz2Machine.Kernel.Witness.nonvacuous \
  machine/FvSsz2Machine/Kernel/Permutes.lean::FvSsz2Machine.Kernel.permutes \
  machine/FvSsz2Machine/Kernel/Permutes.lean::FvSsz2Machine.Kernel.Permutes.Witness.nonvacuous
verify_row chunkCount "$pkg.chunkCount" machine/FvSsz2Machine/ChunkCount.lean \
  FvSsz2Machine.ChunkCount.correctness FvSsz2Machine.ChunkCount.Witness.nonvacuous \
  FvSsz2Machine.ChunkCount.panics FvSsz2Machine.ChunkCount.Witness.panics
verify_row treeDepth "$pkg.treeDepth" machine/FvSsz2Machine/TreeDepth.lean \
  FvSsz2Machine.TreeDepth.correctness FvSsz2Machine.TreeDepth.Witness.nonvacuous
verify_row kindSize "$pkg.Kind.size" machine/FvSsz2Machine/KindSize.lean \
  FvSsz2Machine.KindSize.correctness FvSsz2Machine.KindSize.Witness.nonvacuous

echo "machine verification OK:$rows"
