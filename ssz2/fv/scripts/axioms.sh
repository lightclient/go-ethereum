#!/usr/bin/env bash
# Print the axioms that theorems depend on.
# Usage: scripts/axioms.sh <module> <theorem> [<theorem> ...]
# Example: scripts/axioms.sh FvSsz2.Proofs.Bridge FvSsz2.Proofs.subtreeRoot_toList
# A proof is accepted only if every line shows no axioms, or a subset of
# [propext, Classical.choice, Quot.sound].
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
module="${1:?usage: axioms.sh <module> <theorem>...}"; shift
tmp="$(mktemp --suffix=.lean)"
trap 'rm -f "$tmp"' EXIT
{ echo "import $module"; for t in "$@"; do echo "#print axioms $t"; done; } > "$tmp"
cd "$here/lean" && lake env lean "$tmp"
