#!/usr/bin/env bash
# The Go sources that this directory is about: package ssz2 without this directory, crypto/keccak,
# go.mod and go.sum, as they are committed in the go-ethereum checkout around it.
#
# Usage: scripts/go-source.sh [directory]
#
# It checks that the sources are the ones that were verified, and then copies them into the
# directory, if one is given:
#   - the models were written from two trees, and `ssz2` without `fv` and `crypto/keccak` have to
#     be these trees;
#   - the proofs of machine/ are about a binary that is built from the copy of the two packages in
#     go/harness/geth, and every file of the copy has to be the file of the checkout.
# After a change of the Go code, the models, the proofs and go/harness/geth follow it first, and
# then the two trees below.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
SSZ2=297e2fc1e82694f93726b616b847d67de146a726
KECCAK=8ee9b353fedd7d4e0f6c9b5e2a1b8b9428519d48

die() { echo "go-source.sh: $*" >&2; exit 1; }
[ "$(git -C "$ROOT" rev-parse --show-prefix)" = ssz2/fv/ ] ||
  die "$ROOT is not ssz2/fv of a go-ethereum checkout"
geth=$(git -C "$ROOT" rev-parse --show-toplevel)

# The tree of ssz2 as it would be without this directory.
ssz2=$(git -C "$geth" ls-tree HEAD:ssz2 | grep -v $'\tfv$' | git -C "$geth" mktree)
keccak=$(git -C "$geth" rev-parse HEAD:crypto/keccak)
[ "$ssz2" = "$SSZ2" ] || die "ssz2 without fv is tree $ssz2, and the models are of $SSZ2"
[ "$keccak" = "$KECCAK" ] || die "crypto/keccak is tree $keccak, and the models are of $KECCAK"

files=0
while IFS= read -r file; do
  [ "$(git -C "$geth" hash-object "$ROOT/go/harness/geth/$file")" = \
    "$(git -C "$geth" rev-parse -q --verify "HEAD:$file")" ] ||
    die "go/harness/geth/$file is not $file of the checkout"
  files=$((files + 1))
done < <(cd "$ROOT/go/harness/geth" && find ssz2 crypto -type f | sort)

if [ $# -eq 0 ]; then
  echo "go source: ssz2 is tree $SSZ2, crypto/keccak is tree $KECCAK, the $files files of go/harness/geth are theirs"
  exit 0
fi
mkdir -p "$1"
git -C "$geth" archive HEAD ssz2 crypto/keccak go.mod go.sum | tar -x -C "$1" --exclude=ssz2/fv
