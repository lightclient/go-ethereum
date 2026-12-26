#!/usr/bin/env bash
# Two checks of the model of the AVX2 kernel (lean/FvSsz2/Model/Avx2.lean) that are not proofs:
#   1. the macro calls of hash_amd64.s and the round constants, as texts, against the model;
#   2. the compiled machine code of keccakF1600x4, run on symbolic lanes, against the terms of
#      the model, for all 12 iterations of its loop.
# They do not replace docs/MACHINE.md. They are independent of Janus and of Lean.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
SYMBOL='github.com/ethereum/go-ethereum/ssz2.keccakF1600x4.abi0'

WORK=$(mktemp -d /tmp/fvssz2-x4.XXXXXX)
trap 'rm -rf "$WORK"' EXIT
"$ROOT/scripts/go-source.sh" "$WORK"
rm -f "$WORK"/ssz2/*_test.go
cp "$ROOT/go/props/props_test.go" "$WORK/ssz2/zz_fvssz2_props_test.go"

python3 "$ROOT/scripts/x4/source_vs_model.py" "$WORK/ssz2/hash_amd64.s" "$WORK/ssz2/hash_amd64.go" \
  "$ROOT/lean/FvSsz2/Model/Avx2.lean" | tail -2

(cd "$WORK" && GOTOOLCHAIN=auto GOOS=linux GOARCH=amd64 go test -c -o "$WORK/ssz2.test" ./ssz2/)
objdump -d -M intel --no-show-raw-insn --disassemble="$SYMBOL" "$WORK/ssz2.test" > "$WORK/x4.dis"
echo "machine code: $(grep -c -E "^\s+[0-9a-f]+:" "$WORK/x4.dis") instructions of $SYMBOL ($(cd "$WORK" && GOTOOLCHAIN=auto go env GOVERSION))"
python3 "$ROOT/scripts/x4/machine_vs_model.py" "$WORK/x4.dis" "$ROOT/lean/FvSsz2/Model/Avx2.lean"
