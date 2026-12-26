#!/usr/bin/env bash
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
# The SHAKE256 vectors of NIST are in EthLib.
ETHLIB=${ETHLIB:?set ETHLIB to a checkout of https://github.com/ethereum/EthLib}
CAVP=$ETHLIB/bindings/python/tests/shake256/cavp
export LEAN_NUM_THREADS=4

WORK=$(mktemp -d /tmp/fvssz2-conformance.XXXXXX)
trap 'rm -rf "$WORK"' EXIT
mkdir -p "$WORK/src" "$WORK/vectors" "$WORK/traces"

cd "$ROOT/lean"
lake build corpus shake difftest

# Assemble only the pinned Go sources and the in-package export shims.
"$ROOT/scripts/go-source.sh" "$WORK/src"
cp "$ROOT/go/difftest/export.go" "$WORK/src/ssz2/difftest_export.go"
cp "$ROOT/go/difftest/export_amd64.go" "$WORK/src/ssz2/difftest_export_amd64.go"
cp "$ROOT/go/difftest/export_purego.go" "$WORK/src/ssz2/difftest_export_purego.go"
mkdir "$WORK/src/difftest"
cp "$ROOT/go/difftest/main.go" "$ROOT"/go/difftest/trace_*.go "$ROOT"/go/difftest/permutation_*.go "$WORK/src/difftest/"

cd "$WORK/src"
echo "Go driver toolchain: $(GOTOOLCHAIN=auto go env GOVERSION)"
GOTOOLCHAIN=auto go build -tags purego -o "$WORK/difftest-generic" ./difftest
GOTOOLCHAIN=auto go build -o "$WORK/difftest-avx2" ./difftest
"$WORK/difftest-generic" "$WORK/traces/generic.jsonl" generic
"$WORK/difftest-avx2" "$WORK/traces/avx2.jsonl" avx2
python3 "$ROOT/go/difftest/shake_vectors.py" "$CAVP" "$WORK/vectors" --seed 8526 --random-cases 4096

# The corpus of the Go package (850 cases), and the two larger sets that it was chosen from, if
# CORPORA is a directory that has them: the full corpus (3,970 cases) in `full` and the extended
# one (42,052 cases) in `extended`. They are too large for the repository; `generate.py` next to
# the corpus of the Go package writes them.
CORPORA=${CORPORA:-}
CORPUS_FILES=("$WORK"/src/ssz2/testdata/corpus/*.json)
for dir in full extended; do
  if [[ -n "$CORPORA" && -d "$CORPORA/$dir" ]]; then
    CORPUS_FILES+=("$CORPORA/$dir"/*.json)
  else
    echo "corpus not found, left out: ${CORPORA:-\$CORPORA}/$dir"
  fi
done
SHAKE_FILES=(
  "$WORK/vectors/SHAKE256ShortMsg.rsp.jsonl"
  "$WORK/vectors/SHAKE256LongMsg.rsp.jsonl"
  "$WORK/vectors/SHAKE256VariableOut.rsp.jsonl"
  "$WORK/vectors/hashlib.jsonl"
)
for file in "${CORPUS_FILES[@]}" "${SHAKE_FILES[@]}"; do
  if [[ ! -f "$file" ]]; then
    echo "missing conformance input: $file" >&2
    exit 2
  fi
done

status=0
run_part() {
  local name=$1
  shift
  local started rc
  started=$(date +%s)
  if "$@"; then
    rc=0
  else
    rc=$?
    status=1
  fi
  echo "PART $name: $(($(date +%s) - started))s, status $rc"
}

cd "$ROOT"
run_part corpus "$ROOT/lean/.lake/build/bin/corpus" "${CORPUS_FILES[@]}"
run_part shake "$ROOT/lean/.lake/build/bin/shake" "${SHAKE_FILES[@]}"
run_part difftest "$ROOT/lean/.lake/build/bin/difftest" "$WORK/traces/generic.jsonl" "$WORK/traces/avx2.jsonl"

exit "$status"
