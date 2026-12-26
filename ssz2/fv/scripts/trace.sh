#!/usr/bin/env bash
# Replays traces of the Go functions of package ssz2 on the models: every function of the package,
# internal ones included, on generated inputs, with a panic of Go against `none` of the model.
# Usage: scripts/trace.sh [seed ...]. Exit status 0: no line of a trace differs.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export LEAN_NUM_THREADS=4
[ $# -gt 0 ] || set -- 1

WORK=$(mktemp -d /tmp/fvssz2-trace.XXXXXX)
trap 'rm -rf "$WORK"' EXIT
"$ROOT/scripts/go-source.sh" "$WORK"
# The tests of the package itself need the rest of go-ethereum.
rm -f "$WORK"/ssz2/*_test.go
cp "$ROOT"/go/trace/*_test.go "$WORK/ssz2/"

(cd "$ROOT/lean" && lake build trace)
BIN="$ROOT/lean/.lake/build/bin/trace"

status=0
for seed in "$@"; do
  for tags in amd64 purego; do
    trace="$WORK/trace-$seed-$tags.txt"
    flag=()
    [ "$tags" = purego ] && flag=(-tags purego)
    (cd "$WORK" && SSZ2_TRACE="$trace" SSZ2_SEED="$seed" GOTOOLCHAIN=auto \
      go test "${flag[@]}" ./ssz2/ -run '^TestTrace$' -count=1 > "$WORK/go.log" 2>&1) ||
      { cat "$WORK/go.log"; exit 2; }
    # The trace of the purego build is replayed with hashPairs of hash_generic.go.
    mode=()
    [ "$tags" = purego ] && mode=(generic)
    rm -rf "$WORK/slices" && mkdir "$WORK/slices"
    awk -v d="$WORK/slices" '{print > (d "/s" (NR % 8) ".txt")}' "$trace"
    pids=()
    for s in "$WORK"/slices/s*.txt; do
      "$BIN" "$s" "${mode[@]}" > "$s.out" 2>&1 &
      pids+=($!)
    done
    for p in "${pids[@]}"; do wait "$p" || status=1; done
    grep -h '^DIFF\|^  go \|^  model ' "$WORK"/slices/*.out || true
    awk '/^TOTAL/ { lines += $2; bad += $6 } END { printf "%d lines, %d differ\n", lines, bad }' \
      "$WORK"/slices/*.out | sed "s/^/trace seed $seed $tags: $(wc -l < "$trace") lines of Go; replayed /"
    grep -L '^TOTAL' "$WORK"/slices/*.out | sed 's/^/no total, the replay stopped: /' && true
  done
done
exit $status
