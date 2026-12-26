#!/usr/bin/env bash
# What a caller of the Go package sees of the faults in section 1 of docs/MUTATION.md. Nothing is
# written to the checkout: `go test -overlay` puts the changed files in the place of the original ones.
#
# Usage: mutation/go/run.sh <go-ethereum checkout> [id ...]
#
# For every mutation/go/<id>.patch, it prints the lines of seen_test.go that change (< original,
# > changed), and whether the package's own tests pass.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
scratch="$here/../build/go"
[ -d "${1-}/ssz2" ] || { echo "usage: run.sh <go-ethereum checkout> [id ...]" >&2; exit 1; }
package="$(cd "$1" && pwd)/ssz2"
shift
if [ $# -gt 0 ]; then ids=("$@"); else mapfile -t ids < <(cd "$here" && ls *.patch | sed 's/\.patch$//'); fi

# Writes the overlay with the test and the changed file, if there is one: overlay <dir>.
overlay() {
  local file
  { printf '{"Replace": {"%s/seen_test.go": "%s/seen_test.go"' "$package" "$here"
    for file in "$1"/ssz2/*.go; do
      [ -f "$file" ] && printf ', "%s/%s": "%s"' "$package" "${file##*/}" "$file"
    done
    printf '}}\n'; } > "$1/overlay.json"
}

# Runs tests with the overlay: run <dir> <arguments of go test>.
run() { (cd "$package" && dir=$1 && shift && go test -count=1 -overlay "$dir/overlay.json" "$@" . 2>&1); }

rm -rf "$scratch"
mkdir -p "$scratch/original"
scratch="$(cd "$scratch" && pwd)"
overlay "$scratch/original"
run "$scratch/original" -run 'TestSeen$' -v | grep '^SEEN' > "$scratch/original/seen"
[ -s "$scratch/original/seen" ] || { echo "run.sh: the original does not run" >&2; exit 1; }
for id in "${ids[@]}"; do
  dir="$scratch/$id"
  mkdir -p "$dir/ssz2"
  file=$(sed -n 's,^+++ b/ssz2/,,p' "$here/$id.patch")
  cp "$package/$file" "$dir/ssz2/" && patch -s -p1 -F0 -d "$dir" < "$here/$id.patch" || exit 1
  overlay "$dir"
  run "$dir" -run 'TestSeen$' -v > "$dir/log"
  echo "== $id"
  if ! grep '^SEEN' "$dir/log" > "$dir/seen"; then
    sed -n 's/^.*\.go:[0-9:]* /does not compile: /p' "$dir/log" | head -1
    continue
  fi
  diff "$scratch/original/seen" "$dir/seen" | sed -n 's/^\([<>]\) SEEN/\1/p'
  if run "$dir" > "$dir/tests"; then echo "the tests of the package pass"; else
    echo "the tests of the package fail: $(sed -n 's/^--- FAIL: \([A-Za-z0-9_]*\).*/\1/p' "$dir/tests" | paste -sd' ')"
  fi
done
