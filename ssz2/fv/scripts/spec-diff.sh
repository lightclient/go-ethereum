#!/usr/bin/env bash
# The Lean specification against a second transcription of the texts, in Python
# (tools/specdiff/ref.py), which a reviewer of the specification wrote from the texts alone.
# Usage: scripts/spec-diff.sh [random types]   (default 2000)
# Exit status 0: no difference.
#
# With REMERKLEABLE set to a checkout of remerkleable v0.1.33, the Python transcription is also
# compared with that library, in the SHA-256 profile, which is all that the library has.
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
n=${1:-2000}

(cd "$ROOT/lean" && lake build speceval) | tail -1
export SPECEVAL="$ROOT/lean/.lake/build/bin/speceval"
cd "$ROOT/tools/specdiff"

step() { printf '== %s\n' "$*"; }

step "the transcription against the expected values of the texts"
python3 -B vectors.py | tail -3

step "every quotation in the comments of the specification is in a text, word for word"
quotes=$(python3 -B quotes.py)
echo "$(echo "$quotes" | grep -c '^ok') quotations"
if echo "$quotes" | grep -v '^ok'; then
  echo "a quotation is not in the texts" >&2
  exit 1
fi

step "the Lean specification against the transcription"
python3 -B helpers.py | tail -1
python3 -B diff.py "$n" | grep -E 'cases,|differences'
python3 -B legal.py | grep -E 'types,'
python3 -B sweep.py
python3 -B large.py
python3 -B summary.py
python3 -B corpus.py "$ROOT/../testdata/corpus" | head -1

step "would the cases notice a wrong specification? misreadings of a text, and the cases that differ"
python3 -B mutate.py

if [ -n "${REMERKLEABLE:-}" ]; then
  step "the transcription against remerkleable, SHA-256 profile"
  python3 -B remerk.py | tail -5
fi
