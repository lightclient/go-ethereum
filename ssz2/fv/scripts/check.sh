#!/usr/bin/env bash
# Everything that this directory checks, in order. Exit status 0: all of it passed.
# Usage: ETHLIB=<EthLib> scripts/check.sh [--quick]
#   --quick  leaves out the kernel replay, the Go traces and the machine code.
#   ETHLIB   a checkout of https://github.com/ethereum/EthLib: the specification is compared with
#            it, and the SHAKE256 vectors of NIST are in it
#   JANUS    the janus binary, unless `janus` is on the PATH (scripts/verify-machine.sh)
#   CORPORA  a directory with the full and the extended corpus (scripts/conformance.sh)
set -euo pipefail

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
export ETHLIB=${ETHLIB:?set ETHLIB to a checkout of https://github.com/ethereum/EthLib}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
quick=0
[ "${1:-}" = --quick ] && quick=1
cd "$ROOT"

step() { printf '\n== %s\n' "$*"; }
standard='depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$|does not depend on any axioms$'

step "the Go sources are the ones that the models and the harness were made from"
scripts/go-source.sh

step "the vendored specification is EthLib's"
ethlibspec/scripts/check-upstream.sh "$ETHLIB"

step "build: the specification, the models, the statements and every proof"
(cd lean && lake build)

step "lint: no sorry, no new axiom, no native_decide, no bv_decide"
scripts/lint.sh

step "axioms of the final theorems"
axioms=$(scripts/axioms.sh FvSsz2 FvSsz2.Proofs.verified FvSsz2.Proofs.all \
  FvSsz2.Proofs.Trees.frontier FvSsz2.Proofs.SpecText.merkleize_eq_text \
  FvSsz2.Proofs.SpecText.merkleizeProgressive_eq_text FvSsz2.Proofs.SpecFast.fastHashTreeRoot_eq)
echo "$axioms"
if echo "$axioms" | grep -v -E "$standard"; then
  echo "a theorem depends on another axiom" >&2
  exit 1
fi

if [ "$quick" = 0 ]; then
  step "kernel replay of every module"
  modules=$(cd lean && find FvSsz2 -name '*.lean' | sed 's|/|.|g; s|\.lean$||' | sort)
  # shellcheck disable=SC2086
  (cd lean && lake env leanchecker $modules)
  echo "replayed $(echo "$modules" | wc -l) modules"
fi

step "test vectors and instances of the statements"
for t in Eip8526Vectors Eip8526Rows ModelVectors DriverVectors Avx2Check TreeLaws Instances Closure; do
  (cd lean && lake env lean "tests/$t.lean")
  echo "tests/$t.lean: ok"
done

if [ "$quick" = 0 ]; then
  step "the specification against a second transcription of the texts"
  scripts/spec-diff.sh | grep -E '^==|differences|quotations|roots of'
fi

step "conformance: reference corpus, SHAKE256 vectors, Go against the models"
scripts/conformance.sh | grep -E 'total|PART'

step "Go properties that the models cannot express"
scripts/go-props.sh | grep -E '^(--- |ok|FAIL|go vet)'

if [ "$quick" = 0 ]; then
  step "traces of every Go function, replayed on the models"
  scripts/trace.sh 1 | grep -E '^trace|^DIFF|^  go |^  model |^no total'
  step "the AVX2 kernel: source and machine code against the model, outside Lean"
  scripts/x4-symbolic.sh | grep -E 'agree|machine code'
  if [ -x scripts/verify-machine.sh ]; then
    step "machine code (Janus)"
    scripts/verify-machine.sh | grep -E '^(Verified:|harness|machine verification|VERIFY FAILED)'
  fi
fi

printf '\nall checks passed\n'
