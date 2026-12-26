#!/usr/bin/env bash
# Source lint of the Lean package: nothing that weakens what "proved" means.
# Fails on sorry/admit, new axioms, native_decide, bv_decide, implemented_by, extern, unsafe,
# skipKernelTC and on `decide +native`, anywhere under lean/FvSsz2 (comments excluded).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
bad=0
while IFS= read -r f; do
  # Strip line comments; block comments are checked too (a mention in prose is flagged, on purpose).
  if hits=$(sed -e 's/--.*$//' "$f" | grep -n -E '\b(sorry|admit|sorryAx|native_decide|bv_decide|bv_check|implemented_by|unsafe|ofReduceBool|trustCompiler)\b|^\s*axiom\s|@\[extern|skipKernelTC|decide\s*\+native|\+native' ); then
    echo "LINT $f"; echo "$hits" | sed 's/^/  /'; bad=1
  fi
done < <(find "$here/lean/FvSsz2" -name '*.lean' | sort)
[ "$bad" = 0 ] && echo "lint: clean ($(find "$here/lean/FvSsz2" -name '*.lean' | wc -l) files)"
exit "$bad"
