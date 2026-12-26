#!/usr/bin/env bash
# Check that every EthLib/**/*.lean file of this package is byte-identical to ethereum/EthLib at the
# pinned commit. Usage: scripts/check-upstream.sh <path to an EthLib git checkout>
set -euo pipefail
PIN=5ddd0480f31d8ddd6d9caf9eb05446004152f3ed
up="${1:?usage: check-upstream.sh <ethlib-checkout>}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
bad=0; n=0
while IFS= read -r f; do
  rel="${f#"$here"/}"
  n=$((n + 1))
  if ! git -C "$up" cat-file -e "$PIN:$rel" 2>/dev/null; then echo "MISSING upstream: $rel"; bad=1; continue; fi
  if ! cmp -s "$f" <(git -C "$up" show "$PIN:$rel"); then echo "DIFFERS: $rel"; bad=1; fi
done < <(find "$here/EthLib" -name '*.lean' | sort)
[ "$bad" = 0 ] && echo "ethlibspec: $n files identical to ethereum/EthLib@$PIN"
exit "$bad"
