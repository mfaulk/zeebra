#!/usr/bin/env bash
# #1827: an independent count of a permutation row's base-field points, by Singular.
#
#   research/1827-koalabear-seeds/singular.sh [--frobenius] NAME@FIELD...
#
# For each row: the record from tools/permutation_corpus.py, Singular's grevlex `std` and its
# `vdim`, `fglm` to lex with x1 last, and deg gcd(f, x1^p - x1) for the eliminant f in x1. When
# deg f = vdim the ideal is in shape position and that degree is the number of base-field points.
# `--frobenius` also prints the roots of f over GF(p^2) and GF(p^3). Singular is from Homebrew.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../.."
extra=""
if [ "${1:-}" = "--frobenius" ]; then
  extra=frobenius
  shift
fi
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
for row in "$@"; do
  python3 "$root/tools/permutation_corpus.py" catalog --task T-PT1 "$row" \
    --revision 0000000000000000000000000000000000000000 > "$scratch/row.json"
  python3 "$here/singular_check.py" "$scratch/row.json" $extra > "$scratch/row.sing"
  echo "== $row"
  Singular -q "$scratch/row.sing" | grep -v '^// \*\* redefining'
done
