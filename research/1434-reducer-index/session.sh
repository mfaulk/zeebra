#!/usr/bin/env bash
# The #1434 reads: reducer-search counts on six rows, then an interleaved timed A/B.
#
#   session.sh OUT
#
# Environment (all required), each a sig_f4_study binary:
#   UBASE, UINDEX  --release --features research-sigf4-usage, at the base and the index commit
#   TBASE, TINDEX  --release --features research-sigf4, at the same two commits
#
# Writes OUT/<arm>-<row>.json (counts) and OUT/ab.jsonl (one line per timed attempt). One worker,
# unpinned: macOS has no taskset.
set -euo pipefail
: "${UBASE:?}" "${UINDEX:?}" "${TBASE:?}" "${TINDEX:?}"
OUT=${1:?usage: session.sh OUT}
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$OUT"

args() { # row
  if [ "$1" = chandra-12 ]; then
    echo --catalog "$ROOT/research/m34-public-corpus/catalog.json" --name gen-chandrasekhar-h-12@p64 --field w59
  else
    echo --generate --field wide64 --name "$1"
  fi
}
ROWS="noon-9 noon-10 katsura-12 eco-12 mq-random-11-s0 chandra-12"

for row in $ROWS; do
  # shellcheck disable=SC2046
  "$UBASE" $(args "$row") --engine sigf4 --workers 1 --digest-only >"$OUT/base-$row.json"
  # shellcheck disable=SC2046
  "$UINDEX" $(args "$row") --engine sigf4 --workers 1 --digest-only >"$OUT/index-$row.json"
done

: >"$OUT/ab.jsonl"
run() { # arm binary row rep
  # shellcheck disable=SC2046
  "$2" $(args "$3") --engine sigf4 --workers 1 --digest-only | python3 -c '
import json, sys
r = json.load(sys.stdin)
print(json.dumps(dict(arm=sys.argv[1], row=sys.argv[2], rep=int(sys.argv[3]), call_ns=r["call_ns"],
                      symbolic_ns=r["statistics"]["symbolic_ns"], digest=r["basis_m33"])))' "$1" "$3" "$4" >>"$OUT/ab.jsonl"
}
for spec in "noon-9 5" "noon-10 3" "katsura-12 3" "eco-12 3" "mq-random-11-s0 3" "chandra-12 3"; do
  set -- $spec
  for rep in $(seq 1 "$2"); do
    if [ $((rep % 2)) = 1 ]; then
      run base "$TBASE" "$1" "$rep"; run index "$TINDEX" "$1" "$rep"
    else
      run index "$TINDEX" "$1" "$rep"; run base "$TBASE" "$1" "$rep"
    fi
  done
done
