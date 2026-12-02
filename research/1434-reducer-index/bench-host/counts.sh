#!/usr/bin/env bash
# Reducer-search counts of one sig_f4_study binary (--release --features research-sigf4-usage) on
# the six rows of ../session.sh, one JSON line per row in ../counts.jsonl.gz's shape.
#   counts.sh STUDY ARM > counts.jsonl
set -euo pipefail
study=${1:?usage: counts.sh STUDY ARM} arm=${2:?}
root=$(cd "$(dirname "$0")/../../.." && pwd)
for row in noon-9 noon-10 katsura-12 eco-12 mq-random-11-s0 chandra-12; do
  if [ "$row" = chandra-12 ]; then
    args=(--catalog "$root/research/m34-public-corpus/catalog.json" --name gen-chandrasekhar-h-12@p64 --field w59)
  else
    args=(--generate --field wide64 --name "$row")
  fi
  "$study" "${args[@]}" --engine sigf4 --workers 1 --digest-only | python3 -c '
import json, sys
r = json.load(sys.stdin)
s = r["statistics"]
clocks = ("_ns", "_ms")
keep = {k: v for k, v in s.items() if not k.endswith(clocks) and k not in ("pair_work", "usage")}
print(json.dumps(dict(arm=sys.argv[1], row=sys.argv[2], basis_m33=r["basis_m33"],
                      reducer_lookups=s["usage"]["reducer_lookups"],
                      reducer_scanned=s["usage"]["reducer_scanned"], statistics=keep)))' "$arm" "$row"
done
