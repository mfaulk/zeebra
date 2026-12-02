#!/usr/bin/env bash
# VISIT_COST sweep on a knobs.py build of m34_matrix (--release --features research-sigf4).
#   sweep.sh BIN CPU REPS ROW "SCAN_AT_MOST VISIT_COST"...
# One line per run: row, knobs, call s, symbolic s, index entries visited and queries, digest.
set -u
bin=$1 cpu=$2 reps=$3 row=$4
shift 4
cat=${CATALOG:-/buildcache/cargo-target/zeebra-1424/catalog.json}
err=$(mktemp)
for _ in $(seq 1 "$reps"); do
  for knobs in "$@"; do
    read -r scan cost <<<"$knobs"
    reply=$(ZB_SCAN_AT_MOST=$scan ZB_VISIT_COST=$cost taskset -c "$cpu" "$bin" --catalog "$cat" \
      --id "$row" --engine sig --workers 1 --wall-s 300 --stages 2>"$err")
    python3 -c '
import json, sys
r = json.loads(sys.argv[5]); c = r["counters"]
print(sys.argv[1], "scan_at_most=" + sys.argv[2], "visit_cost=" + sys.argv[3],
      "call_s=%.3f" % (r["call_ns"] / 1e9), "symbolic_s=%.3f" % (c["symbolic_ns"] / 1e9),
      sys.argv[4].replace("ZBIDX ", ""), r["basis_sha256"][:12])' \
      "$row" "$scan" "$cost" "$(cat "$err")" "$reply"
  done
done
rm -f "$err"
