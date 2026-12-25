#!/usr/bin/env bash
# #2280: controls and block sizes on saved band traces, one process per file and thread count.
#   replay.sh OUT_DIR BLOCKS FILE...
set -uo pipefail
BIN=/buildcache/cargo-target/zeebra-2280/release/examples/band_replay
OUT=$1; BLOCKS=$2; shift 2
mkdir -p "$OUT"
for f in "$@"; do
  n=$(basename "$f" .zbbt)-$(basename "$(dirname "$(dirname "$f")")")
  "$BIN" census "$f" > "$OUT/$n.census.txt" 2>&1
  for t in ${THREADS:-32 1}; do
    "$BIN" control "$f" "$t" 1 "${PASSES:-3}" 256 > "$OUT/$n.control.t$t.txt" 2>&1
    "$BIN" run "$f" "$t" 1 "${PASSES:-3}" "$BLOCKS" > "$OUT/$n.run.t$t.txt" 2>&1
    echo "== $n threads $t"; tail -n +1 "$OUT/$n.control.t$t.txt" "$OUT/$n.run.t$t.txt" | grep -E "^arm|^sweeps|panicked|error" | awk '{print $1, $2, $3, $4, $8, $9}' 
  done
done
