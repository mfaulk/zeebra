#!/usr/bin/env bash
# #2280: the controls and the shipped sweep at 8 threads on one CCD and 16 on two, beside replay.sh's 1 and 32.
#   scaling.sh OUT_DIR FILE...
set -uo pipefail
BIN=/buildcache/cargo-target/zeebra-2280/release/examples/band_replay
OUT=$1; shift
mkdir -p "$OUT"
for f in "$@"; do
  n=$(basename "$f" .zbbt)-$(basename "$(dirname "$(dirname "$f")")")
  for pair in 8:8-15 16:8-23; do
    t=${pair%%:*}; cpus=${pair##*:}
    taskset -c "$cpus" "$BIN" control "$f" "$t" 1 3 256 > "$OUT/$n.control.t$t.txt" 2>&1
    taskset -c "$cpus" "$BIN" run "$f" "$t" 1 3 0,16384 > "$OUT/$n.run.t$t.txt" 2>&1
  done
done
