#!/usr/bin/env bash
# #2280: bilinear 9x9 at BabyBear, 32 workers, no flags, to a bounded stretch of the degree-10 batch.
# The band probe saves sweeps of the degree-9 and degree-10 batches; one perf session attaches RECORD_S
# seconds once degree 10 has been DELAY_S in elimination; the solver is stopped by its recorded pid RUN_S
# seconds into that elimination.
set -uo pipefail
S=/buildcache/cargo-target/zeebra-2280/k-ae220
BIN=/buildcache/cargo-target/zeebra-2280/release/examples/m34_matrix
REC=/buildcache/bench-jobs/e6af6e268f73/inputs/babybear__bilinear-9x9-s1/record/record.json
DELAY_S=${DELAY_S:-45}; RECORD_S=${RECORD_S:-300}; RUN_S=${RUN_S:-600}; WAIT_LIMIT_S=${WAIT_LIMIT_S:-1500}
OUT=$S/${NAME:-run-9x9}; mkdir -p "$OUT/trace" "$OUT/tmp"
export TMPDIR=$OUT/tmp
[ -x "$BIN" ] || { echo "no binary"; exit 2; }
sha256sum "$BIN" "$REC" > "$OUT/sha256.txt"
export ZEEBRA_BAND_TRACE_DIR=$OUT/trace ZEEBRA_BAND_TRACE_MIN_COLUMNS=300000 \
  ZEEBRA_BAND_TRACE_SWEEPS=${SWEEPS:-12} ZEEBRA_BAND_TRACE_PIVOT_BYTES=${PIVOT_BYTES:-12884901888}
echo "block ${ZEEBRA_BAND_BLOCK:-0}" > "$OUT/arm.txt"
HB="$OUT/heartbeat.json"
date -u +%FT%TZ > "$OUT/started"
"$BIN" --catalog "$REC" --id bilinear-9x9-s1@babybear --workers 32 --task gb \
  --engine adaptive --wall-s 3300 --live-budget-mb 274878 --matrix-side 100000000 --conversion-mb 274878 \
  --conversion-dimension 40000 --stages --heartbeat "$HB" --memory-ceiling 274877906944 \
  > "$OUT/reply.json" 2> "$OUT/solver.stderr" &
PID=$!
echo "$PID" > "$OUT/solver.pid"
stop_solver() {
  if kill -0 "$PID" 2>/dev/null; then
    kill -TERM "$PID" 2>/dev/null || true
    for _ in $(seq 1 30); do kill -0 "$PID" 2>/dev/null || break; sleep 1; done
    kill -KILL "$PID" 2>/dev/null || true
  fi
  wait "$PID" 2>/dev/null || true
}
trap stop_solver EXIT
beat() {
  python3 -I -c 'import json,sys
try: d=json.load(open(sys.argv[1]))
except Exception: sys.exit(0)
c=d.get("counts") or {}
print(c.get("degree",""), d.get("open_stage",""), int((d.get("open_stage_ns") or 0)/1e9), int((d.get("elapsed_ns") or 0)/1e9))' "$HB"
}
start=$SECONDS; recorded=${NOPERF:-0}
while :; do
  kill -0 "$PID" 2>/dev/null || { echo "solver exited early"; break; }
  read -r deg stage open_s elapsed < <(beat; echo "")
  if [ "${deg:-0}" = 10 ] && [ "$stage" = elimination ]; then
    if [ "$recorded" = 0 ] && [ "${open_s:-0}" -ge "$DELAY_S" ]; then
      echo "degree 10 elimination open ${open_s}s at elapsed ${elapsed}s; recording ${RECORD_S}s"
      cp "$HB" "$OUT/heartbeat-at-record-start.json"
      DEBUGINFOD_URLS='' perf record -q -e cycles:u -F 199 -p "$PID" -o "$OUT/perf.data" -- sleep "$RECORD_S" || echo "perf rc $?"
      cp "$HB" "$OUT/heartbeat-at-record-end.json"
      recorded=1
    fi
    if [ "${open_s:-0}" -ge "$RUN_S" ]; then echo "degree 10 elimination open ${open_s}s; stopping"; break; fi
  fi
  if [ "${deg:-0}" -gt 10 ] 2>/dev/null; then echo "past degree 10"; break; fi
  [ $((SECONDS - start)) -lt $((WAIT_LIMIT_S + RUN_S)) ] || { echo "limit reached at degree ${deg:-?} ${stage:-?}"; break; }
  sleep 5
done
cp "$HB" "$OUT/heartbeat-at-stop.json" 2>/dev/null
stop_solver; trap - EXIT
date -u +%FT%TZ > "$OUT/ended"
if [ -e "$OUT/perf.data" ]; then
  DEBUGINFOD_URLS='' perf report -i "$OUT/perf.data" --no-children --sort symbol --stdio -F overhead,sample,sym 2>/dev/null \
    | grep '%' | head -25 | sed 's/  */ /g' | cut -c1-160 > "$OUT/top-symbols.txt"
  cat "$OUT/top-symbols.txt"
fi
du -sh "$OUT/trace"; ls -la "$OUT/trace"
echo "wall $SECONDS s"
