#!/usr/bin/env bash
# #2137: user-mode perf profile of the bilinear 9x9 BabyBear degree-10 batch, ranked cascade on, 32 workers.
#
# Runs job 1e9ebd9a3940's pinned binary and command line on CPUs 8-39. It waits on the stage heartbeat until
# the degree-10 batch has spent DELAY_S in elimination, then records RECORD_S of `perf record -e cycles:u`
# attached to the solver's pid (one perf session only, so the mlock budget holds; no call stacks, since
# perf_event_paranoid is 2). It then kills the solver by its recorded pid (never pkill -f) and writes
# reports under OUT. Expected wall: about 13 min to reach degree 10, 2 min of DELAY_S, 12 min of recording
# and a few minutes of reports, so about 30 min. It aborts before recording if degree 10 has not opened
# within WAIT_LIMIT_S.
#
# Run it inside the reservation, not beside it: after `tools/bench-reserve.sh reserve 1,2,3,4` the caller's
# slice loses CPUs 8-39 and a bare `taskset -c 8-39` fails, so launch it as
#   tools/bench-reserve.sh run profile-2137 8-39 research/2137-ranked-cascade-stage/profile-deg10.sh
# and `tools/bench-reserve.sh release` afterwards. Ran once, 2026-12-18 (`docs/research/2137-ranked-cascade-p620.md` §9).
set -euo pipefail

BIN=/buildcache/cargo-target/zeebra-2137/target/release/examples/m34_matrix
BIN_SHA=1ce0fd33b4f6307bee7b19b6f2f1ec6dfeba4a5f15d4d3eb567977eaedf62e15
REC=/buildcache/bench-jobs/e6af6e268f73/inputs/babybear__bilinear-9x9-s1/record/record.json
REC_SHA=eae90fb752d12fd649aa34c42d8eaabf2f963323760d688b2ce08a2bfdaa61d9
CPUS=8-39
DELAY_S=${DELAY_S:-120}          # elimination seconds into degree 10 before recording (past setup)
RECORD_S=${RECORD_S:-720}        # recording length
FREQ=${FREQ:-199}                # samples per second per thread
WAIT_LIMIT_S=${WAIT_LIMIT_S:-2400}
OUT=${OUT:-/buildcache/cargo-target/zeebra-2137/profile-deg10/$(date -u +%Y%m%dT%H%M%SZ)}

mkdir -p "$OUT"
exec > >(tee -a "$OUT/driver.log") 2>&1
echo "out $OUT"

[ "$(sha256sum "$BIN" | cut -d' ' -f1)" = "$BIN_SHA" ] || { echo "binary hash mismatch" >&2; exit 2; }
[ "$(sha256sum "$REC" | cut -d' ' -f1)" = "$REC_SHA" ] || { echo "record hash mismatch" >&2; exit 2; }
command -v perf >/dev/null || { echo "perf not found" >&2; exit 2; }
# Refuse if the reserved CPUs are not ours: taskset fails with EINVAL when the cpuset excludes them.
taskset -c "$CPUS" true || { echo "CPUs $CPUS not available (reservation?)" >&2; exit 2; }

HB="$OUT/heartbeat.json"
export TMPDIR="$OUT/tmp"; mkdir -p "$TMPDIR"

taskset -c "$CPUS" "$BIN" --catalog "$REC" --id bilinear-9x9-s1@babybear --workers 32 --task gb \
  --engine adaptive --wall-s 3300 --live-budget-mb 274878 --matrix-side 100000000 --conversion-mb 274878 \
  --conversion-dimension 40000 --stages --heartbeat "$HB" --memory-ceiling 274877906944 --ranked-cascade \
  > "$OUT/reply.json" 2> "$OUT/solver.stderr" &
PID=$!
echo "$PID" > "$OUT/solver.pid"
echo "solver pid $PID, started $(date -u +%FT%TZ)"

stop_solver() {
  if kill -0 "$PID" 2>/dev/null; then
    kill -TERM "$PID" 2>/dev/null || true
    for _ in $(seq 1 30); do kill -0 "$PID" 2>/dev/null || break; sleep 1; done
    kill -KILL "$PID" 2>/dev/null || true
  fi
  wait "$PID" 2>/dev/null || true
}
trap stop_solver EXIT

# Reads one field of the heartbeat; prints nothing while the file is absent or mid-rename.
beat() {
  python3 -I -c 'import json,sys
try: d=json.load(open(sys.argv[1]))
except Exception: sys.exit(0)
c=d.get("counts") or {}
print(c.get("degree",""), d.get("open_stage",""), int((d.get("open_stage_ns") or 0)/1e9), int((d.get("elapsed_ns") or 0)/1e9))' "$HB"
}

start=$SECONDS
while :; do
  kill -0 "$PID" 2>/dev/null || { echo "solver exited before degree 10" >&2; exit 1; }
  read -r deg stage open_s elapsed < <(beat; echo "")
  if [ "${deg:-0}" = 10 ] && [ "$stage" = elimination ] && [ "${open_s:-0}" -ge "$DELAY_S" ]; then
    echo "degree 10 elimination open ${open_s}s at elapsed ${elapsed}s; recording ${RECORD_S}s"
    break
  fi
  [ $((SECONDS - start)) -lt "$WAIT_LIMIT_S" ] || { echo "degree 10 not reached in ${WAIT_LIMIT_S}s" >&2; exit 1; }
  sleep 5
done
cp "$HB" "$OUT/heartbeat-at-record-start.json"

# One session, user mode only, attached to every thread of the solver.
DEBUGINFOD_URLS='' perf record -q -e cycles:u -F "$FREQ" -p "$PID" -o "$OUT/perf.data" -- sleep "$RECORD_S" \
  || echo "perf record rc $?"
cp "$HB" "$OUT/heartbeat-at-record-end.json"
stop_solver
trap - EXIT
echo "solver stopped $(date -u +%FT%TZ)"

DEBUGINFOD_URLS='' perf report -i "$OUT/perf.data" --no-children --sort symbol --stdio 2>/dev/null \
  | head -200 > "$OUT/top-symbols.txt"
DEBUGINFOD_URLS='' perf report -i "$OUT/perf.data" --no-children --sort pid,symbol --stdio 2>/dev/null \
  | head -400 > "$OUT/top-tid-symbols.txt"
# Per-thread samples by symbol; `ip` is required or the symbol column is empty.
DEBUGINFOD_URLS='' perf script -i "$OUT/perf.data" -F pid,tid,ip,sym 2>/dev/null | gzip > "$OUT/samples.txt.gz"
# Lines are `pid/tid ip symbol...`; samples with ip 0 carry no user symbol. Counts are samples, not cycles.
zcat "$OUT/samples.txt.gz" | awk '{split($1,p,"/"); tid=p[2]; sym=($3==""?"[none]":$3); n[tid" "sym]++; t[tid]++} END {for (k in n) {split(k,a," "); printf "%s\t%d\t%.3f\t%s\n", a[1], n[k], n[k]/t[a[1]], a[2]}}' \
  | sort -k1,1n -k2,2nr | awk -F'\t' '{if (c[$1]++ < 8) print}' > "$OUT/per-thread-top8.tsv"
du -sh "$OUT"
echo "done $(date -u +%FT%TZ), wall $((SECONDS)) s"
