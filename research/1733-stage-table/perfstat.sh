#!/usr/bin/env bash
# perfstat.sh PLACEMENT WORKERS BINARY ARGS...: run BINARY under `perf stat` and print the
# counters, as CSV after a `ZB-PERF` line, on standard error. PLACEMENT `packed` keeps the
# affinity the runner gave; `spread` pins to WORKERS/8 cores of each of the eight CCDs (cores
# 8c..8c+WORKERS/8-1 of CCD c), which the whole-box cpuset allows.
set -u
placement="$1"; workers="$2"; shift 2
events=cycles,instructions,cache-references,cache-misses,L1-dcache-load-misses,dTLB-loads,dTLB-load-misses
out="$(mktemp)"
pin=()
if [ "$placement" = spread ]; then
    per=$((workers / 8)); list=""
    for ccd in 0 1 2 3 4 5 6 7; do list+="$((ccd * 8))-$((ccd * 8 + per - 1)),"; done
    pin=(taskset -c "${list%,}")
fi
"${pin[@]}" perf stat -x, -e "$events" -o "$out" -- "$@"
rc=$?
{ echo ZB-PERF; cat "$out"; } >&2
rm -f "$out"
exit "$rc"
