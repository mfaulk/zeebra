#!/bin/bash
# guard.sh BIN CATDIR OUT REPS WORKERS CPUS ID...: the default route (`--engine adaptive`) with
# and without `--pairs-team`, one binary, the two arms back to back on each row, their order
# rotated by repetition. No stage clocks: these are timing records.
set -u
here=$(cd "$(dirname "$0")" && pwd)
bin=$1 cat=$2 out=$3 reps=$4 workers=$5 cpus=$6
shift 6
grep -q 'Cpus_allowed_list:.*0-127' /proc/self/status || { echo "cpuset changed" >&2; grep Cpus_allowed_list /proc/self/status >&2; }
for rep in $(seq 1 "$reps"); do
    for id in "$@"; do
        if [ $((rep % 2)) -eq 1 ]; then arms="off on"; else arms="on off"; fi
        for arm in $arms; do
            extra=(--engine adaptive)
            [ "$arm" = on ] && extra+=(--pairs-team)
            bash "$here/run.sh" "$out" "$arm" "$bin" "$cat/$id.json" "$id" "$workers" "$cpus" "${extra[@]}"
        done
    done
done
