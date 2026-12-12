#!/bin/bash
# count.sh BIN CATDIR OUT REPS ID...: the compaction count, --engine sig --stages, pairs team off
# and on at 1 and 8 workers, arm order rotated by repetition.
set -u
here=$(cd "$(dirname "$0")" && pwd)
bin=$1 cat=$2 out=$3 reps=$4
shift 4
grep -q 'Cpus_allowed_list:.*0-127' /proc/self/status || { echo "cpuset changed" >&2; grep Cpus_allowed_list /proc/self/status >&2; }
for rep in $(seq 1 "$reps"); do
    for id in "$@"; do
        if [ $((rep % 2)) -eq 1 ]; then arms="off on"; else arms="on off"; fi
        for arm in $arms; do
            extra=(--engine sig --stages)
            [ "$arm" = on ] && extra+=(--pairs-team)
            bash "$here/run.sh" "$out" "$arm" "$bin" "$cat/$id.json" "$id" 8 40-47 "${extra[@]}"
        done
        bash "$here/run.sh" "$out" off "$bin" "$cat/$id.json" "$id" 1 48 --engine sig --stages
    done
done
