#!/bin/bash
# read.sh REPS WORKERS ROW... : every arm once a repetition, arm order rotated by repetition.
here=$(cd "$(dirname "$0")" && pwd)
# CAND and BASE: the two m34_matrix binaries (research-sigf4), from the environment.
: "${CAND:?the candidate m34_matrix}" "${BASE:?the baseline m34_matrix}"
reps=$1 workers=$2
shift 2
arms=("off|$CAND|-|" "base-on|$BASE|-|--pairs-team" "on16|$CAND|16|--pairs-team"
      "on32|$CAND|32|--pairs-team" "on64|$CAND|64|--pairs-team")
n=${#arms[@]}
for rep in $(seq 0 $((reps - 1))); do
    for row in "$@"; do
        for i in $(seq 0 $((n - 1))); do
            arm=${arms[$(( (i + rep) % n ))]}
            IFS='|' read -r label bin block flag <<< "$arm"
            echo "$(date +%T) rep $rep $row $label" >&2
            bash "$here/run.sh" "$label" "$bin" "$here/rows/$row.json" "$row" "$workers" "$block" \
                --engine sig $flag
        done
    done
done
