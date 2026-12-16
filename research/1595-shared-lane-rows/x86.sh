#!/usr/bin/env bash
# #1595's x86 laptop-stage read: two sigf4_held_bytes binaries (the base and the head), each with
# the switch off and on, interleaved with the arm order rotated each round. Unpinned.
# Usage: x86.sh <base binary> <head binary> <rounds> <output.jsonl>
set -euo pipefail
base=${1:?base sigf4_held_bytes} head=${2:?head sigf4_held_bytes}
rounds=${3:?rounds} output=${4:?output .jsonl}
: > "$output"
arms=(base-off base-on head-off head-on)
for round in $(seq 1 "$rounds"); do
    for workers in 1 16; do
        for row in eco-12 eco-13 katsura-11 katsura-12 cyclic-8 noon-9; do
            for k in 0 1 2 3; do
                arm=${arms[$(((k + round) % 4))]}
                bin=$base
                [[ $arm == head-* ]] && bin=$head
                flags=()
                [[ $arm == *-on ]] && flags+=(--shared-lane-reducers)
                json=$("$bin" --field m31 --row "$row" --workers "$workers" ${flags[@]+"${flags[@]}"})
                printf '{"arm":"%s","round":%d,"load":"%s","record":%s}\n' "$arm" "$round" \
                    "$(cut -d' ' -f1 /proc/loadavg)" "$json" >> "$output"
            done
        done
    done
done
