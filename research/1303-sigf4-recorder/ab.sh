#!/usr/bin/env bash
# Paired, interleaved A/B of two m33_qualify binaries on signature-engine rows.
set -euo pipefail
BIN=/buildcache/cargo-target/zeebra-1303-bin
OUT=${1:?out.jsonl}
ROWS=("m31 katsura-11 5 10" "babybear mq-full-12-s0 1 6" "m31 eco-12 3 10" "m31 noon-8 5 10")
for workers in 1 8; do
    if [[ $workers == 1 ]]; then cpus=16; else cpus=16-23; fi
    for spec in "${ROWS[@]}"; do
        read -r field name repeat rounds <<<"$spec"
        for ((r = 0; r < rounds; r++)); do
            if ((r % 2 == 0)); then order="A B"; else order="B A"; fi
            for arm in $order; do
                line=$(taskset -c "$cpus" "$BIN/m33_qualify.$arm" --field "$field" --name "$name" \
                    --engine adaptive --workers "$workers" --repeat "$repeat" | tr -d '\n ')
                printf '{"arm":"%s","round":%d,"load":"%s","run":%s}\n' "$arm" "$r" \
                    "$(cut -d' ' -f1 /proc/loadavg)" "$line" >>"$OUT"
            done
        done
    done
done
