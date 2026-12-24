#!/bin/bash
# #2218: research/1303-sigf4-recorder/ab.sh for a macOS laptop (no taskset, no /proc).
set -euo pipefail
BIN=/private/tmp/claude-501/s/389145133298/scratchpad/bin-2218
OUT=${1:?out.jsonl}
ROWS=("m31 katsura-11 adaptive 5 10" "babybear mq-full-12-s0 adaptive 1 6" "m31 eco-12 adaptive 3 10"
    "m31 noon-8 adaptive 5 10" "m31 katsura-10 f4 3 10")
for workers in 1 8; do
    for spec in "${ROWS[@]}"; do
        read -r field name engine repeat rounds <<<"$spec"
        for ((r = 0; r < rounds; r++)); do
            if ((r % 2 == 0)); then order="A B"; else order="B A"; fi
            for arm in $order; do
                line=$("$BIN/m33_qualify.$arm" --field "$field" --name "$name" \
                    --engine "$engine" --workers "$workers" --repeat "$repeat" | tr -d '\n ')
                load=$(sysctl -n vm.loadavg | awk '{print $2}')
                printf '{"arm":"%s","round":%d,"load":"%s","run":%s}\n' "$arm" "$r" "$load" "$line" >>"$OUT"
            done
        done
    done
done
