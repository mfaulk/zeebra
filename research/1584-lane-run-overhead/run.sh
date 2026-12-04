#!/usr/bin/env bash
# #1584: the segmented-pivot census on M38's kernel rows at 2^31 - 1, through the dispatcher the
# scoreboard reads.
#
#   run.sh <m34_matrix built with --features research-lane-census> <catalog.json> <out.jsonl>
#
# One attempt a row at one worker: every count is deterministic, so a repeat adds nothing. The
# records' clocks are not read.
set -euo pipefail

matrix="$1" catalog="$2" out="$3"
: >"$out"
for row in eco-13 katsura-12 gen-chandrasekhar-h-12 mq-full-12-s0 noon-9; do
    "$matrix" --catalog "$catalog" --id "$row@m31" \
        --engine adaptive --workers 1 --wall-s 600 --stages --lane-census runs >>"$out"
done
