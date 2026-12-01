#!/usr/bin/env bash
# #1438 step 1: the sparse arm's run-length census on the five development rows at 2^31 - 1.
#
#   run.sh <m34_matrix built with --features research-lane-census> <catalog.json> <out.jsonl>
#
# One attempt a row, one worker, signature engine: every count is deterministic, so a repeat adds
# nothing. No clock in the records is read.
set -euo pipefail

matrix="$1" catalog="$2" out="$3"
: >"$out"
for row in eco-12@m31 eco-13@m31 katsura-12@m31 gen-chandrasekhar-h-12@m31 mq-full-11-s0@m31; do
    "$matrix" --catalog "$catalog" --id "$row" --workers 1 --wall-s 1800 \
        --engine sig --stages --lane-census runs >>"$out"
done
