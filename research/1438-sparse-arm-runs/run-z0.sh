#!/usr/bin/env bash
# #1438: the run-length census on five M37 scoreboard rows at 2^31 - 1 and 2^64 - 59, through the
# dispatcher the scoreboard reads.
#
#   run-z0.sh <m34_matrix built with --features research-lane-census> <inputs dir> <out.jsonl>
#
# <inputs dir> holds <field>/<row>/record.json, one catalog record a row. One attempt a row at one
# worker: every count is deterministic, so a repeat adds nothing. No clock in the records is read.
set -euo pipefail

matrix="$1" inputs="$2" out="$3"
: >"$out"
for field in m31 w59; do
    for row in katsura-12 eco-13 mq-full-12-s0 gen-chandrasekhar-h-12 noon-9; do
        "$matrix" --catalog "$inputs/$field/$row/record.json" --id "$row@$field" \
            --engine adaptive --workers 1 --wall-s 300 --stages --lane-census runs >>"$out"
    done
done
