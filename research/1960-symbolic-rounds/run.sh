#!/usr/bin/env bash
# The laptop count of #1960. Argument: the built `signature_symbolic_rounds`. stdout is the record.
#
# One fresh process per attempt, never two at once. Per repetition and row: plain then armed at
# one worker, plain then armed at eight. `ROWS`, `REPS`, `FIRST` (the first repetition's number)
# and `WORKERS` override the defaults; README.md lists the passes of the committed record.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
binary="$1"
rows="${ROWS:-mq-full-12 katsura-12 katsura-13 eco-13}"
reps="${REPS:-3}"
first="${FIRST:-1}"
workers="${WORKERS:-1 8}"
for rep in $(seq "$first" "$((first + reps - 1))"); do
    for row in $rows; do
        for w in $workers; do
            python3 "$here/collect.py" "$binary" "$row/$w/plain/$rep" "$row/$w/armed/$rep"
        done
    done
done
