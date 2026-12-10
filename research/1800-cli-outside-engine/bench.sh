#!/bin/bash
# #1800: interleaved reads of the `zeebra` command line's stage clocks.
#
#   bench.sh INPUTS REFERENCE OUT REPS ARM=BINARY...
#
# INPUTS holds k9.ms, chandrasekhar-h-12.ms and mq12.ms; REFERENCE holds main's answers as
# out-main-<row>.txt, and every run's answer is compared with it byte for byte. THREADS sets -t
# (default 1). One line per stage per run: arm, row, repetition, stage, milliseconds; the solver's
# `[zeebra] basis` line is recorded as `engine`, and `/usr/bin/time -l` gives the process's wall
# and user+sys time.
set -u
INPUTS=$1; REFERENCE=$2; OUT=$3; REPS=$4; shift 4
WORK=$(mktemp -d)
: > "$OUT"
for rep in $(seq 1 "$REPS"); do
  for row in k9 chandrasekhar-h-12 mq12; do
    for spec in "$@"; do
      arm=${spec%%=*}; bin=${spec#*=}
      err=$WORK/$arm-$row.err
      /usr/bin/time -l "$bin" -t "${THREADS:-1}" -v -f "$INPUTS/$row.ms" -o "$WORK/$arm-$row.out" 2> "$err"
      grep -E "^\[zeebra\] (cli |basis:)" "$err" | sed -E "s/^\[zeebra\] basis:/[zeebra] cli engine:/" |
        sed -E 's/^\[zeebra\] cli (.*): ([0-9.]+) ms$/\1\t\2/' |
        while IFS=$'\t' read -r stage ms; do
          printf '%s\t%s\t%s\t%s\t%s\n' "$arm" "$row" "$rep" "$stage" "$ms"
        done >> "$OUT"
      awk -v a="$arm" -v r="$row" -v p="$rep" '/ real /{
        printf "%s\t%s\t%s\twall(time)\t%.1f\n", a, r, p, $1 * 1000
        printf "%s\t%s\t%s\tcpu(user+sys)\t%.1f\n", a, r, p, ($3 + $5) * 1000 }' "$err" >> "$OUT"
      cmp -s "$WORK/$arm-$row.out" "$REFERENCE/out-main-$row.txt" ||
        echo "DIFFERS: $arm $row $rep" >> "$OUT"
    done
  done
done
rm -rf "$WORK"
