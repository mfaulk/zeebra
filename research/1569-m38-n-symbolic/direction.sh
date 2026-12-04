#!/bin/bash
# #1569: packed monomial keys off against on, from one m34_matrix binary.
#
#   direction.sh BIN CATALOG OUT.jsonl REPS ROW...
#
# Each repetition runs every row's two arms back to back, in a fresh process each, one worker,
# with --stages; the arm order alternates by repetition. One JSON line per run, with the one-minute
# load average beside it.
set -u
BIN=$1; CATALOG=$2; OUT=$3; REPS=$4; shift 4
for rep in $(seq 1 "$REPS"); do
  for id in "$@"; do
    if [ $((rep % 2)) -eq 1 ]; then arms="off on"; else arms="on off"; fi
    for arm in $arms; do
      flag=""
      [ "$arm" = on ] && flag="--packed-keys"
      line=$("$BIN" --catalog "$CATALOG" --id "$id" --engine sig --workers 1 --stages $flag 2>/dev/null | tr -d '\n')
      if [ "$(uname)" = Darwin ]; then
        load=$(sysctl -n vm.loadavg | awk '{print $2}')
      else
        load=$(cut -d' ' -f1 /proc/loadavg)
      fi
      echo "{\"rep\": $rep, \"arm\": \"$arm\", \"load1\": $load, \"out\": $line}" >> "$OUT"
    done
  done
  echo "rep $rep done" >&2
done
