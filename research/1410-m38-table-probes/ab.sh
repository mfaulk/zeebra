#!/bin/bash
# #1410 (M38): table prefetch arms against off, from one m34_matrix binary.
#
#   ab.sh BIN CATALOG OUT.jsonl WORKERS REPS ARMS ROW...
#
# ARMS is a comma list of --table-prefetch values (off,rolling:8,rolling:16,batched). Each
# repetition runs every row's arms back to back, a fresh process each, with --stages; the arm
# order rotates by repetition. One JSON line per run: the runner's JSON under "out", the arm, the
# one-minute load average, and the process's wall, user and system seconds from /usr/bin/time.
set -u
BIN=$1; CATALOG=$2; OUT=$3; WORKERS=$4; REPS=$5; IFS=',' read -r -a ARMS <<< "$6"; shift 6
n=${#ARMS[@]}
times=$(mktemp)
for rep in $(seq 1 "$REPS"); do
  for id in "$@"; do
    for k in $(seq 0 $((n - 1))); do
      arm=${ARMS[$(((k + rep) % n))]}
      if [ "$(uname)" = Darwin ]; then
        load=$(sysctl -n vm.loadavg | awk '{print $2}')
      else
        load=$(cut -d' ' -f1 /proc/loadavg)
      fi
      line=$(/usr/bin/time -p "$BIN" --catalog "$CATALOG" --id "$id" --engine sig \
        --workers "$WORKERS" --stages --table-prefetch "$arm" 2>"$times" | tr -d '\n')
      real=$(awk '$1 == "real" {print $2}' "$times")
      user=$(awk '$1 == "user" {print $2}' "$times")
      sys=$(awk '$1 == "sys" {print $2}' "$times")
      echo "{\"rep\": $rep, \"arm\": \"$arm\", \"workers\": $WORKERS, \"load1\": $load, \"real_s\": $real, \"user_s\": $user, \"sys_s\": $sys, \"out\": $line}" >> "$OUT"
    done
  done
  echo "rep $rep done" >&2
done
rm -f "$times"
