#!/bin/bash
# overshoot.sh BIN OUT: deadline-to-return of conventional F4 (`extfield_arm --engine zeebra-f4`)
# on fixture cells (#2603; #2600's script with the engine changed). Reads `cell wall workers` lines
# on stdin; the overshoot is the arm's engine wall less the wall.
BIN=$1; OUT=$2; : > "$OUT"
while read -r cell wall workers; do
  [ -z "$cell" ] && continue
  line=$($BIN fx/$cell.sys --engine zeebra-f4 --wall-s $wall --workers $workers)
  ew=$(echo "$line" | grep -o '"engine_wall_s":[0-9.]*' | cut -d: -f2)
  oc=$(echo "$line" | grep -o '"outcome":"[a-z-]*"' | cut -d: -f2)
  echo "$cell wall=$wall workers=$workers outcome=$oc engine_wall=$ew overshoot=$(python3 -c "print(round($ew-$wall,3))")" | tee -a "$OUT"
done
