#!/bin/bash
# overshoot.sh BIN OUT: deadline-to-return of the in-process Zeebra arm on #2010 cells.
BIN=$1; OUT=$2; : > $OUT
while read cell wall workers; do
  [ -z "$cell" ] && continue
  line=$($BIN fx/$cell.sys --engine zeebra --wall-s $wall --workers $workers)
  ew=$(echo "$line" | grep -o '"engine_wall_s":[0-9.]*' | cut -d: -f2)
  oc=$(echo "$line" | grep -o '"outcome":"[a-z-]*"' | cut -d: -f2)
  echo "$cell wall=$wall workers=$workers outcome=$oc engine_wall=$ew overshoot=$(python3 -c "print(round($ew-$wall,3))")" | tee -a $OUT
done
