#!/bin/bash
# usage: smaploop.sh CPU N ; f5 arm; dump smaps 1.5 s in; keep the dump when the call's peak is an excursion
BIN=/buildcache/bench-jobs/pinned/sha256/3ae82ea448738f915695e319daed966a384858237e6b829058d36d68e6452101/m34_matrix
K=/buildcache/bench-jobs/pinned/sha256/dd4ec3a342e62edd0993cfa8fc2f1b05f186f8d07eedb1e35d8fe7ff42f7f3e7/m31__katsura-11.record.json
for i in $(seq 1 $2); do
  taskset -c $1 $BIN --catalog $K --id katsura-11@m31 --workers 1 --engine f4 --task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 300 --lane31 --f4-lane64 > out-$1.json &
  pid=$!
  sleep 1.5
  cat /proc/$pid/smaps > smaps-$1-$i.txt 2>/dev/null
  wait $pid
  peak=$(grep -o '"call_peak_rss_bytes": [0-9]*' out-$1.json | grep -o '[0-9]*$')
  echo "$1 $i $peak" >> smap-peaks.txt
  if [ "$peak" -lt 150000000 ] && [ "$i" != 1 ]; then rm -f smaps-$1-$i.txt; fi
done
