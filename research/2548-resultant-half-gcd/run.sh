#!/bin/bash
# usage: B=<scratch dir holding the before and after binaries> run.sh <rounds>
# Exports the jobs with `after`, then times both arms per job, alternating which goes first per
# round, and cmp-s their outputs. Records `<job> <arm> <round> <min_ns of reps=3>` lines.
set -eu
B=${B:-$(cd "$(dirname "$0")" && pwd)}
ROUNDS=${1:-3}
out=$B/results.tsv
: > $out
for n in 512 1024 1025 1280 1536 2048 2560 3072; do
  $B/after export dir=$B/jobs field=bn254fr primitive=resultant n=$n > /dev/null
done
for field in koalabear goldilocks; do
  for n in 512 1024 1535 1536 1537 1538 2047 2048 2049 2050 2560 3072 3584 4096 8192 16384 32768 65536; do
    $B/after export dir=$B/jobs field=$field primitive=resultant n=$n > /dev/null
  done
  for n in 16384 32768 65536; do
    $B/after export dir=$B/jobs field=$field primitive=gcd n=$n > /dev/null
  done
done
for r in $(seq 1 $ROUNDS); do
  for job in $B/jobs/*.job; do
    name=$(basename $job .job)
    if [ $((r % 2)) = 1 ]; then arms="before after"; else arms="after before"; fi
    for arm in $arms; do
      reps=3
      t=$($B/$arm run path=$job reps=$reps out=$B/out-$arm-$name.txt | awk '/^min_ns/{print $2}')
      printf '%s\t%s\t%s\t%s\n' "$name" "$arm" "$r" "$t" >> $out
    done
    cmp -s $B/out-before-$name.txt $B/out-after-$name.txt || echo "MISMATCH $name" >> $out
  done
done
