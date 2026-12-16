#!/usr/bin/env bash
set -u
cd /buildcache/cargo-target/zeebra-2156/runs
for f in babybear goldilocks; do
  for w in 8 32; do
    ./run.sh bilinear-5x5-s1@$f $w 5
    ./run.sh bilinear-6x6-s1@$f $w 5
    ./run.sh bilinear-4x12-s1@$f $w 3
  done
done
for f in babybear goldilocks; do
  for w in 8 32; do
    ./run.sh bilinear-7x7-s1@$f $w 2
  done
done
echo ALLDONE >> summary.txt
