#!/usr/bin/env bash
# #2616's gate: transform_tree_ab mode=dispatch from the base and the new build, three runs each,
# alternating, per field. Usage: ab.sh <base binary> <new binary> <out dir>
set -euo pipefail
base=$1 new=$2 out=$3
mkdir -p "$out"
wide=128,129,160,192,200,208,224,240,256,257,288,320,336,512,513,544,576,1024,1025,1056,1088,2048,2049,2112,4096,4097,8193,16384
gold=129,256,257,320,352,384,512,513,544,1024,1025,1056,2048,2049,4096,4097,16384
for field in bn254 bls12-381 pallas goldilocks; do
  sizes=$wide
  [ "$field" = goldilocks ] && sizes=$gold
  for run in 1 2 3; do
    for build in base new; do
      bin=$base
      [ "$build" = new ] && bin=$new
      uptime >> "$out/load.txt"
      "$bin" "$field" mode=dispatch sizes=$sizes reps=3 rounds=3 > "$out/$build-$field-r$run.txt"
    done
  done
done
