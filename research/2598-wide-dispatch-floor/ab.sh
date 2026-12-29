#!/usr/bin/env bash
# #2598's gate: transform_tree_ab mode=dispatch from the base and the new build, three runs each,
# alternating, per field. Usage: ab.sh <base binary> <new binary> <out dir>
set -euo pipefail
base=$1 new=$2 out=$3
mkdir -p "$out"
small=20,40,64,100,128,129,160,192,208,224,240,256,257,288,320,336,352,384,448,512,513,768,1024,1025,2048,2049,4096,8192,16384
for field in bn254 bls12-381 pallas; do
  sizes=$small
  [ "$field" = bn254 ] && sizes=$small,65536
  for run in 1 2 3; do
    for build in base new; do
      bin=$base
      [ "$build" = new ] && bin=$new
      uptime >> "$out/load.txt"
      "$bin" "$field" mode=dispatch sizes=$sizes reps=3 rounds=3 > "$out/$build-$field-r$run.txt"
    done
  done
done
