#!/bin/bash
# Alternate the base and new builds of transform_tree_ab's dispatch mode, round by round.
cd "${1:-.}"  # the directory holding tt_base and tt_new
S=20,40,64,100,128,129,140,160,192,224,256,257,300,320,352,368,383,384,400,448,512,640,768,1024,1536,2048,3072,4096,8192,16384,32768,65536
for r in 1 2 3; do
  for f in goldilocks p64; do
    if [ $((r % 2)) = 1 ]; then order="base new"; else order="new base"; fi
    for b in $order; do
      uptime >> runs/load.txt
      ./tt_$b $f mode=dispatch sizes=$S reps=3 rounds=3 > runs/$b-$f-r$r.txt
    done
  done
done
echo finished
