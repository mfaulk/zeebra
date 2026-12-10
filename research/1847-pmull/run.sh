#!/bin/bash
# Interleaved before/after: --kernel loop and one GF(16) row through the signature engine.
D=/private/tmp/claude-501/s/334282445299/scratchpad/m1847
rm -f $D/kernel.jsonl $D/rows.jsonl
for rep in 1 2 3; do
  for side in before after; do
    $D/$side --kernel | sed "s/^{/{\"side\":\"$side\",\"rep\":$rep,/" >> $D/kernel.jsonl
    $D/$side --field gf16 --row mq-n12-m24-s1 --engine sig | sed "s/^{/{\"side\":\"$side\",\"rep\":$rep,/" >> $D/rows.jsonl
  done
done
