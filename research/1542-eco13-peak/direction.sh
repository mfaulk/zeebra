#!/bin/bash
# Laptop direction: off vs on, alternating, 3 rounds.
B=$1
OUT=$2
for r in 0 1 2; do
  for row in eco-13 katsura-12; do
    for field in w59 m31; do
      if [ $((r % 2)) -eq 0 ]; then order="off on"; else order="on off"; fi
      for arm in $order; do
        flag=""
        [ $arm = on ] && flag="--narrow-columns"
        $B --field $field --row $row $flag | python3 -c "import json,sys; r=json.load(sys.stdin); print(json.dumps(dict(round=$r, arm='$arm', row=r['row'], field=r['field'], call_ns=r['call_ns'], heap=r['heap_peak_bytes'], digest=r['basis_sha256'])))" >> $OUT
      done
    done
  done
done
