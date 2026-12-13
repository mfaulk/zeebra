#!/bin/bash
# #1937: the reducer search's support mask, on against off in one build (m34-1937), three
# interleaved pairs per row, staged (symbolic_ns) and unstaged (the call), and one --divmask count.
S=${S:?set S to the scratch directory holding m34-1937 and the catalogs}
OUT=$S/r1937
mkdir -p "$OUT"
: > "$OUT/read.jsonl"
: > "$OUT/count.jsonl"
B=$S/m34-1937
COMMON="--engine f4 --workers 1 --task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900"
ROWS="cat1.json:poseidon2-air-chain-1@babybear cat2.json:poseidon2-air-chain-2@babybear cat1935.json:katsura-11@m31 cat1935.json:mq-dense-16-s16@m31"
for row in $ROWS; do
  cat=${row%%:*}; id=${row#*:}
  line=$("$B" --catalog "$S/$cat" --id "$id" $COMMON --divmask 2>/dev/null)
  echo "{\"row\":\"$id\",\"reply\":$line}" >> "$OUT/count.jsonl"
  for r in 1 2 3; do
    for staged in 1 0; do
      if [ $(( (r + staged) % 2 )) = 0 ]; then order="on off"; else order="off on"; fi
      for arm in $order; do
        flags=""; [ $staged = 1 ] && flags="--stages"
        [ $arm = off ] && flags="$flags --no-reducer-support-mask"
        line=$("$B" --catalog "$S/$cat" --id "$id" $COMMON $flags 2>/dev/null)
        echo "{\"row\":\"$id\",\"rep\":$r,\"arm\":\"$arm\",\"staged\":$staged,\"reply\":$line}" >> "$OUT/read.jsonl"
      done
    done
  done
  echo "$id done"
done
