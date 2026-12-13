#!/bin/bash
# #1936: the cached and prefiltered pair update (m34-1936) against #1935's build (m34-1935),
# three interleaved pairs per row, staged (for pairs_ns) and unstaged (for the call).
S=${S:?set S to the scratch directory holding m34-1935, m34-1936 and the catalogs}
OUT=$S/r1936
mkdir -p "$OUT"
: > "$OUT/read.jsonl"
COMMON="--engine f4 --workers 1 --task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900"
ROWS="cat1.json:poseidon2-air-chain-1@babybear cat2.json:poseidon2-air-chain-2@babybear cat1935.json:katsura-11@m31 cat1935.json:mq-dense-16-s16@m31"
for row in $ROWS; do
  cat=${row%%:*}; id=${row#*:}
  for r in 1 2 3; do
    for staged in 1 0; do
      if [ $(( (r + staged) % 2 )) = 0 ]; then order="1936 1935"; else order="1935 1936"; fi
      for arm in $order; do
        flag=""; [ $staged = 1 ] && flag="--stages"
        line=$("$S/m34-$arm" --catalog "$S/$cat" --id "$id" $COMMON $flag 2>/dev/null)
        echo "{\"row\":\"$id\",\"rep\":$r,\"arm\":\"$arm\",\"staged\":$staged,\"reply\":$line}" >> "$OUT/read.jsonl"
      done
    done
  done
  echo "$id done"
done
