#!/bin/bash
# #1935: the remainder split on four rows (staged branch runs) and the switch-off control
# (branch against main, stages off, three interleaved pairs).
S=${S:?set S to the scratch directory holding the builds and catalogs}
B=$S/tgt-1935/release/examples/m34_matrix
M=$S/tgt-main/release/examples/m34_matrix
OUT=$S/r1935
mkdir -p "$OUT"
: > "$OUT/staged.jsonl"
: > "$OUT/control.jsonl"
COMMON="--engine f4 --workers 1 --task gb --live-budget-mb 68720 --matrix-side 100000000 --wall-s 900"
ROWS="cat1.json:poseidon2-air-chain-1@babybear cat2.json:poseidon2-air-chain-2@babybear cat1935.json:katsura-11@m31 cat1935.json:mq-dense-16-s16@m31"
for row in $ROWS; do
  cat=${row%%:*}; id=${row#*:}
  for r in 1 2; do
    line=$("$B" --catalog "$S/$cat" --id "$id" $COMMON --stages 2>/dev/null)
    echo "{\"row\":\"$id\",\"rep\":$r,\"reply\":$line}" >> "$OUT/staged.jsonl"
  done
  for r in 1 2 3; do
    for arm in branch main; do
      if [ "$arm" = branch ]; then bin=$B; else bin=$M; fi
      line=$("$bin" --catalog "$S/$cat" --id "$id" $COMMON 2>/dev/null)
      echo "{\"row\":\"$id\",\"rep\":$r,\"arm\":\"$arm\",\"reply\":$line}" >> "$OUT/control.jsonl"
    done
  done
  echo "$id done"
done
