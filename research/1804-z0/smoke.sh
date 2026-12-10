#!/usr/bin/env bash
# #1804's bench-host smoke (plan §10): does each arm's whole pipeline return a verified point on
# one small row per family, and does each declared seed have a point over its field? Unpinned
# development attempts, one a cell; the outcomes are the result, the times are not figures.
#
#   research/1804-z0/smoke.sh EXAMPLES M34_MATRIX GROBX_DRIVER MSOLVE FLINT_PRIMITIVES SCRATCH OUT.jsonl
set -uo pipefail
if [ "$#" -ne 7 ]; then
  sed -n '2,6p' "$0" >&2
  exit 64
fi
examples="$1" zeebra="$2" grobx="$3" msolve="$4" roots="$5" scratch="$6" out="$7"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
driver="$here/../../tools/external/point_pipeline.py"
run() { # run ARM ROW WORKERS WALL
  python3 "$driver" run --arm "$1" --row "$2" --workers "$3" --wall-s "$4" --rss-mib 65536 \
    --tier discovery --bin "$examples" --zeebra "$zeebra" --grobx "$grobx" --msolve "$msolve" \
    --roots "$roots" --scratch "$scratch" >> "$out"
}
: > "$out"
# One small row per family, every arm.
for row in pt-feistel-mimc-r3@w59 pt-poseidon2-rf2-rp1-s0@goldilocks pt-poseidon2-rf2-rp0-s3@koalabear \
           mq-dense-8-s8@gf31 mq-dense-8-s8@m31 mq-dense-8-s8@w59; do
  for arm in zeebra msolve grobx; do run "$arm" "$row" 1 300; done
done
# Existence on the declared seeds and their replacements: Zeebra at 8 workers, grobx beside it
# where the row is small.
for row in pt-poseidon2-rf2-rp2-s2@goldilocks pt-poseidon2-rf2-rp3-s0@koalabear \
           pt-poseidon2-rf2-rp3-s2@koalabear pt-feistel-mimc-r6@w59 pt-feistel-mimc-r8@w59; do
  run zeebra "$row" 8 600
done
for row in pt-feistel-mimc-r6@w59 pt-poseidon2-rf2-rp3-s0@koalabear; do run grobx "$row" 8 600; done
