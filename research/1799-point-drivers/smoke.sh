#!/usr/bin/env bash
# #1799's laptop smoke: every arm of tools/external/point_pipeline.py on small T-PT1 rungs, one
# attempt a cell, written to records.jsonl. Development figures, not a baseline.
#
#   research/1799-point-drivers/smoke.sh EXAMPLES GROBX_DRIVER MSOLVE FLINT_PRIMITIVES OUT.jsonl
#
# EXAMPLES is a release `examples` directory with m34_matrix and sig_f4_study
# (`--features research-sigf4`).
set -uo pipefail
if [ "$#" -ne 5 ]; then
  sed -n '2,8p' "$0" >&2
  exit 64
fi
examples="$1" grobx="$2" msolve="$3" roots="$4" out="$5"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
driver="$here/../../tools/external/point_pipeline.py"
rows="pt-feistel-mimc-r3@w59 pt-poseidon2-rf2-rp1-s0@goldilocks pt-poseidon2-rf2-rp0-s3@koalabear
pt-poseidon2-rf2-rp2-s0@koalabear mq-dense-8-s8@gf31 mq-dense-8-s8@m31 mq-dense-8-s8@w59"
: > "$out"
status=0
for row in $rows; do
  for arm in zeebra msolve grobx; do
    python3 "$driver" run --arm "$arm" --row "$row" --workers 1 --wall-s 300 --rss-mib 8192 \
      --bin "$examples" --grobx "$grobx" --msolve "$msolve" --roots "$roots" >> "$out"
    rc=$?
    [ "$rc" -eq 0 ] || status=1
  done
done
exit "$status"
