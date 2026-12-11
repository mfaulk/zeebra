#!/usr/bin/env bash
# #1807's existence smoke (plan §5, #1827): does each confirmation seed have a base-field point?
# Unpinned development attempts, one a cell; the outcomes are the result, the times are not figures.
#
#   research/1807-integration/smoke.sh M34_MATRIX GROBX_DRIVER FLINT_PRIMITIVES SCRATCH OUT.jsonl ROW...
set -uo pipefail
if [ "$#" -lt 6 ]; then
  sed -n '2,5p' "$0" >&2
  exit 64
fi
zeebra="$1" grobx="$2" roots="$3" scratch="$4" out="$5"
shift 5
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
driver="$here/../../tools/external/point_pipeline.py"
for row in "$@"; do
  for arm in zeebra grobx; do
    python3 "$driver" run --arm "$arm" --row "$row" --workers 8 --wall-s 600 --rss-mib 65536 \
      --tier discovery --zeebra "$zeebra" --grobx "$grobx" --roots "$roots" --scratch "$scratch" >> "$out"
  done
done
