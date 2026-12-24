#!/usr/bin/env bash
# #1854: which seeded Feistel-MiMC T-PT1 rows have a base-field point, by the Zeebra arm of
# tools/external/point_pipeline.py. Existence only: the times in the records are not a read.
#
#   research/1854-feistel-mimc-seeds/survey.sh EXAMPLES OUT.jsonl ROW...
#
# EXAMPLES is a release `examples` directory with m34_matrix.
set -uo pipefail
if [ "$#" -lt 3 ]; then
  sed -n '2,7p' "$0" >&2
  exit 64
fi
examples="$1" out="$2"
shift 2
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
driver="$here/../../tools/external/point_pipeline.py"
status=0
for row in "$@"; do
  python3 "$driver" run --arm zeebra --row "$row" --workers 8 --wall-s 1200 --rss-mib 16384 \
    --bin "$examples" >> "$out" || status=1
done
exit "$status"
