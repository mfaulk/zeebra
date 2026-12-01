#!/usr/bin/env bash
#
# #1415 step 1: the sampled runs and the per-batch counts behind `tables.md`.
#
#   run.sh <target dir> <inputs dir> <out dir> <cpu>
#
# <target dir> holds `release/examples/sig_f4_study` (`--features research-sigf4`) and
# `reuse/release/examples/sig_f4_study` (`--features research-reuse`); <inputs dir> is what
# `research/1163-m35-confirmation/confirm.py inputs` wrote.
set -euo pipefail

target="$1" inputs="$2" out="$3" cpu="$4"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
profile="$here/../1272-m35-gap-profile/profile.py"
rows=(
  'eco-13|eco-13@wide64|wide64|'
  'ch-13|gen-chandrasekhar-h-13@wide64|wide64|'
  'katsura-12|katsura-12@wide64|wide64|'
  'eco-13 id-terms|eco-13@wide64|wide64|--id-terms'
  'ch-13 id-terms|gen-chandrasekhar-h-13@wide64|wide64|--id-terms'
  'katsura-12 id-terms|katsura-12@wide64|wide64|--id-terms'
)

mkdir -p "$out"
rm -f "$out/rss.jsonl" "$out/counts.jsonl"
for _ in 1 2 3; do
  python3 "$profile" zeebra --bin "$target/release/examples/sig_f4_study" \
    --catalog "$inputs/catalog.json" --cpu "$cpu" --sample 0.02 --out "$out/rss.jsonl" "${rows[@]}"
done
# The census is untimed and holds its own ledger, so its resident memory is not read.
python3 "$profile" zeebra --bin "$target/reuse/release/examples/sig_f4_study" \
  --catalog "$inputs/catalog.json" --cpu "$cpu" --wall 1500 --out "$out/counts.jsonl" \
  "${rows[@]/%/ --tail-store}"
gzip -9 -n -c "$out/rss.jsonl" > "$here/records/rss.jsonl.gz"
gzip -9 -n -c "$out/counts.jsonl" > "$here/records/counts.jsonl.gz"
python3 "$here/count.py" tables "$here/records/rss.jsonl.gz" "$here/records/counts.jsonl.gz" > "$here/tables.md"
