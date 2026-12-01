#!/usr/bin/env bash
# The #1416 reads: Noon-9 and Noon-10 at 2^64 - 353, one worker, pinned and interleaved.
#
#   session.sh OUT
#
# Environment (all required):
#   INPUTS  the M36 panel's inputs (research/m36-scoreboard/scoreboard.py inputs), which hold
#           wide64/noon-{9,10}/{record,grobx,grobx-plain}.json
#   FAT     sig_f4_study, --profile release-fat --features research-sigf4
#   SPLIT   sig_f4_study, --release --features research-sigf4-split,research-sigf4-usage
#   GROBX   the stock grobx driver;  GATED  the #1332 gated driver
#   CPU     the CPU every attempt is pinned to
#
# Writes OUT/{paired-noon-9,paired-noon-10,grobx-plain-noon-9,conventional,split}.jsonl.gz. It does
# not reserve CCDs: the note reads ratios and shares only.
set -euo pipefail
: "${INPUTS:?}" "${FAT:?}" "${SPLIT:?}" "${GROBX:?}" "${GATED:?}" "${CPU:?}"
OUT=${1:?usage: session.sh OUT}
mkdir -p "$OUT"

# One reply as one line, tagged with its arm, without the texts (Noon-10's basis is 518 MB).
slim() { # arm rep
  python3 -c '
import json, sys
r = json.load(sys.stdin)
for k in ("basis", "input", "input_text", "generator_echoes", "checker_echoes", "cofactors"):
    r.pop(k, None)
r["arm"], r["rep"] = sys.argv[1], int(sys.argv[2])
r["load1"] = float(open("/proc/loadavg").read().split()[0])
print(json.dumps(r))' "$1" "$2"
}

zeebra() { # binary row engine [flags...]
  local bin=$1 row=$2 engine=$3
  shift 3
  taskset -c "$CPU" "$bin" --field wide64 --name "$row@wide64" \
    --catalog "$INPUTS/wide64/$row/record.json" --workers 1 --digest-only --engine "$engine" "$@"
}

paired() { # row reps
  local row=$1 reps=$2 rep
  for rep in $(seq 1 "$reps"); do
    zeebra "$FAT" "$row" entry | slim zeebra-entry "$rep"
    zeebra "$FAT" "$row" sigf4 | slim zeebra-sigf4 "$rep"
    taskset -c "$CPU" "$GROBX" "$INPUTS/wide64/$row/grobx.json" | slim grobx "$rep"
    taskset -c "$CPU" "$GATED" "$INPUTS/wide64/$row/grobx.json" | slim grobx-gated "$rep"
  done
}

paired noon-9 5 | gzip -9 >"$OUT/paired-noon-9.jsonl.gz"
paired noon-10 2 | gzip -9 >"$OUT/paired-noon-10.jsonl.gz"
{
  "$GROBX" "$INPUTS/wide64/noon-9/grobx-plain.json" | slim grobx-plain 1
  "$GATED" "$INPUTS/wide64/noon-9/grobx-plain.json" | slim grobx-gated-plain 1
} | gzip -9 >"$OUT/grobx-plain-noon-9.jsonl.gz"
for row in noon-9 noon-10; do
  zeebra "$FAT" "$row" f4 --stages | slim zeebra-f4 1
done | gzip -9 >"$OUT/conventional.jsonl.gz"
for row in noon-9 noon-10; do
  zeebra "$SPLIT" "$row" sigf4 | slim zeebra-split 1
done | gzip -9 >"$OUT/split.jsonl.gz"
