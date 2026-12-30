#!/usr/bin/env bash
# The exploratory sweep: a build with probe.patch applied, every short-operand floor in turn,
# three rounds interleaved, the dispatch floor forced to 0. Usage: probe.sh <probe binary> <field>
# <sizes> "<floors>" <out dir>. A floor of 1 is the base rule (the product's length alone).
set -euo pipefail
bin=$1 field=$2 sizes=$3 floors=$4 out=$5
mkdir -p "$out"
for round in 1 2 3; do
  for f in $floors; do
    ZB_PROBE_FROM=0 ZB_PROBE_SHORT=$f "$bin" "$field" mode=dispatch sizes="$sizes" reps=3 rounds=1 \
      > "$out/$field-s$f-r$round.txt"
  done
done
