#!/usr/bin/env bash
# The replay of #2001: capture each row's trace, then run the three replays on it.
#
#   bash run.sh MONOMIAL_TRACE AIR_EXPORT_DIR REPLAY_BIN_DIR SCRATCH > results.jsonl
#
# MONOMIAL_TRACE is the release build of `examples/monomial_trace.rs`, AIR_EXPORT_DIR holds
# `poseidon2_chain.json` and its trace (tests/fixtures/air/README.md), REPLAY_BIN_DIR is
# build.sh's output. One line per reply: {"row", "tool", "reply"}. PASSES (default 5) and ROWS
# (default below) come from the environment. Exit 2 if any replay fails or disagrees.
set -euo pipefail

bin="${1:?MONOMIAL_TRACE}"
air="${2:?AIR_EXPORT_DIR}"
replay="${3:?REPLAY_BIN_DIR}"
scratch="${4:?SCRATCH}"
passes="${PASSES:-5}"
rows="${ROWS:-air:1 air:2 air:3 air:4 mq:11}"
mkdir -p "$scratch"

for row in $rows; do
  kind="${row%%:*}"
  size="${row##*:}"
  trace="$scratch/$kind$size.zbmt"
  if [ "$kind" = air ]; then
    reply="$("$bin" air "$air" "$size" "$trace" --passes "$passes")" || exit 2
  else
    reply="$("$bin" mq "$size" 0 "$trace" --passes "$passes")" || exit 2
  fi
  printf '{"row":"%s","tool":"zeebra","reply":%s}\n' "$row" "$reply"
  mathic="$("$replay/mathic_replay" "$trace" "$passes")" || exit 2
  while IFS= read -r line; do
    printf '{"row":"%s","tool":"mathic","reply":%s}\n' "$row" "$line"
  done <<EOF
$mathic
EOF
  flint="$("$replay/flint_replay" "$trace" "$passes")" || exit 2
  printf '{"row":"%s","tool":"flint","reply":%s}\n' "$row" "$flint"
done
