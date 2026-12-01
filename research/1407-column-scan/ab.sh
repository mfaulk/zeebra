#!/usr/bin/env bash
# Interleaved A/B of one binary's `sig` arm with and without the column scan, on whole solves.
#
#   ab.sh <out.jsonl> <workers> <cpus> <reps> <id>...
#
# Arms: `scan` (the default), `touched` (`--no-column-scan`) and `aa` (the default again, the A/A
# control). Order rotates each repetition; one fresh process per solve. Needs BIN and CATALOG.
# EXTRA, when set, is appended to every arm's flags (for instance `--stages`).
set -euo pipefail
out="$1"; workers="$2"; cpus="$3"; reps="$4"; shift 4
: "${BIN:?m34_matrix built with --features research-sigf4}" "${CATALOG:?catalog.json}"
read -r -a extra <<< "${EXTRA:-}"
arms=(touched scan aa)
for rep in $(seq 1 "$reps"); do
  for id in "$@"; do
    for k in 0 1 2; do
      arm="${arms[$(((k + rep) % 3))]}"
      flags=("${extra[@]}")
      [ "$arm" = touched ] && flags+=(--no-column-scan)
      load="$(cut -d' ' -f1 /proc/loadavg)"
      taskset -c "$cpus" "$BIN" --catalog "$CATALOG" --id "$id" --engine sig \
        --workers "$workers" --wall-s 900 "${flags[@]}" \
        | python3 -c "import json,sys; d=json.load(sys.stdin); d.update(arm='$arm', rep=$rep, load=$load); print(json.dumps(d))" \
        >> "$out"
    done
  done
done
