#!/usr/bin/env bash
# Interleaved A/B of the experiment binary's arms on whole solves.
#
#   ab.sh <out.jsonl> <workers> <cpus> <reps> <arms> <id>...
#
# <arms> is a comma list of `NAME:ENV=VALUE` (for instance `base:ZB_EXP=0,wide:ZB_EXP=4`). Every arm
# is the same binary ($BIN), so an arm differs from its neighbour by one environment variable and
# nothing else. Arm order rotates each repetition. One fresh process per solve; each record is the
# runner's JSON with `arm`, `rep` and the load average at start added.
set -euo pipefail
out="$1"; workers="$2"; cpus="$3"; reps="$4"; IFS=',' read -r -a arms <<< "$5"; shift 5
: "${BIN:?experiment binary}" "${CATALOG:?catalog.json}"
for rep in $(seq 1 "$reps"); do
  for id in "$@"; do
    for k in $(seq 0 $((${#arms[@]} - 1))); do
      arm="${arms[$(((k + rep) % ${#arms[@]}))]}"
      name="${arm%%:*}"; setting="${arm#*:}"
      load="$(cut -d' ' -f1 /proc/loadavg)"
      env "$setting" taskset -c "$cpus" "$BIN" --catalog "$CATALOG" --id "$id" --engine adaptive \
        --workers "$workers" --wall-s 900 \
        | python3 -c "import json,sys; d=json.load(sys.stdin); d.update(arm='$name', rep=$rep, load=$load); print(json.dumps(d))" \
        >> "$out"
    done
  done
done
