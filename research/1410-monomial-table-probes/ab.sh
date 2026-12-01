#!/usr/bin/env bash
# Interleaved A/B on the laptop: ab.sh <out.jsonl> <workers> <reps> <arms> <id>...
# <arms> is a comma list of NAME:BINARY:ENV=VALUE. Arm order rotates each repetition.
set -euo pipefail
out="$1"; workers="$2"; reps="$3"; IFS=',' read -r -a arms <<< "$4"; shift 4
: "${CATALOG:?catalog.json}"
n=${#arms[@]}
for rep in $(seq 1 "$reps"); do
  for id in "$@"; do
    for k in $(seq 0 $((n - 1))); do
      arm="${arms[$(((k + rep) % n))]}"
      name="${arm%%:*}"; rest="${arm#*:}"; bin="${rest%%:*}"; setting="${rest#*:}"
      load="$(sysctl -n vm.loadavg | awk '{print $2}')"
      env "$setting" "$bin" --catalog "$CATALOG" --id "$id" --engine adaptive \
        --workers "$workers" --wall-s 900 \
        | python3 -c "import json,sys; d=json.load(sys.stdin); d.update(arm='$name', rep=$rep, load=$load, workers=$workers); print(json.dumps(d))" \
        >> "$out"
    done
  done
done
