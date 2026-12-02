#!/usr/bin/env bash
# #1308: conventional F4 with the lane off (`base`) against `--lane --lane-min-reuse M` for each M,
# interleaved, one worker, one line per attempt.
#
#   BIN=<sig_f4_study> sweep.sh OUT REPS "M1 M2 ..." "field row" ...
#
# BIN is `sig_f4_study` built with `--features research-sigf4`.
set -euo pipefail
: "${BIN:?}"
OUT=${1:?}; REPS=${2:?}; MINS=${3:?}
shift 3
: >"$OUT"
for spec in "$@"; do
  read -r field row <<<"$spec"
  for rep in $(seq 1 "$REPS"); do
    for arm in base $MINS; do
      flags=()
      [ "$arm" = base ] || flags=(--lane --lane-min-reuse "$arm")
      "$BIN" --generate --field "$field" --name "$row" --engine f4 --workers 1 --digest-only \
        --stages "${flags[@]}" | python3 -c '
import json, sys
r = json.load(sys.stdin)
s = r["statistics"]["stages"]
print(json.dumps(dict(arm=sys.argv[1], row=sys.argv[2] + "@" + sys.argv[3], rep=int(sys.argv[4]),
                      call_ns=r["call_ns"], forward_ns=s["forward_ns"], digest=r["basis_m33"])))' \
        "$arm" "$row" "$field" "$rep" >>"$OUT"
    done
  done
done
