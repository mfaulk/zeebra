#!/usr/bin/env bash
# #1414 step 1: the lane census on the five development rows at 2^31 - 1, one worker.
#
#   run.sh <m34_matrix built with --features research-lane-census> <catalog.json> <out.jsonl> [cpu]
#
# Development reads: one pinned CPU, no reservation. Each attempt is a fresh process; the census
# shares are ratios inside one attempt.
set -euo pipefail

matrix="$1" catalog="$2" out="$3" cpu="${4:-12}"
rows=(eco-12@m31 eco-13@m31 katsura-12@m31 gen-chandrasekhar-h-12@m31 mq-full-11-s0@m31)

attempt() { # row arm rep flags...
    local row="$1" arm="$2" rep="$3"
    shift 3
    taskset -c "$cpu" "$matrix" --catalog "$catalog" --id "$row" --workers 1 --wall-s 600 "$@" |
        python3 -c 'import json, sys
reply = json.loads(sys.stdin.read())
reply.update(arm=sys.argv[1], rep=int(sys.argv[2]), cpu=int(sys.argv[3]))
print(json.dumps(reply, sort_keys=True))' "$arm" "$rep" "$cpu" >>"$out"
}

for rep in 1 2 3; do
    for row in "${rows[@]}"; do
        attempt "$row" batches "$rep" --engine sig --stages --lane-census batches
        attempt "$row" arms "$rep" --engine sig --stages --lane-census arms
        attempt "$row" plain "$rep" --engine sig --stages
    done
done
# The scored arm, to confirm the dispatcher takes the signature route with the same counts.
for row in "${rows[@]}"; do
    attempt "$row" adaptive 1 --engine adaptive --lane-census batches
done
