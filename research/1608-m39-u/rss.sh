#!/usr/bin/env bash
# Usage: rss.sh Z0_BINARY SIG_BINARY INPUTS [CPU] > rss.jsonl
# Each arm of the pinned read once a row, one process at a time on one CPU outside the bench CCDs
# (8-23, 72-87). Peak RSS is a count of pages, so one run a cell reads it; the times are not a read.
set -euo pipefail
Z0=$1
SIG=$2
INPUTS=$3
CPU=${4:-40}
DEFAULT="m31/katsura-12 m31/katsura-13 m31/mq-full-11-s0 m31/mq-full-12-s0 m31/gen-chandrasekhar-h-12 m31/eco-12 m31/noon-9 w59/katsura-12 w59/mq-full-11-s0 w59/eco-12"

run() { # field row arm binary flags...
    local field=$1 row=$2 arm=$3 bin=$4
    shift 4
    taskset -c "$CPU" "$bin" --catalog "$INPUTS/$field/$row/record.json" --id "$row@$field" \
        --workers 1 --wall-s 300 "$@" | tail -n 1 | ROW="$field/$row" ARM="$arm" python3 -c '
import json, os, sys
r = json.load(sys.stdin)
print(json.dumps(dict(row=os.environ["ROW"], arm=os.environ["ARM"], rss=r["call_peak_rss_bytes"],
                      s=r["call_ns"] / 1e9, digest=r["basis_sha256"], status=r["status"],
                      row_reuse=r.get("row_reuse"))))'
}

for cell in ${ROWS:-$DEFAULT}; do
    field=${cell%/*}
    row=${cell#*/}
    run "$field" "$row" z0 "$Z0" --engine adaptive
    run "$field" "$row" off "$SIG" --engine sig --stages
    run "$field" "$row" reuse "$SIG" --engine sig --stages --row-reuse
    run "$field" "$row" reuse-pk "$SIG" --engine sig --stages --row-reuse --packed-keys
done
