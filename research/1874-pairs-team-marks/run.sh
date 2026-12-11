#!/bin/bash
# run.sh LABEL BIN CATALOG ID WORKERS BLOCK [extra m34_matrix args...]
# One attempt; appends {"label":..., "block":..., "rss_kb":..., "reply":...} to records.jsonl.
# BLOCK is ZEEBRA_PAIRS_BLOCK ("-" for unset). A run past 600 s is killed by its PID.
set -u
here=$(cd "$(dirname "$0")" && pwd)
label=$1 bin=$2 catalog=$3 id=$4 workers=$5 block=$6
shift 6
out=$(mktemp "$here/attempt.XXXXXX")
err=$(mktemp "$here/attempt.XXXXXX")
if [ "$block" = "-" ]; then unset ZEEBRA_PAIRS_BLOCK; else export ZEEBRA_PAIRS_BLOCK=$block; fi
/usr/bin/time -l "$bin" --catalog "$catalog" --id "$id" --workers "$workers" --task gb \
    --stages "$@" > "$out" 2> "$err" &
pid=$!
waited=0
while kill -0 "$pid" 2>/dev/null; do
    if [ "$waited" -ge 600 ]; then
        pkill -P "$pid" 2>/dev/null
        kill "$pid" 2>/dev/null
        echo "killed $label $id after 600 s" >&2
        break
    fi
    sleep 2
    waited=$((waited + 2))
done
wait "$pid"
rc=$?
rss=$(awk '/maximum resident set size/ {print $1}' "$err")
python3 -I - "$label" "$block" "$workers" "$id" "$rc" "${rss:-0}" "$out" "$*" >> "$here/records.jsonl" <<'EOF'
import json, sys
label, block, workers, rid, rc, rss, path, extra = sys.argv[1:]
text = open(path).read().strip()
try:
    reply = json.loads(text.splitlines()[-1]) if text else None
except ValueError:
    reply = text[-2000:]
print(json.dumps(dict(label=label, block=block, workers=int(workers), id=rid, rc=int(rc),
                      rss_bytes=int(rss), args=extra, reply=reply)))
EOF
rm -f "$out" "$err"
