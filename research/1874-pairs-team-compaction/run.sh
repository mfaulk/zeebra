#!/bin/bash
# run.sh OUT LABEL BIN CATALOG ID WORKERS CPUS [extra m34_matrix args...]
# One pinned attempt; appends {"label", "workers", "id", "rc", "rss_kb", "count", "reply"} to OUT.
# A run past 900 s is killed by its PID.
set -u
out_file=$1 label=$2 bin=$3 catalog=$4 id=$5 workers=$6 cpus=$7
shift 7
dir=$(dirname "$out_file")
out=$(mktemp "$dir/attempt.XXXXXX")
err=$(mktemp "$dir/attempt.XXXXXX")
/usr/bin/time -v taskset -c "$cpus" "$bin" --catalog "$catalog" --id "$id" --workers "$workers" \
    --task gb --require-pinned "$@" > "$out" 2> "$err" &
pid=$!
waited=0
while kill -0 "$pid" 2>/dev/null; do
    if [ "$waited" -ge 900 ]; then
        pkill -P "$pid" 2>/dev/null
        kill "$pid" 2>/dev/null
        echo "killed $label $id after 900 s" >&2
        break
    fi
    sleep 1
    waited=$((waited + 1))
done
wait "$pid"
rc=$?
python3 -I "$(dirname "$0")/record.py" "$label" "$workers" "$id" "$rc" "$cpus" "$out" "$err" "$*" >> "$out_file"
rm -f "$out" "$err"
