#!/usr/bin/env bash
# pack.sh T: the working files of a read in T to the committed records beside this script.
# Attempts are gzipped as written; each profile is `profile.py`'s table of its `perf.data`.
set -euo pipefail
t=${1:?usage: pack.sh WORKING_DIR}
here=$(cd "$(dirname "$0")" && pwd)
for name in w1 w8 w1-mq20; do
  gzip -9 -n -c "$t/$name.jsonl" > "$here/$name.jsonl.gz"
done
for data in "$t"/perf-*.data; do
  name=$(basename "$data" .data)
  perf script -i "$data" -F pid,tid,ip,sym 2>/dev/null | python3 "$here/profile.py" 20 \
    > "$here/$name.md"
done
cp "$t/sessions.log" "$here/sessions.log"
python3 "$here/tables.py" > "$here/tables.md"
