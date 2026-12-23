#!/usr/bin/env bash
# One arm of the #2266 session: run.sh <label> <m34_matrix binary> <babybear|w59> <scratch dir>
# prints the process wall, call_ns and their difference for noon-10 at one worker on CPU 44.
set -euo pipefail
label=$1 bin=$2 field=$3 scratch=$4
case $field in
    babybear) record=/buildcache/bench-jobs/8a34bb917fcf/inputs/babybear__noon-10/record/record.json ;;
    w59) record=/buildcache/bench-jobs/9a9191db763f/inputs/w59__noon-10/record/record.json ;;
    *) echo "run.sh: unknown field $field" >&2; exit 64 ;;
esac
reply=$scratch/o.$label.$field.json
t0=$(date +%s.%N)
taskset -c 44 "$bin" --catalog "$record" --id "noon-10@$field" --workers 1 --wall-s 300 \
    --engine adaptive >"$reply" 2>"$scratch/e.$label.$field.txt"
t1=$(date +%s.%N)
python3 -I - "$label" "$field" "$t0" "$t1" "$reply" <<'P'
import re
import sys

label, field, t0, t1, path = sys.argv[1:]
text = open(path).read()


def get(key):
    found = re.search(r'"%s": (\d+)' % key, text)
    return found[1] if found else None


call = int(get("call_ns")) / 1e9
wall = float(t1) - float(t0)
digest = get("digest_ns")
sha = re.search(r'"basis_sha256": "(\w{12})', text)[1]
print(
    f"{label:16s} {field:8s} wall={wall:6.2f} call={call:5.2f} outside={wall - call:6.2f} "
    f"digest_ns={int(digest) / 1e9 if digest else float('nan'):.2f} "
    f"rss={int(get('peak_rss_bytes')) / 2**20:.0f}MiB scratch={get('digest_scratch_bytes')} "
    f"renders={get('digest_order_renders')} elements={get('basis_elements')} sha={sha}"
)
P
