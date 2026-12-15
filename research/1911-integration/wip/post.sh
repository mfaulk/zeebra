#!/bin/bash
# post.sh REPO: rebuild records.jsonl.gz and tables.md from every job run so far; print the ledger.
set -euo pipefail
W=/buildcache/cargo-target/zeebra-1911-i
cd "$1"
IDS="${IDS:-$W/jobs/ids.txt}"
dirs=$(awk '{print "/buildcache/bench-jobs/" $2}' "$IDS")
python3 research/1911-integration/tables.py extract $dirs --out research/1911-integration/records.jsonl.gz
python3 research/1911-integration/tables.py tables research/1911-integration/records.jsonl.gz > research/1911-integration/tables.md
python3 - "$IDS" research/1911-integration/records.jsonl.gz <<'E'
import gzip, json, sys, collections
names = dict(reversed(line.split()) for line in open(sys.argv[1]))
by = collections.OrderedDict()
for line in gzip.open(sys.argv[2], 'rt'):
    r = json.loads(line)
    by.setdefault(r['job'], []).append(r)
total = 0
for n, (job, rs) in enumerate(by.items(), 1):
    wall = sum(r['process_wall_ns'] or 0 for r in rs) / 3.6e12
    total += wall
    print(f"| {n} | `{names[job]}` | `{job}` | {rs[0]['mode']} | {len(rs)} ({sum(r['flagged'] for r in rs)}) | {wall:.2f} | {total:.2f} |")
print(f'total {total:.3f} h; left {6 - total:.3f} h')
E
