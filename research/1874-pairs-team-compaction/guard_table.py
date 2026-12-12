"""guard_table.py RECORDS.jsonl...: `on` ÷ `off` by row and worker count, paired by repetition.

The two arms of a repetition ran back to back. A cell's ratio is the median of its pairs'
ratios, with the smallest and largest pair beside it, and then the ratio of each arm's fastest
attempt, which other sessions' load can only raise.
"""
import collections
import json
import statistics
import sys

cells = collections.defaultdict(lambda: collections.defaultdict(list))
for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        reply = r['reply']
        if r['rc'] != 0 or not isinstance(reply, dict) or reply.get('status') != 'complete':
            print('bad', r['id'], r['label'], r['workers'], r['rc'], str(reply)[:200], file=sys.stderr)
            continue
        cells[(r['id'], r['workers'])][r['label']].append(r)

print('| Row | Workers | Route | Pairs | `off` s | `on` s | `on` ÷ `off` | min, max | '
      'Fastest `on` ÷ fastest `off` | Peak RSS `on` ÷ `off` | Digest |')
print('|---|--:|---|--:|--:|--:|--:|---|--:|--:|---|')
for (rid, workers), arms in sorted(cells.items()):
    off, on = arms['off'], arms['on']
    n = min(len(off), len(on))
    if n == 0:
        continue
    call = lambda r: r['reply']['call_ns'] / 1e9
    ratios = [call(on[k]) / call(off[k]) for k in range(n)]
    digests = {r['reply']['basis_sha256'] for r in off + on}
    routes = {str(r['reply'].get('route')) for r in off + on}
    rss = statistics.median(r['rss_kb'] for r in on) / statistics.median(r['rss_kb'] for r in off)
    print(f"| `{rid}` | {workers} | {'/'.join(sorted(routes))} | {n} | "
          f"{statistics.median(map(call, off)):.3f} | {statistics.median(map(call, on)):.3f} | "
          f"{statistics.median(ratios):.3f} | {min(ratios):.3f}, {max(ratios):.3f} | "
          f"{min(map(call, on)) / min(map(call, off)):.3f} | {rss:.3f} | "
          f"{'same' if len(digests) == 1 else 'DIFFERENT'} `{sorted(digests)[0][:8]}` |")
