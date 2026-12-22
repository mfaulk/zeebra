"""Summarize read.sh's replies: per row, the median of the per-repetition call ratios off ÷ support
(with range); the staged setup and setup-sort clocks of each arm and the per-repetition
sort ratio support ÷ off against the comparator-sort time #2001 read; and whether every basis digest agrees.
Usage: summarize.py read.jsonl[.gz]"""
import gzip, json, statistics, sys
from collections import defaultdict

path = sys.argv[1]
opener = gzip.open if path.endswith('.gz') else open
rows = [json.loads(line) for line in opener(path, 'rt')]

calls = defaultdict(dict)   # (row, rep) -> arm -> call_ns, unstaged
staged = defaultdict(dict)  # (row, rep) -> arm -> (setup_ns, setup_sort_ns)
digests = defaultdict(set)
failed = []
order = []
for r in rows:
    reply = r['reply']
    if r['row'] not in order:
        order.append(r['row'])
    if not reply or reply.get('status') != 'complete':
        failed.append((r['row'], r['arm'], r['rep'], r['staged']))
        continue
    digests[r['row']].add(reply['basis_sha256'])
    if r['staged']:
        rem = reply['remainder_stages']
        staged[(r['row'], r['rep'])][r['arm']] = (rem['setup_ns'], rem['setup_sort_ns'])
    else:
        calls[(r['row'], r['rep'])][r['arm']] = reply['call_ns']


def spread(values, fmt='{:.2f}'):
    values = sorted(values)
    if not values:
        return '—'
    return f"{fmt.format(statistics.median(values))} ({fmt.format(values[0])}–{fmt.format(values[-1])})"


print('| Row | off call (s) | call off ÷ support | setup off / support (s) | sort off / support (s) '
      '| sort support ÷ off |')
print('|---|--:|--:|--:|--:|--:|')
for row in order:
    reps = [v for (r, _), v in calls.items() if r == row and 'off' in v and 'support' in v]
    st = [v for (r, _), v in staged.items() if r == row and 'off' in v and 'support' in v]
    off = statistics.median(v['off'] for v in reps) / 1e9 if reps else float('nan')
    call = spread([v['off'] / v['support'] for v in reps])
    med = lambda arm, i: statistics.median(v[arm][i] for v in st) / 1e9 if st else float('nan')
    sort = spread([v['support'][1] / v['off'][1] for v in st if v['off'][1]], '{:.3f}')
    print(f'| {row} | {off:.3f} | {call} | {med("off", 0):.4f} / {med("support", 0):.4f} '
          f'| {med("off", 1):.4f} / {med("support", 1):.4f} | {sort} |')

print()
for row, d in digests.items():
    print(f'- {row}: {len(d)} distinct basis digest(s) across every reply: {sorted(x[:8] for x in d)}')
if failed:
    print(f'- failed or incomplete replies: {failed}')
