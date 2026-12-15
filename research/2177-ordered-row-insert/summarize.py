"""Summarize read.sh's replies: per row and worker count, each arm's median call, the median of
its per-repetition ratios to `off` (with range), the staged extraction + update + setup shares,
and whether every reply's basis digest agrees. Usage: summarize.py read.jsonl[.gz]"""
import gzip, json, statistics, sys
from collections import defaultdict

path = sys.argv[1]
opener = gzip.open if path.endswith('.gz') else open
rows = [json.loads(line) for line in opener(path, 'rt')]

calls = defaultdict(dict)    # (row, workers, rep) -> arm -> call_ns, unstaged only
stages = defaultdict(list)   # (row, workers, arm) -> stages dicts
digests = defaultdict(set)   # row -> basis digests
failed = []
for r in rows:
    reply = r['reply']
    if not reply or reply.get('status') != 'complete':
        failed.append((r['row'], r['workers'], r['arm'], r['rep'], r['staged']))
        continue
    digests[r['row']].add(reply['basis_sha256'])
    if r['staged']:
        stages[(r['row'], r['workers'], r['arm'])].append(reply['stages'] | reply.get('remainder_stages', {}) | {'call_ns': reply['call_ns'], 'extraction_ns': reply['stages']['extraction_ns']})
    else:
        calls[(r['row'], r['workers'], r['rep'])][r['arm']] = reply['call_ns']

arms = ['off', 'ordered', 'indexed', 'both']
order = []
for (row, workers, _) in calls:
    if (row, workers) not in order:
        order.append((row, workers))

print('| Row | Workers | off (s) | ordered ÷ off | indexed ÷ off | both ÷ off |')
print('|---|--:|--:|--:|--:|--:|')
for row, workers in order:
    reps = [v for (r, w, _), v in calls.items() if (r, w) == (row, workers)]
    off = statistics.median(v['off'] for v in reps if 'off' in v) / 1e9
    cells = []
    for arm in arms[1:]:
        ratios = sorted(v['off'] / v[arm] for v in reps if 'off' in v and arm in v)
        cells.append(f'{statistics.median(ratios):.2f} ({ratios[0]:.2f}–{ratios[-1]:.2f})')
    print(f'| {row} | {workers} | {off:.3f} | ' + ' | '.join(cells) + ' |')

print()
print('Staged medians (s): the stage clocks and the remainder clocks (setup, update, pairs) of one run each.')
print()
print('| Row | Workers | Arm | call | setup | extraction | update | pairs | symbolic | interreduction |')
print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|')
for row, workers in order:
    for arm in arms:
        s = stages.get((row, workers, arm), [])
        if not s:
            continue
        med = lambda k: statistics.median(x.get(k, 0) for x in s) / 1e9
        cells = ['call_ns', 'setup_ns', 'extraction_ns', 'update_ns', 'pairs_ns', 'symbolic_ns',
                 'interreduction_ns']
        print(f'| {row} | {workers} | {arm} | ' + ' | '.join(f'{med(k):.3f}' for k in cells) + ' |')

print()
for row, d in digests.items():
    print(f'- {row}: {len(d)} distinct basis digest(s) across every reply: {sorted(x[:8] for x in d)}')
print(f'- failed replies: {failed}')
