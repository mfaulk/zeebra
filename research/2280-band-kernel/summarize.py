#!/usr/bin/env python3
"""Tables from band_replay's outputs: summarize.py DIR > tables.md

One row per trace and thread count: the median over passes of each control's and each block size's thread
time per pivot entry (a step: one whole cell of four rows), the live clock of the saved sweeps, and the ratios
the note quotes. `block0` is the shipped sweep, `blockN` the blocked sweep at N columns to a block and `denseN` the
blocked sweep deferring dense pivots only. Thread time is the threads' own clocks summed, so a figure is a cost per entry on one thread.
"""
import collections, math, pathlib, re, statistics, sys

d = pathlib.Path(sys.argv[1])
rows = collections.defaultdict(lambda: collections.defaultdict(list))
live = {}
census = {}
for f in sorted(d.glob('*.txt')):
    m = re.match(r'(band-\d+-w\d-[AC])-(run-\w+?)\.(census|control|run)(?:\.t(\d+))?\.txt', f.name)
    if not m:
        continue
    key = (m.group(2), m.group(1))
    for line in f.read_text().splitlines():
        kv = dict(p.split('=', 1) for p in line.split() if '=' in p)
        if m.group(3) == 'census':
            if line.startswith('file '):
                census[key] = kv
        elif 'live_ns_per_product' in kv:
            live[key] = kv
        elif 'arm' in kv and kv['arm'] != 'warm':
            rows[(key, int(m.group(4)))][kv['arm']].append((float(kv['ns_per_step']), float(kv['ns_per_product']), int(kv['wall_ns'])))

def med(v, i):
    return statistics.median(x[i] for x in v) if v else float('nan')

print('## 1. What the saved sweeps address\n')
print('| Run | Trace | Sweeps | Distinct pivots / sweep | Entries / pivot | Dense pivots | Cache lines / entry | Span / entry | Products / entry | Pivot bytes saved (GiB) | Live ns / product |')
print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
for key, c in sorted(census.items()):
    n, p, s = int(c['sweeps']), int(c['pivots']), int(c['steps'])
    print(f"| {key[0]} | `{key[1]}` | {n} | {p / n:,.0f} | {s / p:,.0f} | {int(c['dense_pivots']) / p:.1%} | {int(c['lines']) / s:.3f} | "
          f"{int(c['span']) / s:.1f} | {int(c['products']) / s:.2f} | {int(c['pivot_bytes']) / 2**30:.2f} | {int(c['live_ns']) / int(c['products']):.3f} |")
print('\n`Entries` are stored pivot entries (a dense pivot counts its whole span), counted once per distinct pivot of a sweep; '
      '`Products / entry` divides the sweep\'s product count by them, so it falls below the band width where a dense span holds zeros or a row does not take the pivot.\n')
print('## 2. Controls and block sizes: thread-ns per pivot entry, median over passes\n')
order = ['resident', 'folded', 'scatter', 'block0', 'block1024', 'block4096', 'block16384', 'dense4096', 'dense16384', 'dense65536']
seen = {arm for a in rows.values() for arm in a}
arms = [a for a in order if a in seen]
fmt = lambda x: '–' if math.isnan(x) else f'{x:.3f}'
print('| Run | Trace | Threads | ' + ' | '.join(arms) + ' | scatter ÷ folded | block0 ÷ resident | block0 wall ÷ best blocked wall | replay ns / product | replay ÷ live |')
print('|---|---|--:|' + '--:|' * (len(arms) + 5))
for (key, t), a in sorted(rows.items()):
    v = {k: med(a.get(k), 0) for k in arms}
    blocks = {k: med(a[k], 2) for k in arms if k.startswith(('block', 'dense')) and k != 'block0' and a.get(k)}
    best = min(blocks, key=blocks.get) if blocks else None
    speed = f"{med(a['block0'], 2) / blocks[best]:.3f} ({best})" if best else '–'
    rp = med(a.get('block0'), 1)
    lv = float(live[key]['live_ns_per_product']) if key in live else float('nan')
    print(f"| {key[0]} | `{key[1]}` | {t} | " + ' | '.join(fmt(v[k]) for k in arms) +
          f" | {fmt(v.get('scatter', float('nan')) / v.get('folded', float('nan')))} | {fmt(v['block0'] / v.get('resident', float('nan')))} | {speed} | {rp:.3f} | {fmt(rp / lv if t == 32 else float('nan'))} |")

print('\n## 3. Shipped sweep ÷ blocked sweep: wall of the pass (the slowest thread), median over passes, and the range of pass-wise ratios\n')
blocked = [a for a in arms if a.startswith(('block', 'dense')) and a != 'block0']
print('| Run | Trace | Threads | Passes | ' + ' | '.join(blocked) + ' |')
print('|---|---|--:|--:|' + '--:|' * len(blocked))
for (key, t), a in sorted(rows.items()):
    cells = []
    for k in blocked:
        if not a.get(k):
            cells.append('–')
            continue
        pairs = [s[2] / b[2] for s, b in zip(a['block0'], a[k])]
        cells.append(f"{med(a['block0'], 2) / med(a[k], 2):.3f} [{min(pairs):.2f}, {max(pairs):.2f}]")
    print(f"| {key[0]} | `{key[1]}` | {t} | {len(a['block0'])} | " + ' | '.join(cells) + ' |')
