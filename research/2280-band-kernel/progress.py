#!/usr/bin/env python3
"""Rows a batch's band phases have finished against elimination time, from a probe's counts.

    progress.py COLUMNS RUN_DIR [RUN_DIR ...]

A run directory holds `counts.jsonl(.gz)` (lines stamped `unix_ms`), `started` and
`heartbeat-at-stop.json`. The elimination of the batch open at the stop began at the solver's start
plus the heartbeat's `elapsed_ns - open_stage_ns`. Prints, per run, phase A's rows and the second
by which all were counted, then the cascade's rows and products counted by each mark, and the
ratio of every later run to the first. A thread's counts are flushed at a sweep's end at most
every five seconds, so a figure can lag by one flush.
"""
import bisect, calendar, collections, gzip, json, pathlib, sys, time

def load(run, columns):
    run = pathlib.Path(run)
    path = run / 'counts.jsonl.gz'
    lines = gzip.open(path, 'rt') if path.exists() else open(run / 'trace' / 'counts.jsonl')
    start = calendar.timegm(time.strptime((run / 'started').read_text().strip(), '%Y-%m-%dT%H:%M:%SZ'))
    beat = json.loads((run / 'heartbeat-at-stop.json').read_text())
    zero = start + (beat['elapsed_ns'] - beat['open_stage_ns']) / 1e9
    series = collections.defaultdict(list)
    for line in lines:
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if d['columns'] == columns:
            series[(d['phase'], d['thread'])].append((d['unix_ms'] / 1e3 - zero, d['rows'], d['products'], d['sweep_ns']))
    return series, beat['open_stage_ns'] / 1e9

def at(series, phase, t, field):
    total = 0
    for (ph, _), points in series.items():
        if ph != phase:
            continue
        i = bisect.bisect_right([p[0] for p in points], t)
        if i:
            total += points[i - 1][field]
    return total

columns = int(sys.argv[1])
runs = [(r, *load(r, columns)) for r in sys.argv[2:]]
marks = list(range(400, 750, 50))
print('| Run | Stopped at (s) | Phase A rows | Phase A rows all counted by (s) | ' + ' | '.join(f'Cascade rows by {m} s' for m in marks) + ' |')
print('|---|--:|--:|--:|' + '--:|' * len(marks))
table = {}
for run, series, stop in runs:
    a_rows = at(series, 'A', 1e18, 1)
    a_end = next((t for t in range(0, int(stop) + 2) if at(series, 'A', t, 1) == a_rows), float('nan'))
    table[run] = [at(series, 'C', m, 1) if m <= stop else None for m in marks]
    print(f"| `{pathlib.Path(run).name}` | {stop:.0f} | {a_rows:,} | {a_end:.0f} | " + ' | '.join('–' if v is None else f'{v:,}' for v in table[run]) + ' |')
first = runs[0][0]
for run, _, _ in runs[1:]:
    print(f"| `{pathlib.Path(run).name}` ÷ `{pathlib.Path(first).name}` | | | | " +
          ' | '.join('–' if a is None or b is None or not b else f'{a / b:.3f}' for a, b in zip(table[run], table[first])) + ' |')
print()
print('| Run | Cascade sweeps | Cascade rows | Cascade products (G) | Cascade thread-seconds in sweeps | ns / product |')
print('|---|--:|--:|--:|--:|--:|')
for run, series, stop in runs:
    rows, products, ns = (at(series, 'C', 1e18, f) for f in (1, 2, 3))
    print(f"| `{pathlib.Path(run).name}` | {rows // 4:,} | {rows:,} | {products / 1e9:,.1f} | {ns / 1e9:,.0f} | {ns / max(1, products):.3f} |")
