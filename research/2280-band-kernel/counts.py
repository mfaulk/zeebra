#!/usr/bin/env python3
"""Aggregate a band probe's counts.jsonl: the last line of each thread, shape and phase, summed over threads."""
import collections, gzip, json, sys
last = {}
for l in (gzip.open(sys.argv[1], "rt") if sys.argv[1].endswith(".gz") else open(sys.argv[1])):
    try: d = json.loads(l)
    except Exception: continue
    last[(d['thread'], d['columns'], d['width'], d['phase'])] = d
agg = collections.defaultdict(collections.Counter)
for (t, c, w, ph), d in last.items():
    for k in ('sweeps', 'rows', 'calls', 'applications', 'entries', 'products', 'sweep_ns', 'frozen'):
        agg[(c, w, ph)][k] += d[k]
    agg[(c, w, ph)]['threads'] += 1
print('| Columns | Width | Phase | Threads | Sweeps | Rows | Applications / sweep | Entries / application | Lanes / entry | Thread-seconds | ns / product | ns / entry | Frozen rows |')
print('|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
for (c, w, ph), a in sorted(agg.items()):
    print(f"| {c:,} | {w} | {ph} | {a['threads']} | {a['sweeps']:,} | {a['rows']:,} | {a['applications'] / max(1, a['sweeps']):,.0f} | "
          f"{a['entries'] / max(1, a['applications']):,.0f} | {a['products'] / max(1, a['entries']):.2f} | {a['sweep_ns'] / 1e9:,.1f} | "
          f"{a['sweep_ns'] / max(1, a['products']):.3f} | {a['sweep_ns'] / max(1, a['entries']):.3f} | {a['frozen']:,} |")
