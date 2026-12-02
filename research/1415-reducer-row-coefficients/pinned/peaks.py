#!/usr/bin/env python3
"""Per cell medians of the child's own record fields from a bench-job journal.

    peaks.py JOB_DIR [--keys]
"""
import collections
import gzip
import json
import statistics
import sys

job = sys.argv[1]
rows = [json.loads(l) for l in open(f'{job}/journal/journal.jsonl')]
exits = [r for r in rows if r['kind'] == 'exit']
if '--keys' in sys.argv:
    e = exits[0]
    print({k: (v if not isinstance(v, (dict, list)) else type(v).__name__) for k, v in e.items()})
    print(json.dumps(e)[-1500:])
    sys.exit()


def child(e):
    for key in ('stdout', 'stdout_blob', 'stdout_digest'):
        v = e.get(key) or e.get('result', {}).get(key)
        if v:
            text = gzip.open(f'{job}/journal/blobs/{v}.gz', 'rt').read()
            for line in reversed(text.strip().splitlines()):
                try:
                    return json.loads(line)
                except ValueError:
                    continue
    return None


cells = collections.defaultdict(list)
for e in exits:
    c = e['cell']
    rec = child(e)
    if rec:
        cells[(c['instance'], c['workers'], c['arm'])].append(rec)
MIB = 1 << 20
print('| row | w | peak main | off | on | cut | call_ns on/off | digests |')
for inst in sorted({k[0] for k in cells}):
    for w in (1, 16):
        def med(arm, key):
            return statistics.median(r[key] for r in cells[(inst, w, arm)])
        def rng(arm, key):
            v = [r[key] // MIB for r in cells[(inst, w, arm)]]
            return f'{min(v)}-{max(v)}'
        p = {a: med(a, 'call_peak_rss_bytes') / MIB for a in ('main', 'off', 'on')}
        digests = {r.get('basis_digest') or r.get('digest') for a in ('main', 'off', 'on') for r in cells[(inst, w, a)]}
        print(f"| {inst} | {w} | {p['main']:.0f} | {p['off']:.0f} | {p['on']:.0f} ({rng('on', 'call_peak_rss_bytes')}) | "
              f"{1 - p['on'] / p['off']:.1%} | {med('on', 'call_ns') / med('off', 'call_ns'):.3f} | {len(digests)} |")
