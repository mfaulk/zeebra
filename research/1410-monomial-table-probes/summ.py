"""summ.py <base-arm> <records.jsonl>...: median call_ns per (row, workers, arm), ratio to base,
and a check that every arm's basis digest agrees."""
import gzip, json, statistics, sys
from collections import defaultdict

base = sys.argv[1]
recs = [json.loads(l) for f in sys.argv[2:]
        for l in (gzip.open(f, 'rt') if f.endswith('.gz') else open(f)) if l.strip()]
by = defaultdict(list)
digests = defaultdict(set)
for r in recs:
    key = (r['id'] if 'id' in r else r.get('instance', '?'), r['workers'])
    by[key + (r['arm'],)].append(r['call_ns'] / 1e9)
    digests[key].add(r.get('basis_sha256'))
for key, d in digests.items():
    assert len(d) == 1, f'digest disagreement on {key}: {d}'
keys = sorted({k[:2] for k in by})
arms = sorted({k[2] for k in by})
print('| Row | Workers | ' + ' | '.join(f'{a} s (n)' for a in arms) + ' | ' +
      ' | '.join(f'{a}/{base}' for a in arms if a != base) + ' |')
print('|---|---:|' + '---:|' * (2 * len(arms) - 1))
for k in keys:
    meds = {a: statistics.median(by[k + (a,)]) for a in arms if by.get(k + (a,))}
    ns = {a: len(by[k + (a,)]) for a in arms if by.get(k + (a,))}
    cells = [f'{meds[a]:.3f} ({ns[a]})' if a in meds else '' for a in arms]
    ratios = [f'{meds[a] / meds[base]:.3f}' if a in meds and base in meds else '' for a in arms if a != base]
    print(f'| {k[0]} | {k[1]} | ' + ' | '.join(cells) + ' | ' + ' | '.join(ratios) + ' |')
