#!/usr/bin/env python3
"""columns.py BIN POLICY n[,n] SEEDS FIELD: per-degree mean rows and columns of homogeneous_mq_counts --engine f4
(POLICY a ReducerSelection name, or default) against #2425s recorded Zeebra and msolve --signature-f4 0
columns, refusing a cell whose pairs, zero reductions or basis differ from the record."""
import gzip, json, os, subprocess, sys, collections
binp, policy, ns, seeds, field = sys.argv[1], sys.argv[2], [int(x) for x in sys.argv[3].split(',')], int(sys.argv[4]), sys.argv[5]
rec = {}
for l in gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '2425-f4-matrix-growth', 'counts.jsonl.gz'),'rt'):
    r = json.loads(l)
    if r['field'] == field and r['n'] in ns and r['seed'] < seeds:
        rec[(r['n'], r['seed'])] = r
agg = collections.defaultdict(lambda: [0, 0, 0, 0, 0])  # zeebra cols, msolve cols, old zeebra cols, rows, cells
bad = 0
for (n, seed), r in sorted(rec.items()):
    cmd = [binp, '--field', field, '--n', str(n), '--seed', str(seed), '--engine', 'f4']
    if policy != 'default':
        cmd += ['--reducer', policy]
    out = json.loads(subprocess.run(cmd, capture_output=True, text=True, check=True).stdout)
    st = out['statistics']
    old = r['f4']['statistics']
    ms = {x['degree']: x for x in (r['msolve_f4'].get('rounds') or [])}
    if out.get('basis_m33') and r['f4'].get('basis_m33') and out['basis_m33'] != r['f4']['basis_m33']:
        print('BASIS DIFFERS', n, seed); bad += 1
    nd = {d['degree']: d for d in st['degrees']}; od = {d['degree']: d for d in old['degrees']}
    for d in nd:
        if (nd[d]['pairs_reduced'], nd[d]['zero_reductions']) != (od[d]['pairs_reduced'], od[d]['zero_reductions']):
            print('PAIRS/ZERO DIFFER', n, seed, d); bad += 1
    nb = collections.defaultdict(int); ob = collections.defaultdict(int); rows = collections.defaultdict(int)
    for b in st['batches']: nb[b['degree']] += b['columns']; rows[b['degree']] += b['rows']
    for b in old['batches']: ob[b['degree']] += b['columns']
    for d in nb:
        a = agg[(n, d)]
        a[0] += nb[d]; a[2] += ob[d]; a[3] += rows[d]; a[4] += 1
        a[1] += ms[d]['columns'] if d in ms else 0
print(f'policy={policy} field={field} bad={bad}')
print(' n  d   rows(mean)  cols(new)  cols(recorded)  cols(msolve)  new/msolve')
for (n, d), a in sorted(agg.items()):
    c = a[4]
    if a[1]:
        print(f'{n:2} {d:2} {a[3]/c:10.1f} {a[0]/c:10.1f} {a[2]/c:14.1f} {a[1]/c:13.1f} {a[0]/a[1]:10.3f}')
