#!/usr/bin/env python3
"""#1417: one line per row and arm from sweep.py's records, then the best boundary per row.

    table.py sweep.jsonl

Products are in millions. `sig` is the signature engine's `coefficient_products` (the prefix on a
handover), `screen` the conventional leg's screening products, `back` its per-batch backward
substitution. `ratio` is their sum over the exact signature run's products; `noback` leaves `back`
out, which is the sum #1324's table used. A handover whose degree is `-` never reached its boundary
and is the exact signature run.
"""
import collections
import json
import sys


def products(r):
    """(signature, screening, backward) coefficient products of one attempt."""
    counters = r.get('counters') or {}
    if r['arm'] == 'sig':
        return counters['coefficient_products'], 0, 0
    back = counters.get('backward_products', 0)
    if r['arm'].startswith('mc'):
        return 0, r['screening']['products'], back
    h = r['handover']
    return h['signature_products'], h['screening_products'], back


rows = collections.defaultdict(dict)
for line in open(sys.argv[1]):
    r = json.loads(line)
    rows[r['id']][r['arm']] = r
for row, arms in rows.items():
    exact = arms['sig']
    want, base = exact['basis_sha256'], products(exact)[0]
    print(f'\n{row}  digest {want[:16]}  exact products {base / 1e6:.1f} M')
    best = {}
    for arm, r in arms.items():
        if r.get('status') != 'complete':
            print(f'  {arm:16} {r.get("status")} {str(r.get("error"))[:70]}')
            continue
        sig, screen, back = products(r)
        degree = (r.get('handover') or {}).get('degree')
        ratio = (sig + screen + back) / base
        same = r['basis_sha256'] == want
        print(f'  {arm:16} deg={"-" if degree is None else degree:>2} '
              f'seed={(r.get("handover") or {}).get("seed", 0):5} sig={sig / 1e6:9.1f} '
              f'screen={screen / 1e6:9.1f} back={back / 1e6:7.1f} ratio={ratio:.3f} '
              f'noback={(sig + screen) / base:.3f} call={r["call_ns"] / 1e9:7.2f}s '
              f'{"ok" if same else "DIGEST"}')
        if degree is not None and same:
            boundary = arm.split('/')[0]
            best.setdefault(boundary, []).append(ratio)
    ranked = sorted((max(v), min(v), k) for k, v in best.items())
    for worst, least, boundary in ranked[:3]:
        print(f'  best: {boundary:12} ratio {least:.3f}-{worst:.3f} over {len(best[boundary])} seeds')
