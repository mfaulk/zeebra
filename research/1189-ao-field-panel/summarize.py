#!/usr/bin/env python3
"""#1189: band table, digest agreement, capability rows and priced manifest from the probe.

    summarize.py probe-dev.jsonl [--price panel.json] [--workers 14]

Seconds are library-call time (`call_ns`). The lex time of a Zeebra attempt is its point
attempt's `grevlex_ns + fglm_ns`; the point time is that attempt's whole call. Development mode:
every figure places a row in a band and decides nothing.
"""
import argparse
import collections
import json

FIELDS = ('babybear', 'koalabear', 'm31', 'goldilocks', 'bn254', 'bls12-381')
PAIRING = ('bn254', 'bls12-381')


def load(path):
    rows = collections.defaultdict(dict)
    for line in open(path):
        r = json.loads(line)
        rows[r['id']][r['arm']] = r
    return rows


def done(r):
    return r is not None and r['status'] == 'complete' and r.get('call_ns')


def gb(a, w):
    times = [a[k]['call_ns'] / 1e9 for k in (f'f4/gb/{w}', f'adaptive/gb/{w}') if done(a.get(k))]
    return min(times, default=None)


def lex(a, w):
    r = a.get(f'adaptive/point/{w}')
    if r and r.get('grevlex_ns') is not None and r.get('fglm_ns') is not None and r['basis_sha256']:
        return (r['grevlex_ns'] + r['fglm_ns']) / 1e9
    return None


def point(a, w):
    """Seconds to the point; a completed search that proves there is none prints as e.g. '2.1 none'."""
    r = a.get(f'adaptive/point/{w}')
    if not done(r):
        return None
    s = r['call_ns'] / 1e9
    return s if r.get('point') == 'found' else f"{s:.2f} {r.get('point')}"


def grobx(a, arm):
    r = a.get(arm)
    return r['call_ns'] / 1e9 if done(r) else None


def fmt(s, r=None):
    if isinstance(s, str):
        return s
    if s is not None:
        return f'{s:.2f}'
    return (r or {}).get('status', '-') if r else '-'


def ratio(z, g):
    return f'{z / g:.2f}' if z and g else '-'


def band(s):
    if s is None:
        return 'no completion'
    return '<1 s' if s < 1 else ('1-300 s' if s <= 300 else '>300 s')


def digests(a, task):
    keys = [k for k, r in a.items() if r.get('task') in ((task,) if task == 'gb' else ('lex', 'point'))]
    found = {a[k]['basis_sha256'] for k in keys if a[k].get('basis_sha256')}
    return 'agree' if len(found) == 1 else ('-' if not found else 'DIFFER')


def split(i):
    row, field = i.rsplit('@', 1)
    return row, field


def table(rows, w):
    print(f'| Record | gb 1w | gb {w}w | grobx gb | grobx exact gb | gb ratio (1w) | lex 1w | '
          f'lex {w}w | grobx lex | lex ratio (1w) | point 1w | point {w}w | band (gb 1w) | digests gb / lex |')
    print('|---|' + '---:|' * 12 + '---|')
    for i in sorted(rows, key=lambda i: (split(i)[0], FIELDS.index(split(i)[1]))):
        if split(i)[1] in PAIRING:
            continue
        a = rows[i]
        z1, zw, g = gb(a, 1), gb(a, w), grobx(a, 'grobx/gb')
        l1, lw, gl = lex(a, 1), lex(a, w), grobx(a, 'grobx/lex')
        print(f"| `{i}` | {fmt(z1, a.get('adaptive/gb/1'))} | {fmt(zw, a.get(f'adaptive/gb/{w}'))} | "
              f"{fmt(g, a.get('grobx/gb'))} | {fmt(grobx(a, 'grobx-certified/gb'), a.get('grobx-certified/gb'))} | "
              f"{ratio(z1, g)} | {fmt(l1, a.get('adaptive/point/1'))} | {fmt(lw, a.get(f'adaptive/point/{w}'))} | "
              f"{fmt(gl, a.get('grobx/lex'))} | {ratio(l1, gl)} | {fmt(point(a, 1), a.get('adaptive/point/1'))} | "
              f"{fmt(point(a, w), a.get(f'adaptive/point/{w}'))} | {band(z1)} | "
              f"{digests(a, 'gb')} / {digests(a, 'lex')} |")


def capability(rows, w):
    print(f'| Record | Zeebra gb 1w | Zeebra gb {w}w | Zeebra lex 1w | Zeebra point 1w | grobx | grobx error |')
    print('|---|---:|---:|---:|---:|---|---|')
    for i in sorted(rows, key=lambda i: (split(i)[0], FIELDS.index(split(i)[1]))):
        if split(i)[1] not in PAIRING:
            continue
        a = rows[i]
        g = a.get('grobx/gb') or {}
        print(f"| `{i}` | {fmt(gb(a, 1), a.get('adaptive/gb/1'))} | {fmt(gb(a, w), a.get(f'adaptive/gb/{w}'))} | "
              f"{fmt(lex(a, 1), a.get('adaptive/point/1'))} | {fmt(point(a, 1), a.get('adaptive/point/1'))} | "
              f"{g.get('status', '-')} | {(g.get('error') or '-')[:60]} |")


def price(rows, panel, w):
    """Publication cost: 9 repetitions under 60 s, 3 above; a timeout or failure costs the cap."""
    cap, overhead = panel['envelope']['wall_s'], 1.9
    groups = collections.defaultdict(lambda: [0, 0.0, 0.0])
    for i, a in rows.items():
        wide = split(i)[1] in PAIRING
        for arm, r in a.items():
            if r.get('workers', 1) not in (1, w):
                continue
            s = r['call_ns'] / 1e9 if done(r) else (None if r['status'] == 'cannot run' else cap)
            if s is None:
                continue
            reps = 1 if wide else (9 if s < 60 else 3)
            g = groups['capability (Zeebra only)' if wide else f"{r['system']} {r['task']}"]
            g[0] += reps
            g[1] += reps * s / 3600
            g[2] += reps * overhead / 3600
    print('| Group | Attempts | Solve (h) | Harness (h) | Total (h) |')
    print('|---|---:|---:|---:|---:|')
    total = 0.0
    for name in sorted(groups):
        n, solve, harness = groups[name]
        total += solve + harness
        print(f'| {name} | {n} | {solve:.2f} | {harness:.2f} | {solve + harness:.2f} |')
    print(f'| **total** | | | | **{total:.2f}** |')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('probe')
    p.add_argument('--price')
    p.add_argument('--workers', type=int, default=14)
    args = p.parse_args()
    rows = load(args.probe)
    if args.price:
        price(rows, json.load(open(args.price)), args.workers)
        return
    table(rows, args.workers)
    print()
    capability(rows, args.workers)


if __name__ == '__main__':
    main()
