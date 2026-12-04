#!/usr/bin/env python3
"""#1606: the band census of the signature engine on M39's kernel rows at 2^31 - 1.

    census.py run   --catalog CATALOG --matrix M34_MATRIX --out RECORDS [--cpus 40-41]
    census.py table RECORDS > tables.md
    census.py trace --catalog CATALOG --matrix M34_MATRIX --records RECORDS --out DIR
                    [--products N] [--window W] [--cpus 40]

`run` makes four attempts a row, each a fresh process of `m34_matrix --engine sig` built with
`--features research-band-census,research-sigf4-split`:

- `plain`: one worker, no census. The digest and product count every other arm is held to.
- `serial`: `--band-census serial --lane-census batches`. The engine's own pass, banded.
- `block-first`: `--band-census block-first`. The reducer-block pass first, banded, then the
  serial finish.
- `team`: two workers, no census: the products `workers > 1` already makes.

`table` refuses the records unless every arm of a row returns the same digest, both censuses sum
to their attempt's products, the serial census agrees with the lane census on each arm's products,
and the block-first attempt makes the two-worker attempt's products. It then applies the go rule
of `docs/MILESTONE-BAND-ELIMINATION.md` §6.

`trace` writes `DIR/<row>.bandtrace` (`sigf4::band_census::BandTrace::to_bytes`): the block-first
pass's sparse-arm reads, the first `--window` of every k reads, k set from the row's record so
about `--products` products are kept, and prints each file's SHA-256.

Only counts are read: `run` drops every time and memory figure a reply carries.
"""
import argparse
import gzip
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROWS = (('eco-13', 'Eco-13'), ('katsura-12', 'Katsura-12'),
        ('gen-chandrasekhar-h-12', 'Chandrasekhar-H 12'), ('mq-full-12-s0', 'dense MQ-12'),
        ('noon-9', 'Noon-9'))
RULE_ROWS = ('eco-13', 'katsura-12', 'gen-chandrasekhar-h-12')
FIELD = 'm31'
WALL_S = 3600
SHARED_BAR = 0.50
OVERHEAD_BAR = 0.05
TIMED = re.compile(r'(_ns|_ticks|ticks|rss_bytes|live_bytes|_bytes|khz\w*)$')


def scrub(reply):
    def clean(x):
        if isinstance(x, dict):
            return {k: clean(v) for k, v in x.items() if not TIMED.search(k)}
        if isinstance(x, list):
            return [clean(v) for v in x]
        return x
    reply = clean(reply)
    for key in ('build_metadata', 'split_batches', 'symbolic_split'):
        reply.pop(key, None)
    counters = reply.get('counters')
    if isinstance(counters, dict):
        for key in ('split_batches', 'symbolic_split', 'held'):
            counters.pop(key, None)
    return reply


def attempt(argv, cpus):
    argv = ['taskset', '-c', cpus, 'timeout', '--signal=INT', '--kill-after=60s', str(WALL_S + 120)] + argv
    done = subprocess.run(argv, capture_output=True, text=True)
    if done.returncode != 0:
        sys.exit(f'{" ".join(argv)}: exit {done.returncode}\n{done.stderr[-2000:]}')
    return json.loads(done.stdout.strip().splitlines()[-1])


def base(a, rid, workers):
    return [a.matrix, '--catalog', a.catalog, '--id', rid, '--workers', str(workers), '--wall-s',
            str(WALL_S), '--engine', 'sig', '--stages']


def run(a):
    rows = [r for r in ROWS if not a.rows or r[0] in a.rows.split(',')]
    with open(a.out, 'a') as out:
        for row, _ in rows:
            rid = f'{row}@{FIELD}'
            arms = [('plain', base(a, rid, 1)),
                    ('serial', base(a, rid, 1) + ['--band-census', 'serial', '--lane-census', 'batches']),
                    ('block-first', base(a, rid, 1) + ['--band-census', 'block-first']),
                    ('team', base(a, rid, 2))]
            for arm, argv in arms:
                print(rid, arm, file=sys.stderr, flush=True)
                reply = attempt(argv, a.cpus)
                out.write(json.dumps(scrub(dict(reply, arm=arm, row=row)), sort_keys=True) + '\n')
                out.flush()


def load(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def by_row(records):
    table = {}
    for r in records:
        table.setdefault(r['row'], {})[r['arm']] = r
    return table


def products(reply):
    return int(reply['counters']['coefficient_products'])


def phase(census, name, source, arm):
    return int(census[f'{name}_{source}_{arm}_products'])


def census_products(census):
    return sum(phase(census, p, s, arm) for p in ('block_pass', 'finish')
               for s in ('block', 'target') for arm in ('sparse', 'dense', 'field'))


def shared(census, arm):
    reads = [int(census[f'band_{arm}_reads_{k}']) for k in (1, 2, 3, 4)]
    prods = [int(census[f'band_{arm}_products_{k}']) for k in (1, 2, 3, 4)]
    return reads, prods


def check(row, arms):
    """Refuses a row whose arms disagree; returns nothing."""
    missing = {'plain', 'serial', 'block-first', 'team'} - set(arms)
    if missing:
        sys.exit(f'{row}: no {sorted(missing)} attempt')
    digests = {a['basis_sha256'] for a in arms.values()}
    if len(digests) != 1:
        sys.exit(f'{row}: the arms return different bases')
    if products(arms['serial']) != products(arms['plain']):
        sys.exit(f'{row}: the serial census changed the product count')
    for name in ('serial', 'block-first'):
        if census_products(arms[name]['band_census']) != products(arms[name]):
            sys.exit(f'{row}: the {name} census does not sum to its attempt')
    if products(arms['block-first']) != products(arms['team']):
        sys.exit(f'{row}: block-first makes {products(arms["block-first"])} products, two workers '
                 f'{products(arms["team"])}')
    serial, lane = arms['serial']['band_census'], arms['serial']['lane_census']
    for arm in ('sparse', 'dense'):
        mine = phase(serial, 'finish', 'block', arm) + phase(serial, 'finish', 'target', arm)
        if mine != int(lane[f'{arm}_products']):
            sys.exit(f'{row}: the band census and the lane census disagree on the {arm} arm')
    for name, banded in (('serial', 'finish'), ('block-first', 'block_pass')):
        census = arms[name]['band_census']
        for arm in ('sparse', 'dense', 'field'):
            promoted = int(census[f'promoted_{arm}_products'])
            if sum(shared(census, arm)[1]) + promoted != phase(census, banded, 'block', arm):
                sys.exit(f'{row}: the {name} bands do not hold the {arm} reducer products')


def pct(x, total):
    return f'{100 * x / total:.1f}%' if total else 'n/a'


def num(x):
    return f'{x:,}'


def band_row(label, census, denominator, arm='sparse'):
    reads, prods = shared(census, arm)
    total = sum(prods)
    applications = sum(k * n for k, n in zip((1, 2, 3, 4), reads))
    mean = f'{applications / sum(reads):.2f}' if sum(reads) else 'n/a'
    shares = ' | '.join(pct(p, denominator) for p in prods)
    return (f'| {label} | {num(sum(reads))} | {mean} | {shares} | {pct(sum(prods[1:]), denominator)} '
            f'| {pct(total, denominator)} |')


def table(a):
    rows = by_row(load(a.records))
    for row, _ in ROWS:
        if row in rows:
            check(row, rows[row])
    present = [(row, label) for row, label in ROWS if row in rows]
    out = ['# #1606: the band census, tables', '',
           'Generated by `census.py table records.jsonl.gz`. Counts; no figure here is a time.', '']

    out += ['## 1. The serial pass by pivot source and arm (products)', '',
            '| Row | Lane batches | Field batches | Products | Sparse arm | of products | Sparse: reducer block | Sparse: earlier targets | Block share of sparse | Dense: reducer block | Dense: earlier targets | Field rows |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row, label in present:
        c = rows[row]['serial']['band_census']
        sb, st = phase(c, 'finish', 'block', 'sparse'), phase(c, 'finish', 'target', 'sparse')
        db, dt = phase(c, 'finish', 'block', 'dense'), phase(c, 'finish', 'target', 'dense')
        field = phase(c, 'finish', 'block', 'field') + phase(c, 'finish', 'target', 'field')
        total = products(rows[row]['serial'])
        out.append(f'| {label} | {c["lane_batches"]} | {c["field_batches"]} | {num(total)} | {num(sb + st)} '
                   f'| {pct(sb + st, total)} | {num(sb)} | {num(st)} | {pct(sb, sb + st)} | {num(db)} '
                   f'| {num(dt)} | {num(field)} |')

    out += ['', '## 2. Reducer-block reads by the lanes of a band that share them', '',
            'Sparse arm only. Every share is of the **serial pass\'s sparse-arm products** (table 1).',
            '"Block-first" bands the reducer-block pass; "serial" bands the engine\'s own pass; "prefix" is, of',
            'the serial rows, each row\'s reducer-block applications before the first earlier target it applies:',
            'the reads a band shares if every lane stops where an earlier target leads, adding no product.', '',
            '| Row, banded pass | Reads | Mean lanes a read | 1 lane | 2 lanes | 3 lanes | 4 lanes | Shared by 2 or more | All banded reads |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row, label in present:
        s = rows[row]['serial']['band_census']
        sparse = phase(s, 'finish', 'block', 'sparse') + phase(s, 'finish', 'target', 'sparse')
        out.append(band_row(f'{label}, block-first', rows[row]['block-first']['band_census'], sparse))
        out.append(band_row(f'{label}, serial', s, sparse))
        out.append(band_row(f'{label}, prefix', s, sparse, 'prefix_sparse'))

    out += ['', '## 3. The reducer-block pass first, at one worker', '',
            '| Row | Serial products | Block-first products | Added | Block pass | Finish: reducer block | Finish: earlier targets | Sparse arm, serial | Sparse arm, block-first | Added | Refused reads, serial |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    verdicts = {}
    for row, label in present:
        s, b = rows[row]['serial']['band_census'], rows[row]['block-first']['band_census']
        ps, pb = products(rows[row]['serial']), products(rows[row]['block-first'])
        arms = ('sparse', 'dense', 'field')
        block = sum(phase(b, 'block_pass', 'block', arm) for arm in arms)
        fin_block = sum(phase(b, 'finish', 'block', arm) for arm in arms)
        fin_target = sum(phase(b, 'finish', 'target', arm) for arm in arms)
        ss = phase(s, 'finish', 'block', 'sparse') + phase(s, 'finish', 'target', 'sparse')
        sb = sum(phase(b, p, src, 'sparse') for p in ('block_pass', 'finish') for src in ('block', 'target'))
        out.append(f'| {label} | {num(ps)} | {num(pb)} | {100 * (pb / ps - 1):+.2f}% | {num(block)} '
                   f'| {num(fin_block)} | {num(fin_target)} | {num(ss)} | {num(sb)} '
                   f'| {(f"{100 * (sb / ss - 1):+.2f}%" if ss else "n/a")} | {num(int(s["finish_refused"]))} |')
        prods = shared(b, 'sparse')[1]
        prefix = shared(s, 'prefix_sparse')[1]
        verdicts[row] = (sum(prods[1:]) / ss if ss else None, pb / ps - 1,
                         sum(prods[1:]) / sb if sb else None, sum(prefix[1:]) / ss if ss else None)

    out += ['', '## 4. The go rule (plan §6)', '',
            f'B is entered only if, on two of Katsura, Eco and Chandrasekhar-H, reducer-block applications '
            f'that two or more lanes of a band share hold at least {SHARED_BAR:.0%} of the sparse arm\'s '
            f'products, and the reducer-block pass adds at most {OVERHEAD_BAR:.0%} to one-worker products.',
            '',
            '| Row | Shared by 2 or more, of the serial sparse arm | Margin to 50% | Of the block-first sparse arm | Added products | Margin to 5% | Row passes | Prefix only: shared by 2 or more, adding nothing |',
            '|---|--:|--:|--:|--:|--:|---|--:|']
    passing = 0
    for row, label in present:
        share, added, own, prefix = verdicts[row]
        if share is None:
            out.append(f'| {label} | n/a (no sparse arm) | | | {100 * added:+.2f}% | | not a rule row | n/a |')
            continue
        ok = share >= SHARED_BAR and added <= OVERHEAD_BAR
        ruled = row in RULE_ROWS
        passing += ok and ruled
        out.append(f'| {label} | {100 * share:.1f}% | {100 * (share - SHARED_BAR):+.1f} pt | {100 * own:.1f}% '
                   f'| {100 * added:+.2f}% | {100 * (OVERHEAD_BAR - added):+.2f} pt '
                   f'| {"yes" if ok else "no"}{"" if ruled else " (not a rule row)"} | {100 * prefix:.1f}% |')
    counted = sum(row in rows for row in RULE_ROWS)
    out += ['', f'**{passing} of {counted} rule rows pass; the rule needs 2. Verdict: '
            f'{"GO" if passing >= 2 else "REJECT"}.**', '']
    print('\n'.join(out))


def trace(a):
    rows = by_row(load(a.records))
    Path(a.out).mkdir(parents=True, exist_ok=True)
    for row, _ in ROWS:
        if a.rows and row not in a.rows.split(','):
            continue
        census = rows[row]['block-first']['band_census']
        total = sum(shared(census, 'sparse')[1])
        if total == 0:
            print(f'{row}: no sparse-arm reducer read to trace', file=sys.stderr)
            continue
        every = max(a.window, a.window * total // a.products)
        path = Path(a.out) / f'{row}.bandtrace'
        argv = base(a, f'{row}@{FIELD}', 1) + [
            '--band-census', 'block-first', '--band-trace', str(path), '--band-trace-every',
            str(every), '--band-trace-window', str(a.window), '--band-trace-products', str(a.products)]
        reply = attempt(argv, a.cpus)
        if reply['basis_sha256'] != rows[row]['plain']['basis_sha256']:
            sys.exit(f'{row}: the traced attempt returns another basis')
        c = reply['band_census']
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        print(f'{row}: every {every} window {a.window}: {c["trace_bands"]} bands, {c["trace_pivots"]} '
              f'pivots, {c["trace_products"]} products, {c["trace_width"]} cells, '
              f'{path.stat().st_size} bytes, sha256 {digest}', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--catalog', required=True)
    r.add_argument('--matrix', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--cpus', default='40-41')
    r.add_argument('--rows', default='')
    r.set_defaults(go=run)
    t = sub.add_parser('table')
    t.add_argument('records')
    t.set_defaults(go=table)
    c = sub.add_parser('trace')
    c.add_argument('--catalog', required=True)
    c.add_argument('--matrix', required=True)
    c.add_argument('--records', required=True)
    c.add_argument('--out', required=True)
    c.add_argument('--products', type=int, default=4_000_000)
    c.add_argument('--window', type=int, default=64)
    c.add_argument('--cpus', default='40')
    c.add_argument('--rows', default='')
    c.set_defaults(go=trace)
    a = p.parse_args()
    a.go(a)


if __name__ == '__main__':
    main()
