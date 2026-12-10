#!/usr/bin/env python3
"""Tabulate #1787's census and timings, each engine's units kept explicit.

    summarize.py CENSUS(.json | .jsonl.gz) [--timing FILE.jsonl[.gz] ...]

Counts come from the census (one worker, deterministic). Times come only from `timing.py` files
and are development figures. grobx's `subtracted` charges the whole pivot row, leading entry
included, per application; Zeebra's products are coefficient products. Neither is the other's unit.
"""
import argparse
from collections import defaultdict
import gzip
import json
from pathlib import Path
import runpy
import statistics

ROOT = Path(__file__).resolve().parents[2]
parse_report = runpy.run_path(str(ROOT / 'tools/external/grobx-trajectory.py'))['parse_report']
GROBX_STAGES = ('select', 'symbolic', 'encode', 'reduce', 'backsub', 'record', 'decode', 'update')


def lines(path):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt') as handle:
        return [json.loads(line) for line in handle if line.strip()]


def load_census(path):
    if path.suffix == '.json':
        return json.loads(path.read_text())['rows']
    return [line for line in lines(path) if 'id' in line]


def by_degree(batches, keys, maximum=()):
    out = defaultdict(lambda: dict.fromkeys(keys, 0))
    for batch in batches:
        group = out[batch['degree']]
        for key in keys:
            group[key] = max(group[key], batch[key]) if key in maximum else group[key] + batch[key]
    return dict(out)


def fmt(value):
    if isinstance(value, float):
        return f'{value:.2f}'
    return f'{value:,}' if isinstance(value, int) else str(value)


def table(header, rows):
    print('| ' + ' | '.join(header) + ' |')
    print('|---|' + '---:|' * (len(header) - 1))
    for row in rows:
        print('| ' + ' | '.join(fmt(v) for v in row) + ' |')
    print()


def density(group, row_keys):
    """Nonzeros over rows times the widest batch's columns at a degree: a lower bound."""
    rows = sum(group.get(k, 0) for k in row_keys)
    if not rows or not group.get('columns'):
        return '—'
    return f"{group['entries'] / (rows * group['columns']):.1%}"


def census_tables(rows):
    summary = []
    for row in rows:
        z, g = row['zeebra'], row['grobx']
        if z['basis_sha256'] != g['basis_reduced_v1']:
            raise ValueError(f"{row['id']}: digests differ")
        counters = z['counters']
        split = counters['split_batches']
        if sum(b['products'] for b in split) != counters['coefficient_products']:
            raise ValueError(f"{row['id']}: batch products do not sum to the counter")
        report = parse_report(g['report'])
        rounds = [r for run in report['runs'] for r in run['rounds']]
        zd = by_degree(split, ('targets', 'reducers', 'columns', 'entries', 'zero_rows',
                               'products'), maximum=('columns',))
        gd = by_degree(rounds, ('rows', 'given', 'columns', 'entries', 'zero', 'subtracted'),
                       maximum=('columns',))
        lane = row.get('zeebra_lane16')
        lane_share, sparse_share = {}, {}
        if lane:
            for degree, group in by_degree(
                    [dict(b, lane_products=b['products'] if b['lane_nonzeros'] else 0)
                     for b in lane['counters']['split_batches']],
                    ('products', 'lane_products', 'lane_nonzeros',
                     'lane_sparse_nonzeros')).items():
                lane_share[degree] = group['lane_products'] / group['products'] if group['products'] else 0
                if group['lane_nonzeros']:
                    sparse_share[degree] = group['lane_sparse_nonzeros'] / group['lane_nonzeros']
        print(f"### {row['id']}\n")
        body = []
        for degree in sorted(zd.keys() | gd.keys()):
            a = zd.get(degree, {})
            b = gd.get(degree, {})
            body.append([degree, a.get('targets', '—'), a.get('reducers', '—'),
                         a.get('columns', '—'), a.get('zero_rows', '—'), a.get('products', '—'),
                         f"{lane_share[degree]:.0%}" if degree in lane_share else '—',
                         f"{sparse_share[degree]:.0%}" if degree in sparse_share else '—',
                         density(a, ('targets', 'reducers')), density(b, ('rows',)),
                         b.get('rows', '—'), b.get('given', '—'), b.get('columns', '—'),
                         b.get('zero', '—'), b.get('subtracted', '—')])
        table(['Degree', 'Zeebra targets', 'Zeebra reducers', 'Zeebra widest', 'Zeebra zeros',
               'Zeebra products', 'Lane share, `--lane16`', 'Sparse-stored lane nonzeros',
               'Zeebra density', 'grobx density', 'grobx rows', 'grobx given',
               'grobx widest', 'grobx zeros', 'grobx subtraction charges'], body)
        default_lane = sum(b['products'] for b in split if b['lane_nonzeros'])
        totals = report['totals']
        inter = report['runs'][-1]['inter']
        print(f"- Zeebra: {len(split)} batches, {counters['coefficient_products']:,} batch products "
              f"({counters['products_on_zero_rows']:,} on zero rows), "
              f"{default_lane / counters['coefficient_products']:.0%} of them in a lane at defaults. "
              f"Final interreduction {counters['interreduction_rows']:,} rows, "
              f"{counters['interreduction_products']:,} products.")
        if lane:
            lane_products = sum(b['products'] for b in lane['counters']['split_batches']
                                if b['lane_nonzeros'])
            print(f"- With `--lane16`: {lane_products / counters['coefficient_products']:.1%} of "
                  f"batch products in the small lane; basis and work counters unchanged.")
        print(f"- grobx: {len(report['runs'])} run(s), {totals['rounds']} rounds, "
              f"{totals['subtracted_entry_charges']:,} batch subtraction charges, "
              f"{totals['zero_reductions']:,} zero reductions; final interreduction "
              f"{inter['rows']:,} rows, {totals['interreduction_subtracted_entry_charges']:,} "
              f"charges. Field `{report['read'].get('field')}`.\n")
        summary.append([row['id'], counters['targets'], counters['zero_rows'],
                        counters['coefficient_products'],
                        sum(r['given'] for r in rounds), totals['zero_reductions'],
                        totals['subtracted_entry_charges'],
                        f"{counters['coefficient_products'] / totals['subtracted_entry_charges']:.3f}",
                        f"{default_lane / counters['coefficient_products']:.0%}"])
    print('### Work, one worker\n')
    table(['Row', 'Zeebra targets', 'Zeebra zeros', 'Zeebra batch products', 'grobx given',
           'grobx zeros', 'grobx subtraction charges', 'products ÷ charges',
           'Zeebra lane share at defaults'], summary)


def timing_tables(paths, census):
    attempts = [line for path in paths for line in lines(path) if not line.get('header')]
    cells = defaultdict(list)
    for a in attempts:
        cells[(a['row'], a['workers'], a['arm'])].append(a)
    products = {row['id']: (row['zeebra']['counters']['coefficient_products'],
                            parse_report(row['grobx']['report'])['totals']['subtracted_entry_charges'])
                for row in census}
    body = []
    for row in dict.fromkeys(a['row'] for a in attempts):
        for workers in sorted({a['workers'] for a in attempts if a['row'] == row}):
            med = {}
            for arm in ('zeebra', 'zeebra-lane16', 'grobx'):
                got = cells.get((row, workers, arm), [])
                med[arm] = statistics.median(a['call_ns'] for a in got) / 1e9 if got else None
            team = {a['reply'].get('team') for a in cells.get((row, workers, 'zeebra'), [])}
            ratio = lambda a, b: f'{a / b:.2f}' if a and b else '—'  # noqa: E731
            body.append([row, workers, len(cells.get((row, workers, 'zeebra'), [])),
                         med['zeebra'] or '—', med['zeebra-lane16'] or '—', med['grobx'] or '—',
                         ratio(med['zeebra'], med['grobx']),
                         ratio(med['zeebra-lane16'], med['grobx']),
                         ratio(med['zeebra'], med['zeebra-lane16']),
                         ','.join(str(t) for t in sorted(team, key=str))])
    print('### Development timings (median call, seconds)\n')
    table(['Row', 'Workers', 'Reps', 'Zeebra', 'Zeebra `--lane16`', 'grobx', 'Zeebra ÷ grobx',
           'lane16 ÷ grobx', 'Zeebra ÷ lane16', 'team'], body)
    del products


def stage_tables(paths, census):
    """Stage clocks and elimination throughput from `timing.py --stages` files.

    Zeebra's `stages` are the signature route's in conventional F4's terms; `other` is the call
    less symbolic, elimination and interreduction (bookkeeping, setup, conversion). grobx's are the
    report's round stages summed, with its final interreduction apart. Throughput divides the
    census's one-worker products (Zeebra) or subtraction charges (grobx) by the elimination clock.
    """
    work = {row['id']: (row['zeebra']['counters']['coefficient_products'],
                        parse_report(row['grobx']['report'])['totals']['subtracted_entry_charges'])
            for row in census}
    body = []
    for a in (line for path in paths for line in lines(path) if not line.get('header')):
        if a['arm'] == 'grobx':
            report = parse_report(a['reply']['report'])
            rounds = [r for run in report['runs'] for r in run['rounds']]
            inter = report['runs'][-1]['inter']
            symbolic = sum(r['stages_seconds']['symbolic'] for r in rounds)
            elimination = sum(r['stages_seconds']['reduce'] + r['stages_seconds']['backsub']
                              for r in rounds)
            interreduction = sum(inter[k] for k in ('symbolic', 'encode', 'reduce', 'decode'))
            products = work[a['row']][1]
        else:
            stages = a['reply']['stages']
            symbolic = stages['symbolic_ns'] / 1e9
            elimination = stages['elimination_ns'] / 1e9
            interreduction = stages['interreduction_ns'] / 1e9
            products = work[a['row']][0]
        call = a['call_ns'] / 1e9
        other = call - symbolic - elimination - interreduction
        body.append([a['row'], a['workers'], a['arm'], call, symbolic, elimination,
                     interreduction, other, f'{elimination / call:.0%}',
                     f'{products / elimination / 1e9:.2f}' if elimination else '—'])
    print('### Stage clocks (seconds, `--stages`; attribution, not timings)\n')
    table(['Row', 'Workers', 'Arm', 'Call', 'Symbolic', 'Elimination', 'Interreduction',
           'Other', 'Elimination share', 'Elimination G products/s'], body)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('census', type=Path)
    parser.add_argument('--timing', type=Path, action='append', default=[])
    parser.add_argument('--stages', type=Path, action='append', default=[])
    args = parser.parse_args()
    census = load_census(args.census)
    census_tables(census)
    if args.timing:
        timing_tables(args.timing, census)
    if args.stages:
        stage_tables(args.stages, census)


if __name__ == '__main__':
    main()
