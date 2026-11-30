#!/usr/bin/env python3
"""#1319: the cross-reducer run test beside #1296's in-run test, from `runs.jsonl.gz`.

    summarize.py [runs.jsonl.gz] > tables.md

Shares are of each row's zero-row products. A cross-reducer test's *skipped* share counts zero
rows only: products the engine spent on ruled rows it made elements of, or found singular, are the
divergences and are listed apart.
"""
import gzip
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).parent
FAMILIES = [('eco', 'Eco'), ('katsura', 'Katsura'), ('gen-chandrasekhar', 'Chandrasekhar-H'),
            ('mq-random', 'MQ11')]


def pct(a, b):
    return f'{100 * a / b:.1f}%' if b else '-'


def family(rid):
    return next(name for key, name in FAMILIES if rid.startswith(key))


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz'
    with gzip.open(path, 'rt') as f:
        runs = [json.loads(line) for line in f]
    commits = sorted({r['commit'][:8] for r in runs})
    out = [f'# #1319 cross-reducer run test: {len(runs)} rows', '',
           f'Commit: {", ".join(commits)}. Counts only; one worker, serial cascade, no lanes.', '',
           '## 1. In-run test (#1296) and cross-reducer test', '',
           '| Row | In-run skipped | In-run net | Cross tests (passed) | Cross rows ruled '
           '| Cross skipped | Cross test cost | Cross net |',
           '|---|---:|---:|---:|---:|---:|---:|---:|']
    met = {}
    for r in runs:
        a = r['statistics']['run_test']['total']
        c = r['statistics']['run_test_cross']['total']
        z = a['zero_products']
        skipped = c['products_skipped'] - c['ruled_nonzero_products']
        net = skipped - c['test_products']
        gross_ok, net_ok = skipped >= z / 2, net >= z / 2
        g, n, rows = met.get(family(r['id']), (0, 0, 0))
        met[family(r['id'])] = (g + gross_ok, n + net_ok, rows + 1)
        out.append(
            f"| {r['id']} | {pct(a['products_skipped'], z)} "
            f"| {pct(a['products_skipped'] - a['test_products'], z)} "
            f"| {c['tests']:,} ({c['tests_passed']:,}) | {c['rows_ruled']:,} of {c['zero_rows']:,} zero "
            f"| {pct(skipped, z)} | {pct(c['test_products'], z)} | {pct(net, z)} |")

    out += ['', '## 2. Divergences: rows a passing cross-reducer test rules that the engine does not find zero', '',
            '| Row | Rows ruled | Engine made an element | Engine found singular | Their products / zero products |',
            '|---|---:|---:|---:|---:|']
    for r in runs:
        c = r['statistics']['run_test_cross']['total']
        out.append(f"| {r['id']} | {c['rows_ruled']:,} | {c['ruled_elements']:,} | {c['ruled_singular']:,} "
                   f"| {pct(c['ruled_nonzero_products'], c['zero_products'])} |")

    out += ['', '## 3. Decision rule (half of zero-row products, two families)', '',
            '| Family | Rows meeting it (gross) | Rows meeting it (net of test cost) |', '|---|---:|---:|']
    for _, name in FAMILIES:
        g, n, rows = met.get(name, (0, 0, 0))
        out.append(f'| {name} | {g} of {rows} | {n} of {rows} |')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
