#!/usr/bin/env python3
"""#1296: the census tables from `runs.jsonl.gz`, as `tables.md` holds them.

    summarize.py [runs.jsonl.gz] > tables.md

Every share is of the run's own zero-row products unless a column says otherwise. "Net" charges the
tests' combinations against what they skip.
"""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAMILIES = [('eco', 'Eco'), ('katsura', 'Katsura'), ('gen-chandrasekhar-h', 'Chandrasekhar-H'),
            ('mq-random', 'MQ11')]
# Combinations a test reduces at each field: grobx's least s with (p - 1)^s >= 2^31.
S = {'m31': 2, 'w59': 1}
BUCKETS = ['1', '2–3', '4–7', '8–15', '16–31', '32–63', '64+']


def load(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def family(rid):
    for prefix, name in FAMILIES:
        if rid.startswith(prefix):
            return name
    raise ValueError(rid)


def pct(a, b):
    return f'{100 * a / b:.1f}%' if b else '–'


def mega(v):
    return f'{v / 1e6:,.1f}'


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz'
    runs = load(path)
    commits = sorted({r['commit'] for r in runs})
    out = [f'# #1296 run-test census: {len(runs)} rows', '',
           f'Commit: {", ".join(c[:8] for c in commits)}. Counts only; one worker, serial cascade, no lanes.',
           'Products are coefficient products in Mega (10^6).', '']

    out += ['## 1. Run coverage and the sequential test (grobx policy)', '',
            '| Row | s | Zero rows / targets | Zero products (of elimination) | Runs | Length-1 runs '
            '| All-zero-run products | Tests (passed) | Skipped | Test cost | Net | False zeros |',
            '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in runs:
        t = r['statistics']['run_test']['total']
        z = t['zero_products']
        elim = z + t['singular_products'] + t['element_products']
        s = S[r['field']]
        out.append(
            f"| {r['id']} | {s} | {t['zero_rows']:,} / {t['targets']:,} | {mega(z)} ({pct(z, elim)}) "
            f"| {t['runs']:,} | {pct(t['runs_by_length'][0], t['runs'])} "
            f"| {pct(t['all_zero_run_products'], z)} | {t['tests']:,} ({t['tests_passed']:,}) "
            f"| {pct(t['products_skipped'], z)} | {pct(t['test_products'], z)} "
            f"| {pct(t['products_skipped'] - t['test_products'], z)} | {t['false_zeros']} |")

    out += ['', '## 2. Zero-row products by run length', '',
            '| Row | ' + ' | '.join(BUCKETS) + ' | Promoted |',
            '|---|' + '---:|' * (len(BUCKETS) + 1)]
    for r in runs:
        t = r['statistics']['run_test']['total']
        z = t['zero_products']
        by = t['zero_products_by_length']
        out.append(f"| {r['id']} | " + ' | '.join(pct(v, z) for v in by)
                   + f" | {pct(z - sum(by), z)} |")

    out += ['', '## 3. Speculative schedule (every run of at least 2s + 2 targets, tested up front)', '',
            '| Row | Runs tested | Passed | Skipped | Cost of passing tests | Wasted on failed tests | Net |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for r in runs:
        t = r['statistics']['run_test']['total']
        z = t['zero_products']
        net = t['spec_products_skipped'] - t['spec_products_passed'] - t['spec_products_wasted']
        out.append(
            f"| {r['id']} | {t['spec_tests']:,} | {t['spec_passed']:,} | {pct(t['spec_products_skipped'], z)} "
            f"| {pct(t['spec_products_passed'], z)} | {pct(t['spec_products_wasted'], z)} | {pct(net, z)} |")

    out += ['', '## 4. Randomized output check (one random combination of the S-pairs, reduced)', '',
            '| Row | Elements | Pairs | After product | After chain | Build | Reduce '
            '| Check / elimination | Reducer rows | Columns | Remainder |',
            '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in runs:
        c = r['output_check']
        t = r['statistics']['run_test']['total']
        elim = t['zero_products'] + t['singular_products'] + t['element_products']
        check = c['build_products'] + c['reduce_products']
        out.append(
            f"| {r['id']} | {c['elements']:,} | {c['pairs']:,} | {c['pairs_after_product']:,} "
            f"| {c['pairs_kept']:,} | {mega(c['build_products'])} | {mega(c['reduce_products'])} "
            f"| {pct(check, elim)} | {c['reducer_rows']:,} | {c['columns']:,} | {c['remainder_terms']} |")

    out += ['', '## 5. Decision rule (§7 of `signature-zero-tests.md`)', '',
            'A row meets the rule where the sequential test skips at least half of its zero-row products.', '',
            '| Family | Rows meeting it (gross) | Rows meeting it (net of test cost) |', '|---|---:|---:|']
    for _, name in FAMILIES:
        rows = [r for r in runs if family(r['id']) == name]
        totals = [r['statistics']['run_test']['total'] for r in rows]
        gross = sum(t['products_skipped'] >= t['zero_products'] / 2 for t in totals)
        net = sum(t['products_skipped'] - t['test_products'] >= t['zero_products'] / 2 for t in totals)
        out.append(f'| {name} | {gross} of {len(rows)} | {net} of {len(rows)} |')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
