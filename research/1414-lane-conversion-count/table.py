#!/usr/bin/env python3
"""#1414 step 1: tables from `run.sh`'s records.

    table.py records.jsonl[.gz]

Counts are checked identical across every attempt of a row. A share is ticks over the same
attempt's `call_ticks`; the tables print the median attempt with the range.
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict

GO = 0.15
ORDER = ['eco-12@m31', 'eco-13@m31', 'katsura-12@m31', 'gen-chandrasekhar-h-12@m31',
         'mq-full-11-s0@m31']


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def counts(census):
    return {k: v for k, v in census.items() if not k.endswith('_ticks')}


def pct(values):
    if len(values) == 1:
        return f'{100 * values[0]:.1f}%'
    return f'{100 * statistics.median(values):.1f}% ({100 * min(values):.1f}–{100 * max(values):.1f})'


def conversion(c):
    """Clocked conversion ticks, and the estimate for the two conversions inside the kernel."""
    clocked = (c['reducer_in_ticks'] + c['lane_load_ticks'] + c['element_in_ticks']
               + c['back_ticks'])
    # Output entries and one multiplier per application go through the same word-to-field call a
    # row converted back does; priced at that row rate.
    rate = c['back_ticks'] / c['entries_back'] if c['entries_back'] else 0.0
    applications = c['dense_applications'] + c['sparse_applications']
    return clocked, rate * (c['lane_out_entries'] + applications)


def main():
    by_row = defaultdict(lambda: defaultdict(list))
    for r in load(sys.argv[1]):
        assert r['status'] == 'complete', r
        by_row[r['id']][r['arm']].append(r)

    print('## Counts (deterministic)\n')
    print('| Row | Batches | Off the lane | Products | On field rows | Entries in the lane\'s '
          'batches | Converted in | Converted back | Conversions ÷ lane products |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    verdict = {}
    lines = defaultdict(list)
    for row in ORDER:
        arms = by_row[row]
        censuses = [r['lane_census'] for arm in ('batches', 'arms', 'adaptive') for r in arms[arm]]
        c = censuses[0]
        assert all(counts(x) == counts(c) for x in censuses), f'{row}: counts differ'
        assert {r['basis_sha256'] for a in arms.values() for r in a}.__len__() == 1, row
        assert all(r['route'] == 'Signature' for r in arms['adaptive']), row
        for r in arms['batches'] + arms['arms'] + arms['plain']:
            k = r['counters']
            assert k['batches'] == c['lane_batches'] + c['field_batches'], row
            assert k['coefficient_products'] == c['lane_products'] + c['field_products'], row
            assert r['lane_batches'] == c['lane_batches'], row
        batches = c['lane_batches'] + c['field_batches']
        products = c['lane_products'] + c['field_products']
        held = c['lane_reducer_entries'] + c['lane_target_entries']
        into = held + c['element_entries_in']
        back = c['entries_back'] + c['lane_out_entries']
        print(f"| {row} | {batches} | {c['field_batches']} ({100 * c['field_batches'] / batches:.1f}%)"
              f" | {products:,} | {c['field_products']:,}"
              f" ({100 * c['field_products'] / products:.3f}%) | {held:,} | {into:,} | {back:,}"
              f" | {(into + back) / c['lane_products']:.4f} |")

        shares = defaultdict(list)
        for r in arms['batches']:
            x, call = r['lane_census'], r['lane_census']['call_ticks']
            clocked, estimated = conversion(x)
            shares['reducer_in'].append(x['reducer_in_ticks'] / call)
            shares['load'].append(x['lane_load_ticks'] / call)
            shares['element_in'].append(x['element_in_ticks'] / call)
            shares['back'].append(x['back_ticks'] / call)
            shares['estimated'].append(estimated / call)
            shares['conversion'].append((clocked + estimated) / call)
            shares['lane_kernel'].append(x['lane_kernel_ticks'] / call)
            shares['field_kernel'].append(x['field_kernel_ticks'] / call)
            shares['ceiling'].append((clocked + estimated + x['field_kernel_ticks']) / call)
            k = r['counters']
            for stage in ('bookkeeping', 'symbolic', 'elimination', 'interreduction'):
                shares[stage].append(k[f'{stage}_ns'] / k['total_ns'])
            counted = clocked + x['lane_kernel_ticks'] - x['lane_load_ticks'] + x['field_kernel_ticks']
            shares['rest'].append(k['elimination_ns'] / k['total_ns'] - counted / call)
            shares['wide'].append((clocked + estimated + x['field_kernel_ticks']) / call
                                  + k['interreduction_ns'] / k['total_ns'])
        ceiling = statistics.median(shares['ceiling'])
        verdict[row] = ceiling
        lines['conversion'].append(
            f"| {row} | {pct(shares['reducer_in'])} | {pct(shares['load'])} |"
            f" {pct(shares['element_in'])} | {pct(shares['back'])} | {pct(shares['estimated'])} |"
            f" **{pct(shares['conversion'])}** | {pct(shares['field_kernel'])} |"
            f" **{pct(shares['ceiling'])}** | {'yes' if ceiling >= GO else 'no'} |")
        lines['stages'].append(
            f"| {row} | {pct(shares['bookkeeping'])} | {pct(shares['symbolic'])} |"
            f" {pct(shares['elimination'])} | {pct(shares['interreduction'])} |"
            f" {pct(shares['lane_kernel'])} | {pct(shares['rest'])} | {pct(shares['wide'])} |")

        split = defaultdict(list)
        for r in arms['arms']:
            x = r['lane_census']
            kernel = x['lane_kernel_ticks']
            scan = kernel - x['lane_load_ticks'] - x['dense_ticks'] - x['sparse_ticks']
            split['dense'].append(x['dense_ticks'] / kernel)
            split['sparse'].append(x['sparse_ticks'] / kernel)
            split['load'].append(x['lane_load_ticks'] / kernel)
            split['scan'].append(scan / kernel)
            split['of_arms'].append(x['sparse_ticks'] / (x['dense_ticks'] + x['sparse_ticks']))
            split['sparse_call'].append(x['sparse_ticks'] / x['call_ticks'])
            split['dense_call'].append(x['dense_ticks'] / x['call_ticks'])
        slow = [a['call_ns'] / b['call_ns'] for a, b in zip(arms['arms'], arms['plain'])]
        coarse = [a['call_ns'] / b['call_ns'] for a, b in zip(arms['batches'], arms['plain'])]
        applied = c['dense_products'] + c['sparse_products']
        lines['arms'].append(
            f"| {row} | {c['dense_applications']:,} | {c['sparse_applications']:,} |"
            f" {100 * c['dense_products'] / applied:.1f}% |"
            f" {c['dense_cells'] / max(c['dense_products'], 1):.2f} |"
            f" {pct(split['dense'])} | {pct(split['sparse'])} | {pct(split['scan'])} |"
            f" {pct(split['load'])} | **{pct(split['of_arms'])}** |"
            f" {pct(split['dense_call'])} | {pct(split['sparse_call'])} |")
        lines['cost'].append(
            f"| {row} | {statistics.median(coarse):.3f} | {statistics.median(slow):.3f} |")

    print('\n## Conversion and off-lane share of the call (`batches` attempts)\n')
    print('| Row | Reducer block in | Target load | Elements in | Rows back | In-kernel (est.) |'
          ' Conversion | Field-row kernel, off-lane batches | Ceiling | ≥ 15% |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---|')
    print('\n'.join(lines['conversion']))
    print('\n## Stage shares of the engine\'s total, and the lane kernel\'s share of the call\n')
    print('| Row | Bookkeeping | Symbolic | Elimination | Interreduction | Lane kernel |'
          ' Elimination outside kernels and conversions | Ceiling + interreduction |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|')
    print('\n'.join(lines['stages']))
    print('\n## The lane kernel by arm (`arms` attempts)\n')
    print('| Row | Dense applications | Sparse applications | Products in the dense arm |'
          ' Dense cells ÷ product | Dense arm | Sparse arm | Unpivoted scan | Load |'
          ' Sparse ÷ (dense + sparse) | Dense arm, of the call | Sparse arm, of the call |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    print('\n'.join(lines['arms']))
    print('\n## What the census costs (call time ÷ the same repetition\'s uncounted attempt)\n')
    print('| Row | `batches` | `arms` |')
    print('|---|---:|---:|')
    print('\n'.join(lines['cost']))
    met = [row for row, share in verdict.items() if share >= GO]
    print(f"\nGo rule: ceiling ≥ {GO:.0%} on {len(met)} rows ({', '.join(met) or 'none'}).")


if __name__ == '__main__':
    main()
