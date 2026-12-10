#!/usr/bin/env python3
"""#1843's tables from `run.py time` records (plain .jsonl or .jsonl.gz).

    summarize.py timing FILE... [--arms field,lane,entries,reuse4]
    summarize.py counts FILE...

`timing`: per row and worker count, the field arm's median call and, for every other arm, the
median of the per-repetition ratios arm ÷ field (the arms are interleaved, so a repetition pairs
them) with the range. `counts`: from a `--engine sig --stages` pass built with
`research-sigf4-split`, per row and arm, the batches, the batches in the lane, the share of the
forward products in lane batches, and the products per matrix entry of the batches the arm kept
out of the lane and of those it took in.
"""
import argparse
import gzip
import json
import statistics
from collections import defaultdict


def lines(paths):
    for path in paths:
        opener = gzip.open if path.endswith('.gz') else open
        with opener(path, 'rt') as f:
            for line in f:
                r = json.loads(line)
                if not r.get('header'):
                    yield r


def timing(a):
    calls = defaultdict(dict)
    order = []
    for r in lines(a.files):
        key = (r['row'], r['workers'])
        if key not in calls:
            order.append(key)
        calls[key].setdefault(r['arm'], {})[r['repetition']] = r['call_ns'] / 1e9
    arms = a.arms.split(',')
    print('| Row | Workers | field (s) | ' + ' | '.join(f'{x} ÷ field' for x in arms[1:]) + ' | reps |')
    print('|---|--:|--:|' + '--:|' * (len(arms) - 1) + '--:|')
    for key in order:
        by = calls[key]
        if arms[0] not in by:
            continue
        field = by[arms[0]]
        cells = []
        for arm in arms[1:]:
            reps = sorted(set(field) & set(by.get(arm, {})))
            if not reps:
                cells.append('–')
                continue
            ratios = [by[arm][k] / field[k] for k in reps]
            cells.append(f'{statistics.median(ratios):.3f} ({min(ratios):.2f}–{max(ratios):.2f})')
        f = statistics.median(field.values())
        fs = f'{f:.4f}' if f < 1 else f'{f:.2f}'
        print(f'| {key[0]} | {key[1]} | {fs} | ' + ' | '.join(cells) + f' | {len(field)} |')


def counts(a):
    print('| Row | Workers | Arm | Batches | Lane batches | Lane share of products | Products/entry, kept out | '
          'Products/entry, in lane | Setup (ms) |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|')
    for r in lines(a.files):
        c = r['reply']['counters']
        split = c.get('split_batches') or []
        lane = [b for b in split if b['lane_nonzeros'] > 0]
        out = [b for b in split if b['lane_nonzeros'] == 0]
        products = sum(b['products'] for b in split) or 1

        def per_entry(bs):
            e = sum(b['entries'] for b in bs)
            return f'{sum(b["products"] for b in bs) / e:.1f}' if e else '–'

        setup = sum(b['setup_ns'] for b in split) / 1e6
        print(f'| {r["row"]} | {r["workers"]} | {r["arm"]} | {c["batches"]} | {r["reply"].get("lane_batches", len(lane))} | '
              f'{sum(b["products"] for b in lane) / products:.3f} | {per_entry(out)} | {per_entry(lane)} | '
              f'{setup:.1f} |')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    t = sub.add_parser('timing')
    t.add_argument('files', nargs='+')
    t.add_argument('--arms', default='field,lane,entries,reuse4')
    c = sub.add_parser('counts')
    c.add_argument('files', nargs='+')
    a = p.parse_args()
    {'timing': timing, 'counts': counts}[a.cmd](a)


if __name__ == '__main__':
    main()
