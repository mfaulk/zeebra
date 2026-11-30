#!/usr/bin/env python3
"""#1273: where the forced lane's time goes, per batch, and what a reuse threshold would do.

    batches.py pack DIR ROW... > batches.jsonl
    batches.py table batches.jsonl.gz

DIR holds `ROW.json` and `ROW--lane.json`: `sig_f4_study --field m31 --name ROW --generate
--engine sigf4 [--lane] --workers 1`, built with `--features research-sigf4-split` at main
`0ebc8080`. `pack` keeps each run's per-batch split. Per row, `table` prints the elimination
clocks (setup plus both passes) with the lane on every batch over the field route's, the products
spent per matrix entry over the whole run and on the batch with the most time, and the same ratio
with the lane only where the batch before predicts at least T products per entry.
Diagnostic: split clocks, an unpinned non-LTO build. It chose the rule and decides nothing.
"""
import gzip
import json
import sys
from pathlib import Path

THRESHOLDS = (2, 4, 8, 16)


def find(node, name):
    if isinstance(node, dict):
        if name in node:
            return node[name]
        for value in node.values():
            found = find(value, name)
            if found is not None:
                return found
    return None


def clock(batch):
    return batch['setup_ns'] + batch['serial_pass_ns'] + batch['parallel_pass_ns']


def products(batch):
    return batch['serial_reducer_products'] + batch['cascade_products'] + batch['parallel_products']


def pack(directory, rows):
    for row in rows:
        for lane in (False, True):
            run = json.loads(Path(directory, f'{row}{"--lane" if lane else ""}.json').read_text())
            print(json.dumps(dict(row=row, field='m31', lane=lane, call_ns=run['call_ns'],
                                  basis_sha256=run['basis_sha256'], batches=find(run, 'split')['batches']),
                             sort_keys=True))


def table(path):
    runs = {}
    with gzip.open(path, 'rt') as lines:
        for run in map(json.loads, lines):
            runs[run['row'], run['lane']] = run['batches']
    print('| Row | elimination (ms) | forced ÷ field | products ÷ entry | on the longest batch | '
          + ' | '.join(f'≥ {t}' for t in THRESHOLDS) + ' |')
    print('|---|---:|---:|---:|---:|' + '---:|' * len(THRESHOLDS))
    for row in dict.fromkeys(row for row, _ in runs):
        field, lane = runs[row, False], runs[row, True]
        total = sum(map(clock, field))
        longest = max(field, key=clock)
        cells = []
        for threshold in THRESHOLDS:
            ruled, taken, previous = 0, 0, None
            for f, l in zip(field, lane):
                admitted = previous is not None and (
                    previous[0] * f['targets'] >= threshold * previous[1] * previous[2] > 0)
                ruled += clock(l) if admitted else clock(f)
                taken += admitted
                previous = (products(f), f['targets'], f['entries'])
            cells.append(f'{ruled / total:.3f} ({taken}/{len(field)})')
        print(f'| {row} | {total / 1e6:.1f} | {sum(map(clock, lane)) / total:.3f} | '
              f'{sum(map(products, field)) / sum(b["entries"] for b in field):.1f} | '
              f'{products(longest) / longest["entries"]:.1f} | ' + ' | '.join(cells) + ' |')


if __name__ == '__main__':
    if sys.argv[1] == 'pack':
        pack(sys.argv[2], sys.argv[3:])
    else:
        table(sys.argv[2])
