#!/usr/bin/env python3
"""The tables of docs/research/m38-sketch-one-worker.md, from tuned.jsonl.gz and untuned.jsonl.gz.

Checks every complete sketch run's digest, batch count and zero-row count against the exact arm
on the same row, and the tuned rows' rulings against the tag's records
(`research/1496-lane-sketch/gated.jsonl.gz`). `saved` is the share of the exact arm's coefficient
products not spent, the sketch's own products charged. `Sketch MiB` is the most one batch's sketch
held, by its own accounting; the harness reads no process peak on macOS.
"""
import gzip
import json
import pathlib
from statistics import median

HERE = pathlib.Path(__file__).parent
TAG = HERE.parent / '1496-lane-sketch' / 'gated.jsonl.gz'


def load(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def mib(x):
    return '—' if x is None else f'{x / 2**20:,.0f}'


def table(runs, title):
    rows = list(dict.fromkeys((r['row'], r['field']) for r in runs))
    print(f'## {title}\n')
    print('| Row | Exact products (M) | Zero rows | Ruled | Batches sketched | Saved | Sketch cost | '
          'Saved, ungated | Exact ÷ sketch, `call_ns` | Sketch MiB |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    checked = 0
    for key in rows:
        mine = [r for r in runs if (r['row'], r['field']) == key]
        exact = [r for r in mine if r['arm'] == 'exact']
        gated = sorted((r for r in mine if r['arm'] == 'gated'), key=lambda r: r['seed'])
        ungated = [r for r in mine if r['arm'] == 'ungated']
        e = exact[0]
        name = f'{key[0]}@{key[1]}'
        if e['status'] != 'complete':
            print(f'| {name} | not read: exact arm {e["status"]} | | | | | | | | |')
            continue
        for r in gated + ungated:
            assert r['status'] == 'complete', r
            assert (r['basis_sha256'], r['batches'], r['zero_rows']) == \
                (e['basis_sha256'], e['batches'], e['zero_rows']), r
            checked += 1
        total = e['coefficient_products']
        g = gated[0]
        s = g['sketch']
        ruled = ' / '.join(str(x) for x in dict.fromkeys(r['sketch']['rows_ruled_zero'] for r in gated))
        def saved(r):
            return (total - r['coefficient_products'] - r['sketch']['products']) / total
        free = f'{100 * saved(ungated[0]):+.1f}%' if ungated else '—'
        ratio = median(r['call_ns'] for r in exact) / median(r['call_ns'] for r in gated)
        print(f"| {name} | {total / 1e6:,.1f} | {e['zero_rows']} | {ruled} | "
              f"{s['batches']} / {g['batches']} | {100 * saved(g):+.1f}% | "
              f"{100 * s['products'] / total:.1f}% | {free} | {ratio:.2f} | "
              f"{mib(s['peak_bytes'])} |")
    print()
    return checked


def main():
    tuned, untuned = load(HERE / 'tuned.jsonl.gz'), load(HERE / 'untuned.jsonl.gz')
    n = table(tuned, 'The tuned rows, default gate, seeds 1 to 3')
    m = table(untuned, 'The untuned rows, default gate, seed 1')
    print(f'Every digest, batch count and zero-row count of the {n + m} complete sketch runs equals '
          'the exact arm\'s.\n')
    tag = {(r['row'], r['field'], r['seed']): r for r in load(TAG) if r['arm'] == 'gated'}
    same = 0
    for r in tuned:
        if r['arm'] != 'gated':
            continue
        t = tag[r['row'], r['field'], r['seed']]
        assert t['basis_sha256'] == r['basis_sha256'], r
        if t['sketch']['rows_ruled_zero'] == r['sketch']['rows_ruled_zero'] and \
                t['sketch']['batches'] == r['sketch']['batches']:
            same += 1
        else:
            print(f"- {r['row']}@{r['field']} seed {r['seed']}: ruled {t['sketch']['rows_ruled_zero']}"
                  f" at the tag, {r['sketch']['rows_ruled_zero']} here; batches sketched "
                  f"{t['sketch']['batches']} and {r['sketch']['batches']}")
    print(f'\n{same} of the tuned rows\' sketch runs rule the same rows in the same number of batches '
          'as at the tag.')


if __name__ == '__main__':
    main()
