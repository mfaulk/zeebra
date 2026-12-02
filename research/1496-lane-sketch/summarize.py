#!/usr/bin/env python3
"""The tables of docs/research/m37-sketch-lane-kernel.md, from gated.jsonl.gz and windows.jsonl.gz.

Shares are of the exact arm's coefficient products on the same row. `saved` charges the sketch its own
products and the rows it sampled.
"""
import gzip
import json
import pathlib
from statistics import median

HERE = pathlib.Path(__file__).parent
WINDOWS = [1, 2, 4, 8, 16, 32, 64, 128]
WORKERS = 16


def load(name):
    with gzip.open(HERE / name, 'rt') as f:
        return [json.loads(line) for line in f]


def share(x, total):
    return f'{100 * x / total:+.1f}%'


def main():
    gated, windows = load('gated.jsonl.gz'), load('windows.jsonl.gz')
    rows = list(dict.fromkeys((r['row'], r['field']) for r in gated))
    exact = {}
    for key in rows:
        runs = [r for r in gated if (r['row'], r['field'], r['arm']) == (*key, 'exact')]
        assert len({(r['basis_sha256'], r['coefficient_products'], r['zero_rows']) for r in runs}) == 1
        exact[key] = runs
    for r in gated + windows:
        e = exact[r['row'], r['field']][0]
        assert r['status'] == e['status'] and r['basis_sha256'] == e['basis_sha256'], r
        assert r['zero_rows'] == e['zero_rows'] and r['batches'] == e['batches'], r

    def net(r, total):
        return total - r['coefficient_products'] - r['sketch']['products']

    print(f'Every digest, zero-row count and batch count of the {len(gated) + len(windows)} runs equals '
          'the exact arm\'s.\n')
    print('## Counts, default gate, seed 1 (seeds 2 and 3 where they differ)\n')
    print('| Row | Exact products (M) | Zero rows | Ruled, prototype | Ruled, new | Batches sketched | '
          'Saved, prototype | Saved, new | Sketch cost | Lane batches, exact / new | Sketch MiB |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for key in rows:
        e = exact[key][0]
        total = e['coefficient_products']

        def arm(name):
            return sorted((r for r in gated if (r['row'], r['field'], r['arm']) == (*key, name)),
                          key=lambda r: r['seed'])
        new, old = arm('gated'), arm('prototype')
        ruled = ' / '.join(str(x) for x in dict.fromkeys(r['sketch']['rows_ruled_zero'] for r in new))
        n, o = new[0], old[0]
        print(f"| {key[0]}@{key[1]} | {total / 1e6:,.1f} | {e['zero_rows']} | "
              f"{o['sketch']['rows_ruled_zero']} | {ruled} | {n['sketch']['batches']} / {n['batches']} | "
              f"{share(net(o, total), total)} | {share(net(n, total), total)} | "
              f"{share(n['sketch']['products'], total)} | {e['lane_batches']} / {n['lane_batches']} | "
              f"{n['sketch']['peak_bytes'] / 2**20:.0f} |")
    print('\n## Laptop clock, median of three, a prior only\n')
    print('| Row | Exact s | Prototype s | New s | Exact / prototype | Exact / new |')
    print('|---|---:|---:|---:|---:|---:|')
    for key in rows:
        def clock(name):
            return median(r['call_ns'] for r in gated
                          if (r['row'], r['field'], r['arm']) == (*key, name)) / 1e9
        e, o, n = clock('exact'), clock('prototype'), clock('gated')
        print(f'| {key[0]}@{key[1]} | {e:.2f} | {o:.2f} | {n:.2f} | {e / o:.2f} | {e / n:.2f} |')

    at = {(r['row'], r['field'], 1 if r['arm'] == 'ungated' else int(r['arm'].split('-')[1])): r
          for r in windows}
    print('\n## Windows, ungated: share of zero rows ruled\n')
    print('| Row | ' + ' | '.join(str(w) for w in WINDOWS) + ' |')
    print('|---|' + '---:|' * len(WINDOWS))
    for key in rows:
        if key[1] == 'w59':
            cells = [at[(*key, w)] for w in WINDOWS]
            print(f'| {key[0]} | ' + ' | '.join(
                f"{100 * c['sketch']['rows_ruled_zero'] / c['zero_rows']:.0f}%" for c in cells) + ' |')
    for field, s in (('m31', 2), ('w59', 1)):
        print(f'\n## Windows at {field}, s = {s}: products left on reduced rows + sketch products\n')
        print('| Row | ' + ' | '.join(str(w) for w in WINDOWS) + ' |')
        print('|---|' + '---:|' * len(WINDOWS))
        for key in rows:
            if key[1] != field:
                continue
            total = exact[key][0]['coefficient_products']
            print(f'| {key[0]} | ' + ' | '.join(
                f"{100 * c['coefficient_products'] / total:.0f} + {100 * c['sketch']['products'] / total:.1f}"
                for c in (at[(*key, w)] for w in WINDOWS)) + ' |')
    print(f'\n## Product bound at {WORKERS} workers: ideal exact / ideal windowed\n')
    print('The exact arm is its products over the workers. The windowed one is the larger of its '
          'reductions over the workers left and one sketch vector on one worker, `s` workers '
          'holding a vector each.\n')
    print('| Row | ' + ' | '.join(str(w) for w in WINDOWS) + ' |')
    print('|---|' + '---:|' * len(WINDOWS))
    for key in rows:
        s = 2 if key[1] == 'm31' else 1
        total = exact[key][0]['coefficient_products']
        cells = []
        for w in WINDOWS:
            c = at[(*key, w)]
            wall = max(c['coefficient_products'] / (WORKERS - s), c['sketch']['products'] / s)
            cells.append(f'{total / WORKERS / wall:.2f}')
        print(f'| {key[0]}@{key[1]} | ' + ' | '.join(cells) + ' |')


if __name__ == '__main__':
    main()
