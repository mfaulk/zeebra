"""Print the per-degree tables from the complete compressed traces."""
from collections import defaultdict
import gzip
import json
from pathlib import Path
import sys

from collect import fixtures
from minors import classify

HERE = Path(__file__).resolve().parent


def counts(data, labels):
    summary = defaultdict(lambda: [0] * 5)
    for (_, cost, e), label in zip(data['zeros'], labels, strict=True):
        row = summary[sum(e)]
        row[0] += 1
        if label == 'hit':
            row[1] += 1
            row[2] += cost
        if label == 'unresolved':
            row[3] += 1
            row[4] += cost
    for d, total in sorted((int(d), v) for d, v in data['products'].items()):
        yield d, [*summary[d], total]


def pct(x, n):
    return f'{100*x/n:.2f}%' if n else '—'


def line(name, fields):
    zeros, hits, products, unknown, work, total = fields
    return (f'| {name} | {zeros} | {hits} | {pct(hits, zeros)} | {products} | '
            f'{total} | {pct(products, total)} | {unknown} | {work} |')


def table(title, rows):
    print(f'\n## {title}\n')
    print('| Fixture or degree | Zeros | Hits | Hits / zeros | Hit products | All products | '
          'Hit share | Untested zeros | Untested products |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    print(*rows, sep='\n')


if __name__ == '__main__':
    overview, details = [], {}
    for name in sorted(fixtures(), key=lambda s: (s.startswith('ks'), s[-1], s)):
        with gzip.open(HERE / 'traces' / f'{name}.json.gz') as stream:
            data = json.load(stream)
        rows = list(counts(data, classify(sys.argv[1], name, data)))
        overview.append(line(name, list(map(sum, zip(*(r for _, r in rows))))))
        details[name] = [line(degree, r) for degree, r in rows]
    print('# Shifted signature census by degree (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Untested counts refer to the full-degree test only.')
    table('Totals', overview)
    for name, rows in details.items():
        table(name, rows)
