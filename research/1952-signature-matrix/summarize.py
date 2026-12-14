"""Summarize five independent invocations of check.py (recorded band setting)."""
from collections import defaultdict
import gzip
from pathlib import Path
from statistics import median


def fields(line):
    return dict(token.split('=', 1) for token in line.split())


def main():
    folder = Path(__file__).resolve().parent
    with gzip.open(folder / 'laptop.txt.gz', 'rt') as stream:
        lines = iter(stream.read().splitlines())
    pins = [line.split()[:2] for line in (folder / 'pins.txt').read_text().splitlines()]
    ratios = defaultdict(list)
    products = {}
    for _ in range(5):
        for case, batch in pins:
            if next(lines).split() != [case, batch]:
                raise ValueError('unexpected case or batch')
            capture = next(lines)
            row = fields(capture)
            if row['batch'] != batch or products.setdefault(case, row['products']) != row['products']:
                raise ValueError(f'{case}: inconsistent capture')
            for mode in ('replay', 'single'):
                if next(lines) != capture:
                    raise ValueError(f'{case}: changed input')
                sample = fields(next(lines))
                if sample['verified'] != '3' or 'ns/product' not in fields(next(lines)):
                    raise ValueError(f'{case}: incomplete replay')
                if mode == 'replay':
                    ratios[case].append(int(sample['median_ns']) / int(row['engine_ns']))
    if next(lines, None) is not None:
        raise ValueError('trailing runs')
    for case, values in ratios.items():
        print(f'{case} | {int(products[case]):,} | {median(values):.3f} | '
              f'{min(values):.3f}–{max(values):.3f}')


if __name__ == '__main__':
    main()
