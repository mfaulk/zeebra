"""Reconstruct #1034's peak-area ratio from ZB_BLOCKS records (#1986)."""
import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent


def check(condition, message):
    if not condition:
        raise ValueError(message)


def archive():
    with (HERE.parent / '1034-bilinear-census' / 'counts.tsv').open() as f:
        return {tuple(int(row[k]) for k in ('k', 'field', 'support', 'seed')): row
                for row in csv.DictReader(f, delimiter='\t')
                if row['k'] == row['n_y'] and row['k'] in ('6', '7') and row['kind'] == 'homogeneous'}


def read(lines):
    cases = defaultdict(lambda: defaultdict(dict))
    tops = {}
    for n, line in enumerate(lines, 1):
        tag, x, y, kind, *values = line.rstrip().split('\t')
        check(tag == 'block' and x == y and kind == 'homogeneous', f'line {n}: wrong system')
        field, support, seed, batch, d, a, b, rows, cols, nnz, top = map(int, values)
        key = int(x), field, support, seed
        check(tops.setdefault(key, top) == top and top > 0, f'{key}: inconsistent basis')
        check(d == a + b and min(a, b, batch) >= 0, f'{key}: wrong degree')
        check(0 < max(rows, cols) <= nnz <= rows * cols, f'{key}: invalid block size')
        blocks = cases[key][batch]
        check((a, b) not in blocks and all(sum(t) == d for t in blocks), f'{key}: bad batch')
        blocks[a, b] = rows, cols
    return cases, tops


def matrices(batches):
    check(sorted(batches) == list(range(len(batches))), 'nonconsecutive batches')
    for _, blocks in sorted(batches.items()):
        rows, cols = map(sum, zip(*blocks.values()))
        areas = {t: r * c for t, (r, c) in blocks.items()}
        peak = max(areas, key=areas.get)
        yield dict(d=sum(peak), area=rows * cols, block=areas[peak], peak=peak,
                   total=sum(areas.values()), columns=cols)


def ratio(ms):
    return max(m['area'] for m in ms) / max(m['block'] for m in ms)


def analyze(lines):
    cases, tops = read(lines)
    old = archive()
    check(cases.keys() == old.keys(), f'panel mismatch: {cases.keys() ^ old.keys()}')
    by_size = defaultdict(list)
    for key, batches in sorted(cases.items()):
        ms = list(matrices(batches))
        totals = dict(matrices=len(ms), degree=max(m['d'] for m in ms),
                      largest_matrix=max(m['area'] for m in ms), largest_block=max(m['block'] for m in ms),
                      total_area=sum(m['area'] for m in ms), total_block_area=sum(m['total'] for m in ms),
                      columns=sum(m['columns'] for m in ms))
        for name, value in totals.items():
            check(value == int(old[key][name]), f'{key} {name}: {value} vs {old[key][name]}')
        by_size[key[0]].append((tops[key], ms))
    return by_size


def report(panel):
    for i, (size, records) in enumerate(panel.items()):
        if i:
            print()
        print(f'## {size} × {size}\n')
        frequencies = Counter(t for t, _ in records)
        print('Maximum basis degrees were ' + ', '.join(
            f'{d} (n = {n})' for d, n in sorted(frequencies.items())) + '.')
        print()
        print('| Degree | Cases | Median matrix area | Median block area | Median S at degree | '
              'Median S through degree | Matrix peaks | Block peaks |')
        print('|---:|---:|---:|---:|---:|---:|---:|---:|')
        degrees = sorted({m['d'] for _, ms in records for m in ms})
        for d in degrees:
            cells = [[m for m in ms if m['d'] == d] for _, ms in records]
            cells = [cell for cell in cells if cell]
            area, block = [median(max(m[k] for m in cell) for cell in cells) for k in ('area', 'block')]
            prefix = median(ratio([m for m in ms if m['d'] <= d]) for _, ms in records)
            peaks = [sum(max(ms, key=lambda m: m[k])['d'] == d for _, ms in records)
                     for k in ('area', 'block')]
            print(f'| {d} | {len(cells)} | {area:,} | {block:,} | {median(map(ratio, cells)):.3f} | '
                  f'{prefix:.3f} | {peaks[0]} | {peaks[1]} |')
        print()
        for label, values in [
            ('S through basis maximum', [ratio([m for m in ms if m['d'] <= t]) for t, ms in records]),
            ('S overall', [ratio(ms) for _, ms in records]),
            ('Late fraction of total matrix area', [
                sum(m['area'] for m in ms if m['d'] > t) / sum(m['area'] for m in ms) for t, ms in records])]:
            print(f'- {label}, median {median(values):.3f} (range {min(values):.3f}–{max(values):.3f})')
        peaks = Counter(max(ms, key=lambda m: m['block'])['peak'] for _, ms in records)
        print('- Peak block counts by bidegree, ' + ', '.join(
            f'{n} at {degree}' for degree, n in sorted(peaks.items())))


if __name__ == '__main__':
    with Path(sys.argv[1]).open() as f:
        report(analyze(f))
