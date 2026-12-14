"""Generate the #1986 structured and balanced bilinear tables."""
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent


def peaks(batches):
    # Preserve the first occurrence of a tied maximum in execution order.
    matrix = max(batches, key=lambda b: b[1]*b[2])
    block = max(batches, key=lambda b: b[5]*b[6])
    return matrix[0], block[0], (matrix[1]*matrix[2]) / (block[5]*block[6])


def structured(records):
    print('# Structured inputs')
    print()
    print('| ID | Widths | Matrix d | Block d | Basis d | S through basis d | S | Columns factor | Diagonal batches |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---:|')
    for record in records:
        batches = record['batches']
        widths = '+'.join(map(str, record['widths']))
        if not batches:
            print(f"| {record['id']} | {widths} | — | — | {record['basis_degree']} | — | — | — | 0/0 |")
            continue
        dm, db, ratio = peaks(batches)
        degree = record['basis_degree']
        early = [b for b in batches if b[0] <= degree]
        prefix = f'{peaks(early)[2]:.3f}' if early else '—'
        factor = sum(b[3] for b in batches) / sum(b[2] for b in batches)
        diagonal = sum(b[1] == b[4] and b[2] == b[3] for b in batches)
        print(f"| {record['id']} | {widths} | {dm} | {db} | {degree} | {prefix} | "
              f"{ratio:.3f} | {factor:.3f} | {diagonal}/{len(batches)} |")


def balanced(rows):
    groups = defaultdict(list)
    for row in rows:
        if row['k'] == row['n_y'] and 5 <= int(row['k']) <= 8:
            groups[row['kind'], int(row['k']), int(row['support'])].append(row)
    print()
    print('## Balanced bilinear inputs from #1034')
    print()
    print('| Kind | Side | Support / 1000 | Done | Failed | Skipped | Max degree range | Median S |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|')
    for (kind, side, support), group in sorted(groups.items()):
        counts = Counter(r['status'] for r in group)
        done = [r for r in group if r['status'] == 'done']
        degrees = [int(r['degree']) for r in done]
        ratios = [int(r['largest_matrix']) / int(r['largest_block']) for r in done]
        span = f'{min(degrees)}–{max(degrees)}' if done else '—'
        ratio = f'{median(ratios):.3f}' if done else '—'
        print(f"| {kind} | {side} | {support} | {len(done)} | {counts['failed']} | "
              f"{counts['skipped']} | {span} | {ratio} |")


if __name__ == '__main__':
    with (HERE / 'counts.jsonl').open() as records:
        structured(map(json.loads, records))
    with (HERE.parent / '1034-bilinear-census/counts.tsv').open() as rows:
        balanced(csv.DictReader(rows, delimiter='\t'))
