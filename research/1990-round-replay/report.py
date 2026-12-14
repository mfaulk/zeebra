"""Aggregate coefficient products, charging a full cold restart on fallback."""
import csv
from collections import defaultdict
from pathlib import Path


def ratio(a, b):
    return f'{a/b:.4f}' if b else '—'


def summarize(rows):
    full = paid = checks = exact = applied = 0
    for row in rows:
        cold = int(row['full_forward']) + int(row['full_backward'])
        replay = int(row['apply_forward']) + int(row['apply_backward'])
        check = int(row['check'])
        success = row['fallback'] == 'ok'
        exact += row['divergence'] == 'None'
        applied += success
        full += cold
        checks += check
        paid += replay + check + (0 if success else cold)
    return exact, applied, full, paid, ratio(paid, full), ratio(checks, paid)


def report(directory):
    groups = defaultdict(list)
    for path in sorted(directory.glob('*.tsv')):
        with path.open() as source:
            for row in csv.DictReader(source, delimiter='\t'):
                groups[row['shape'], row['variant']].append(row)
    print('| Shape | Change | Exact traces | Applied | Cold | Paid | Paid / cold | Check / paid |')
    print('|---|---|---:|---:|---:|---:|---:|---:|')
    for (shape, variant), rows in groups.items():
        if [r['seed'] for r in rows] != list('123456'):
            raise ValueError((shape, variant))
        exact, applied, full, paid, cost, share = summarize(rows)
        print(f'| {shape} | {variant} | {exact}/6 | {applied}/6 | {full} | {paid} | {cost} | {share} |')


if __name__ == '__main__':
    report(Path(__file__).resolve().parent)
