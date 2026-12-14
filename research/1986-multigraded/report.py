"""Validate the panel and emit per-multidegree predictions and observed counts."""
import json
import sys
from pathlib import Path

from hilbert import compare, peaks

HERE = Path(__file__).resolve().parent
SHAPES = {(1, 1): 3, (2, 1): 3, (1, 1, 1): 4, (1, 1, 1, 1): 5}
DEPTH = 6


def label(values):
    return ','.join(map(str, values))


def main():
    expected = {(shape, seed) for shape in SHAPES for seed in range(1, 4)}
    print('shape', 'seed', 'target', 'sample', 'before', 'hilbert', 'predicted', 'observed', sep='\t')
    print('| Shape | Seed | Leads | Matrix peak (degree) | Block peak (degree) | S | S through basis maximum (degree) | '
          'Grid errors / cells | Later errors / cells | Predicted / observed |', file=sys.stderr)
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|', file=sys.stderr)
    for line in (HERE / 'cases.jsonl').read_text().splitlines():
        case = json.loads(line)
        shape, seed = tuple(case['degree']), case['seed']
        expected.remove((shape, seed))
        if len(case['coefficients']) != SHAPES[shape]:
            raise ValueError('wrong number of equations')
        (area, d), (block, b) = peaks(case)
        top = max(map(sum, case['leads']))
        early = [row for row in case['blocks'] if row[1] <= top]
        (matrix, _), (largest, _) = peaks(dict(case, blocks=early))
        errors, cells = [0, 0], [0, 0]
        predicted = observed = 0
        for target, before, exact, estimate, actual in compare(case, DEPTH):
            late = sum(target) > sum(shape) + DEPTH
            errors[late] += estimate != actual
            cells[late] += 1
            predicted += estimate
            observed += actual
            print(label(shape), seed, label(target), 'later' if late else 'grid',
                  before, exact, estimate, actual, sep='\t')
        if observed != len(case['leads']):
            raise ValueError('missing leading monomial')
        print(f'| ({label(shape)}) | {seed} | {observed} | {area:,} ({d}) | {block:,} ({b}) | '
              f'{area/block:.3f} | {matrix/largest:.3f} ({top}) | {errors[0]} / {cells[0]} | {errors[1]} / {cells[1]} | '
              f'{predicted} / {observed} |', file=sys.stderr)
    if expected:
        raise ValueError(f'missing cases: {expected}')


if __name__ == '__main__':
    main()
