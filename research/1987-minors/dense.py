"""Degree-bounded dense bilinear cofactor census over GF(31)."""
import sys

from minors import classify
from multiples import combined_counts, combined_table, load, span


def dense(binary, name, data):
    ceiling = max(map(int, data['products']))
    affine = not name.endswith('-h')
    first, x_ranks = span(binary, data, True, ceiling, affine=affine)
    second, y_ranks = span(binary, data, False, ceiling, affine=affine)
    if first.keys() & second.keys():
        raise ValueError('shared leads require joint elimination')
    first.update(second)
    labels = classify(binary, name, data)
    rows = []
    for (i, cost, e), label in zip(data['zeros'], labels, strict=True):
        term = (i, tuple(e))
        if label not in ('hit', 'miss') or (label == 'hit' and term not in first):
            raise ValueError('incomplete or inconsistent baseline')
        rows.append((i, cost, e, label == 'hit'))
    counts = combined_counts(rows, lambda i, e: (i, tuple(e)) in first)
    drops = sum(sum(e) < bound for (_, e), bound in first.items())
    return x_ranks, y_ranks, len(first), drops, counts


def report(binary):
    print('# Dense cofactor multiples through the working degree (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Previous hits come from the full-degree screen. Ranks are listed by '
          'multiplier degree starting at zero, cumulatively for the affine input.')
    for name in ('5x5-h', '5x5-a', '6x6-h'):
        data = load(name)
        x, y, rank, drops, counts = dense(binary, name, data)
        print(f'\n## {name}\n')
        print(f'Ranks before multiplication in the differentiated block are {x} '
              f'for the x Jacobian and {y} for the y Jacobian. '
              f'Together with mixed multipliers the rank is {rank}. '
              f'Pivots first witnessed above their shifted degree total {drops}.\n')
        combined_table(data, counts)


if __name__ == '__main__':
    report(sys.argv[1])
