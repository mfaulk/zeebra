"""Affine cofactors on every triple of the five KS kernel columns (#1987)."""
from functools import cache
from itertools import combinations
import sys

from affine import union_bounds
from all_columns import all_columns, coverage
from multiples import combined_table, load


def triples(binary, data, groups):
    """Return local ranks, witnessed terms and the unresolved rank gap."""
    ranks = {}

    @cache
    def evaluate(piece):
        _, union, extra = all_columns(binary, data, groups, active=piece)
        terms = union | extra
        ranks[piece] = len(terms)
        return terms

    pieces = list(combinations(range(groups), 3))
    _, terms, gap = union_bounds(pieces, evaluate)
    return [ranks[p] for p in pieces], terms, gap


def report(binary):
    name = 'ks-m6-n8-k5-r3-s2'
    data = load(name)
    ranks, terms, gap = triples(binary, data, 5)
    dropped, counts = coverage(binary, name, data, terms)
    print(f'# {name} with constant affine cofactors on kernel-column triples (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Previous hits include the full-degree screen and earlier affine pairs.\n')
    summary = (f'Each of the {len(ranks)} triples has rank {ranks[0]}'
               if len(set(ranks)) == 1 else f'The ranks in lexicographic order are {ranks}')
    print(f'{summary}. The ranks sum to {sum(ranks)}. The union contains {len(terms)} pivots, '
          f'including {dropped} below shifted degree eight. '
          f'The joint rank is between {len(terms)} and {len(terms) + gap}.\n')

    combined_table(data, counts)


if __name__ == '__main__':
    report(sys.argv[1])
