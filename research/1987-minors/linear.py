"""Joint affine x-Jacobian span with constant and linear y multipliers over GF(31)."""
from collections import defaultdict
from pathlib import Path
import sys
import tempfile

from joint import coordinates, joint
from minors import leads, matrix
from multiples import combined_counts, combined_table, load, multiples, previous, shifted


def linear(binary, data):
    """Return the rank sum, pivot union and additional joint pivots."""
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('expected GF(31)')
    a, y = matrix(data, True, True, homogenize=True)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'basis'
        terms, ids = multiples(binary, a, y, leads(data['system']), 0, coordinates=path)
        vectors = coordinates(path, len(terms), ids)
        blocks = [(terms, ids, vectors)]
        blocks.extend((shifted(terms, v), ids, vectors) for v in y)
        # The seed 1 quotient needs 17,920 x 96,999 bytes on disk.
        return joint(binary, blocks, residual_budget=1_800_000_000)


def counts(rows, terms):
    """Include multiples at every degree, even above the constant threshold."""
    by_generator = defaultdict(list)
    for i, power in terms:
        by_generator[i].append(power)

    def matches(i, e):
        return any(all(a <= b for a, b in zip(q, e, strict=True)) for q in by_generator[i])

    return combined_counts(rows, matches)


def summary(binary, name, data, total, union, extra):
    terms = union | extra
    dropped = sum(sum(e) < data['k'] + 3 for _, e in terms)
    print(f'# {name} with linear y multipliers on the x Jacobian (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Previous hits include the full-degree screen and constant affine cofactors. '
          'New hits include multiples of the joint span’s leads.\n')
    print(f'The individual ranks sum to {total} with {len(union)} distinct pivots. '
          f'Joint elimination adds {len(extra)} for rank {len(union | extra)}, '
          f'including {dropped} below shifted degree seven.\n')
    combined_table(data, counts(previous(binary, name, data), terms))


if __name__ == '__main__':
    binary = sys.argv[1]
    name = 'ks-m7-n7-k4-r5-s1'
    data = load(name)
    summary(binary, name, data, *linear(binary, data))
