"""Eliminate across triples of kernel columns in the GF(31) affine census."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

from all_columns import all_columns, coverage, histograms
from joint import coordinates, joint
from minors import leads, order
from multiples import combined_table, load


def lower_basis(binary, blocks, degree, path):
    """Eliminate the local echelon rows whose pivots are below degree."""
    height = 0
    top = set()
    columns = defaultdict(list)
    for terms, pivots, vectors in blocks:
        # At top degree every factor comes from its equation's group.
        # Distinct histograms have disjoint columns here. A cancellation
        # of top parts therefore already occurs within each histogram.
        cut = 0
        for j in pivots:
            if sum(terms[j][1]) < degree:
                break
            top.add(terms[j])
            cut += 1
        for term, v in zip(terms, vectors, strict=True):
            if len(v) > cut:
                columns[term].append((height, v[cut:]))
        height += len(pivots) - cut

    if not height:
        return top, ([], [], [])
    if height > 32000 or height * len(columns) > 1_400_000_000:
        raise ValueError('outside lower basis budget')
    terms = sorted(columns, key=lambda q: (order(q[1]), q[0]), reverse=True)
    with tempfile.TemporaryFile() as stream:
        col = np.zeros(height, dtype=np.uint8)
        for term in terms:
            col.fill(0)
            for offset, v in columns[term]:
                col[offset:offset+len(v)] = v
            stream.write(col.tobytes())
        stream.seek(0)
        ids = subprocess.check_output([binary, str(height), path], stdin=stream)
    pivots = list(map(int, ids.split()))
    return top, (terms, pivots, coordinates(path, len(terms), pivots))


def remove_shared(block, shared):
    """Keep a complement to the earlier triples' known common rows."""
    terms, ids, vectors = block
    keep = np.array([terms[i] not in shared for i in ids], dtype=bool)
    if keep.all():
        return block
    # Replace the echelon rows at shared pivots by the known common
    # witnesses. This triangular basis change leaves the other rows
    # untouched. The replacement rows are already in the earlier span.
    return (terms, [i for i, take in zip(ids, keep) if take],
            [v[keep[:len(v)]] for v in vectors])


def combined(binary, data, groups):
    """Return the separate pivot union and new pivots from cross-triple cancellation."""
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('expected GF(31)')
    k = data['k']
    if any(sum(e[:k]) != 1 or sum(e[k:]) != 1 for e in leads(data['system'])):
        raise ValueError('expected bilinear leads')
    degree = k + 3
    top = set()
    blocks = []
    pairs = {}
    with tempfile.TemporaryDirectory() as tmp:
        for j, piece in enumerate(combinations(range(groups), 3)):
            with histograms(binary, data, groups, active=piece) as (local, _):
                high, low = lower_basis(binary, local, degree, Path(tmp) / str(j))
            # Top-degree terms determine their histogram. Repeated copies
            # of the same histogram have identical rows in each triple.
            top.update(high)
            shared = set()
            for pair in combinations(piece, 2):
                if pair in pairs:
                    shared.update(pairs[pair])
                else:
                    _, union, extra = all_columns(binary, data, groups, active=pair)
                    pairs[pair] = union | extra
            blocks.append(remove_shared(low, shared))
        _, union, extra = joint(binary, blocks)
    return top | union, extra


def report(binary):
    name = 'ks-m6-n8-k5-r3-s2'
    data = load(name)
    union, extra = combined(binary, data, 5)
    dropped, counts = coverage(binary, name, data, union | extra)
    print(f'# {name} with joint elimination across all ten triples (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Previous hits include the full-degree screen and earlier affine pairs.\n')
    print(f'The triples have {len(union)} distinct pivots. Joint elimination adds '
          f'{len(extra)} for rank {len(union | extra)}, including {dropped} '
          'below shifted degree eight.\n')
    combined_table(data, counts)


if __name__ == '__main__':
    report(sys.argv[1])
