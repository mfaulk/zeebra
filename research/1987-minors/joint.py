"""Combine local GF(31) column bases in descending module order."""
from collections import defaultdict
import subprocess
import tempfile

import numpy as np

from minors import order


def coordinates(path, width, pivots):
    """Read the variable-length coordinate columns emitted by pivot.rs."""
    ranks = np.zeros(width, dtype=np.int64)
    ranks[pivots] = 1
    ends = ranks.cumsum().cumsum()
    if path.stat().st_size != ends[-1]:
        raise ValueError('wrong coordinate file length')
    values = np.memmap(path, dtype=np.uint8, mode='r') if ends[-1] else b''
    return [values[start:end] for start, end in zip([0, *ends[:-1]], ends)]


def joint(binary, blocks):
    """Pivot the stacked blocks, each given as (terms, local pivots, coordinates)."""
    columns = defaultdict(list)
    union = set()
    total = 0
    for b, (terms, pivots, vectors) in enumerate(blocks):
        fresh = set(pivots)
        total += len(fresh)
        for j, (term, v) in enumerate(zip(terms, vectors, strict=True)):
            if j in fresh:
                union.add(term)
            if len(v):
                columns[term].append((b, v, j in fresh))

    # Factor out one independent column per term in the pivot union. Only
    # simultaneous discoveries leave free coordinates in the quotient.
    size = total - len(union)
    if not size:
        return total, union, set()
    if size > 32000 or size * len(columns) > 1_400_000_000:
        raise ValueError('outside residual matrix budget')
    if 8 * total * size > 1_400_000_000:
        raise ValueError('outside coordinate image budget')
    images = [np.zeros((len(p), size)) for _, p, _ in blocks]
    active = [np.empty(len(p), dtype=int) for _, p, _ in blocks]
    counts = [0] * len(blocks)

    def save(b, i, image):
        # Pack only nonzero images in discovery order.
        active[b][counts[b]] = i
        images[b][counts[b]] = image
        counts[b] += 1

    used = 0
    residual = []
    with tempfile.TemporaryFile() as stream:
        for term in sorted(columns, key=lambda q: (order(q[1]), q[0]), reverse=True):
            value = np.zeros(size, dtype=np.int64)
            new = []
            for b, v, fresh in columns[term]:
                n = counts[b]
                if n:
                    coeff = v[active[b][:n]]
                    if coeff.any():
                        # Exact in binary64: <= 32000 summands of at most 30*30.
                        value += (coeff @ images[b][:n]).astype(np.int64)
                if fresh:
                    new.append((b, len(v)-1, int(v[-1])))
            if new:
                # Make this column zero in the quotient. All but one of its
                # new coordinates are independent, and the last is forced.
                b, i, c = new.pop()
                for other, j, weight in new:
                    unit = np.zeros(size)
                    unit[used] = 1
                    save(other, j, unit)
                    value[used] = weight
                    used += 1
                image = -pow(c, -1, 31) * value % 31
                if image.any():
                    save(b, i, image)
            elif used and (value % 31).any():
                residual.append(term)
                stream.write((value % 31).astype(np.uint8).tobytes())
        assert used == size
        stream.seek(0)
        ids = subprocess.check_output([binary, str(size)], stdin=stream)
    return total, union, {residual[int(i)] for i in ids.split()}
