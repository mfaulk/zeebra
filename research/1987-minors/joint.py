"""Combine local column bases in descending module order."""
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


def joint(binary, blocks, *, products=None, image_budget=1_400_000_000,
          residual_budget=1_400_000_000):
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
    width = len(columns) - len(union)
    if not width:
        return total, union, set()
    if size > 32000 or size * width > residual_budget:
        raise ValueError('outside residual matrix budget')
    # A dot product sums at most one product per local pivot. Use the
    # smaller exact format when even the largest possible sum fits.
    dtype = np.float32 if max(len(p) for _, p, _ in blocks) * 30**2 <= 2**24 else np.float64
    if products is not None:
        dtype = np.uint8
    step = image_budget // (np.dtype(dtype).itemsize * total)
    if not step:
        raise ValueError('outside coordinate image budget')
    terms = sorted(columns, key=lambda q: (order(q[1]), q[0]), reverse=True)
    residual = [term for term in terms if term not in union]
    # Each quotient coordinate obeys the same linear recurrence independently.
    # Write slices of the projected matrix into their final column positions.
    with tempfile.TemporaryFile() as stream:
        args = [binary, str(size)]
        if products is not None:
            args.extend(['--binary', str(len(products))])
            products.tofile(stream)
        offset = stream.tell()
        stream.truncate(offset + size * width)
        matrix = np.memmap(stream, mode='r+', offset=offset, dtype=np.uint8, shape=(width, size))
        for start in range(0, size, step):
            project(blocks, columns, terms, start, matrix[:, start:start+step], dtype, products)
        matrix.flush()
        del matrix
        stream.seek(0)
        ids = subprocess.check_output(args, stdin=stream)
    return total, union, {residual[int(i)] for i in ids.split()}


def project(blocks, columns, terms, start, output, dtype, products):
    """Project onto the quotient coordinates starting at start."""
    size = output.shape[1]
    images = [np.zeros((len(p), size), dtype=dtype) for _, p, _ in blocks]
    active = [np.empty(len(p), dtype=int) for _, p, _ in blocks]
    counts = [0] * len(blocks)

    def save(b, i, image):
        # Pack only nonzero images in discovery order.
        active[b][counts[b]] = i
        images[b][counts[b]] = image
        counts[b] += 1

    used = 0
    row = 0
    for term in terms:
        value = np.zeros(size, dtype=np.int64 if products is None else np.uint8)
        new = []
        for b, v, fresh in columns[term]:
            n = counts[b]
            if n:
                coeff = v[active[b][:n]]
                if products is not None:
                    ids = np.flatnonzero(coeff)
                    if len(ids):
                        value ^= np.bitwise_xor.reduce(products[coeff[ids, None], images[b][ids]], axis=0)
                elif coeff.any():
                    value += (coeff @ images[b][:n]).astype(np.int64)
            if fresh:
                new.append((b, len(v)-1, int(v[-1])))
        if new:
            # Make this column zero in the quotient. All but one of its
            # new coordinates are independent, and the last is forced.
            b, i, c = new.pop()
            for other, j, weight in new:
                if start <= used < start + size:
                    unit = np.zeros(size)
                    unit[used - start] = 1
                    save(other, j, unit)
                    value[used - start] = weight
                used += 1
            if products is None:
                image = -pow(c, -1, 31) * value % 31
            else:
                inv = np.flatnonzero(products[c] == 1).item()
                image = products[inv, value]
            if image.any():
                save(b, i, image)
        else:
            if value.any():
                output[row] = value % 31 if products is None else value
            row += 1
    assert row == len(output) and used >= start + size
