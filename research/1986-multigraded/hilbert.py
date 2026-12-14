"""Exact multigraded Hilbert coefficients and a regular-sequence forecast (#1986)."""
from collections import Counter, defaultdict
from itertools import product
from math import comb, prod

P = 32003


def degree(exponents, sizes):
    if len(exponents) != sum(sizes) or min(sizes) < 1 or min(exponents) < 0:
        raise ValueError("invalid monomial or block sizes")
    it = iter(exponents)
    return tuple(sum(next(it) for _ in range(n)) for n in sizes)


def free(sizes, target):
    """Dimension in a polynomial ring before imposing equations."""
    return prod(comb(n + d - 1, d) if d >= 0 else 0 for n, d in zip(sizes, target, strict=True))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def numerator(leads, sizes, target):
    """Inclusion-exclusion on multiples, retaining only LCMs that can reach target."""
    terms = {(0,) * sum(sizes): 1}
    for lead in leads:
        if min(minus(target, degree(lead, sizes))) < 0:
            continue
        for old, weight in list(terms.items()):
            lcm = tuple(map(max, old, lead))
            if min(minus(target, degree(lcm, sizes))) >= 0:
                terms[lcm] = terms.get(lcm, 0) - weight
                if not terms[lcm]:
                    del terms[lcm]
    result = Counter()
    for powers, weight in terms.items():
        result[degree(powers, sizes)] += weight
    return result


def hilbert(leads, sizes, target):
    return sum(c * free(sizes, minus(target, d))
               for d, c in numerator(leads, sizes, target).items())


def forecast(sizes, target, shape, m):
    """Coefficient of the formal complete intersection series, clipped at zero."""
    return max(0, sum((-1)**i * comb(m, i) * free(sizes, minus(target, [i*d for d in shape]))
                      for i in range(m + 1)))


def pivots_at(case, extra):
    """Independent GF(32003) row reduction of all input multiples at shape + extra."""
    pivots = {}
    for powers in product(*(range(d + 1) for d in extra)):
        multiplier = [v for a, d in zip(powers, extra) for v in (a, d - a)]
        # Within one total degree the smallest reversed tuple leads in grevlex.
        columns = [tuple(x + y for x, y in zip(term, multiplier, strict=True))[::-1]
                   for term in case['terms']]
        for coefficients in case['coefficients']:
            row = dict(zip(columns, coefficients, strict=True))
            while row:
                pivot = min(row)
                if pivot not in pivots:
                    scale = pow(row[pivot], -1, P)
                    pivots[pivot] = {j: c * scale % P for j, c in row.items()}
                    break
                factor = row[pivot]
                for j, c in pivots[pivot].items():
                    value = (row.get(j, 0) - factor * c) % P
                    if value:
                        row[j] = value
                    else:
                        row.pop(j, None)
    return {p[::-1] for p in pivots}


def compare(case, depth=6):
    shape = tuple(case['degree'])
    sizes = (2,) * len(shape)
    leads = case['leads']
    counts = Counter(degree(g, sizes) for g in leads)
    if len(set(map(tuple, case['terms']))) != free(sizes, shape):
        raise ValueError("incomplete input support")
    if any(not 0 < c < P for row in case['coefficients'] for c in row):
        raise ValueError("expected nonzero field coefficients")
    if any(degree(t, sizes) != shape for t in case['terms']):
        raise ValueError("input is not homogeneous in the declared grading")
    targets = {tuple(x + y for x, y in zip(shape, extra))
               for extra in product(range(depth + 1), repeat=len(shape)) if sum(extra) <= depth}
    # Also verify every later degree with a new lead. These are positive cases only.
    for target in sorted(targets.union(counts), key=lambda t: (sum(t), t)):
        extra = minus(target, shape)
        if min(extra) < 0:
            raise ValueError("lead outside the input grading cone")
        prior = [g for g in leads if sum(g) < sum(target)]
        before = hilbert(prior, sizes, target)
        exact = hilbert(leads, sizes, target)
        observed = counts[target]
        pivots = pivots_at(case, extra)
        if any(tuple(g) not in pivots for g in leads if degree(g, sizes) == target):
            raise ValueError(f"unexpected leading monomial at {target}")
        if exact != free(sizes, target) - len(pivots) or before - exact != observed:
            raise ValueError(f"rank or minimal lead mismatch at {target}")
        model = forecast(sizes, target, shape, len(case['coefficients']))
        yield target, before, exact, max(0, before - model), observed


def peaks(case):
    """Return independent maxima over matrices and over regrouped blocks."""
    batches = defaultdict(list)
    for index, total, rows, cols, *multi in case['blocks']:
        if sum(multi) != total or len(multi) != len(case['degree']) or min(rows, cols) <= 0:
            raise ValueError("invalid block")
        batches[index].append((total, rows, cols))
    matrices, blocks = [], []
    for group in batches.values():
        degrees, rows, cols = zip(*group)
        if len(set(degrees)) != 1:
            raise ValueError("mixed matrix degrees")
        matrices.append((sum(rows) * sum(cols), degrees[0]))
        blocks.extend((r * c, d) for d, r, c in group)
    return max(matrices), max(blocks)
