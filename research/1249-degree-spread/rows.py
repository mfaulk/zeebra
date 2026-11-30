#!/usr/bin/env python3
"""#1249 / #1151: the rows of the `DegreeSpread` read, as `corpus-instance-v1` catalogs.

    rows.py development > development.json
    rows.py held-out    > held-out.json
    rows.py second      > second.json         # the second read's fresh rows
    rows.py list                              # set, id and role, one per line

Ladder and planted rows come from the #1007 structural generators (`tools/m34_structural_corpus.py`);
the Symbolic Data rows are copied from the M34 public corpus, development cohort only. No M34
validation or untouched cohort row is emitted: `main` asserts it.
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_structural_corpus as corpus  # noqa: E402

# The primes `sig_f4_study` instantiates at every variable count, beside the corpus's p31 and p64.
corpus.FIELDS.update(goldilocks=2**64 - 2**32 + 1, w353=2**64 - 353, gf32003=32003, gf31=31)
PD = 'zb/planted-dense'
PS = 'zb/planted-sparse'
P = corpus.P
PUBLIC = ROOT / 'research/m34-public-corpus/catalog.json'


THIN = 'zb1249/thinned-planted'
STEPS = 'zb1249/sparse-steps'


def thinned_family(rng, n, degrees, percent):
    """Planted dense generators keeping `percent`% of each one's nonconstant monomials, one of them
    of top degree: the planted-dense shape at a chosen density."""
    w = [rng.integer(-5, 5) for _ in range(n)]
    equations = []
    for d in degrees:
        support = corpus.monomials(n, range(n), 1, d)
        top = [k for k in support if sum(k) == d]
        first = top[rng.below(len(top))]
        keep = max(1, len(support) * percent // 100)
        support = [first] + rng.sample([k for k in support if k != first], keep - 1)
        g = corpus.random_poly(rng, support)
        equations.append(corpus.add(g, {(0,) * n: corpus.evaluate(g, w)}, -1))
    return n, equations, {'witness': w}, []


def steps_family(rng, n, terms, homogeneous):
    """One generator per degree 1..n with `terms` random monomials, the Cyclic degree profile on
    random supports. `homogeneous`: every monomial of generator d has degree d and only the last
    generator carries a constant, as in Cyclic; otherwise each has degrees 1..d and a constant."""
    equations = []
    for d in range(1, n + 1):
        top = corpus.monomials(n, range(n), d, d)
        first = top[rng.below(len(top))]
        pool = top if homogeneous else corpus.monomials(n, range(n), 1, d)
        pool = [k for k in pool if k != first]
        g = corpus.random_poly(rng, [first] + rng.sample(pool, min(terms, len(pool) + 1) - 1))
        if not homogeneous or d == n:
            g[(0,) * n] = rng.coefficient()
        equations.append(g)
    return n, equations, {}, []


def homogeneous_family(rng, n, degrees, terms):
    """`terms` random monomials of exact degree d per generator, a constant on the last only: the
    one-inhomogeneous-generator shape on a degree profile that is not Cyclic's ladder."""
    equations = []
    for i, d in enumerate(degrees):
        top = corpus.monomials(n, range(n), d, d)
        g = corpus.random_poly(rng, rng.sample(top, min(terms, len(top))))
        if i == len(degrees) - 1:
            g[(0,) * n] = rng.coefficient()
        equations.append(g)
    return n, equations, {}, []


def hidden_chain_family(rng, n, degrees):
    """A dense triangular chain f_i = x_i^d_i + r_i(x_1..x_i) with mixed degrees under a unimodular
    coordinate change: dense mixed-degree generators that are not planted."""
    equations = corpus.triangular_chain(rng, n, degrees)
    a = corpus.unit_triangular_product(rng, n)
    forms = [{corpus.unit(n, j): a[i][j] for j in range(n) if a[i][j]} for i in range(n)]
    return n, [corpus.substitute(f, forms, n) for f in equations], {'vdim': __import__('math').prod(degrees)}, []


def column_minors_family(rng, n, column_degrees):
    """2 x 2 minors of a 2 x k matrix whose column j holds dense forms of degree <= column_degrees[j]:
    determinantal generators of mixed degree."""
    matrix = [[corpus.random_poly(rng, corpus.monomials(n, range(n), 0, d)) for d in column_degrees]
              for _ in range(2)]
    return n, corpus.minors(matrix, 2, n), {}, []


def products_family(rng, n, factor_degrees):
    """f_i = g_i * h_i with g_i, h_i dense of the given degrees: dense mixed-degree generators that
    are reducible, so neither planted nor a chain."""
    dense = lambda d: corpus.random_poly(rng, corpus.monomials(n, range(n), 0, d))  # noqa: E731
    return n, [corpus.mul(dense(a), dense(b)) for a, b in factor_degrees], {}, []


def homogenized_family(rng, name, n):
    """A ladder system in n variables made homogeneous with one more variable: every generator
    homogeneous, on the degree profile of the ladder (Reimer's 2..n+1, Cyclic's 1..n)."""
    equations = [{k + (max(map(sum, f)) - sum(k),): c for k, c in f.items()} for f in corpus.LADDERS[name](n)]
    return n + 1, equations, {}, []


HOM, CHAIN, MINORS = 'zb1249/sparse-homogeneous', 'zb1249/hidden-chain', 'zb1249/column-minors'
PROD, HLAD = 'zb1249/dense-products', 'zb1249/homogenized-ladder'
corpus.FAMILIES.update({THIN: thinned_family, STEPS: steps_family, HOM: homogeneous_family,
                        CHAIN: hidden_chain_family, MINORS: column_minors_family,
                        PROD: products_family, HLAD: homogenized_family})


def ladder(name, n):
    return P(f'{name}-{n}', name, name=name, n=n)


def thinned(n, degrees, percent, seed, tag):
    return P(f'thin-{n}-{len(degrees)}-{tag}-{percent}pc-s{seed}', THIN, seed, n=n, degrees=degrees,
             percent=percent)


def homogeneous(n, degrees, terms, seed, tag):
    return P(f'shom-{n}-{tag}-t{terms}-s{seed}', HOM, seed, n=n, degrees=degrees, terms=terms)


def chain(n, degrees, seed, tag):
    return P(f'chain-{n}-{tag}-s{seed}', CHAIN, seed, n=n, degrees=degrees)


def column_minors(n, column_degrees, seed, tag=''):
    return P(f'cmin-2x{len(column_degrees)}-n{n}{tag}-s{seed}', MINORS, seed, n=n, column_degrees=column_degrees)


def products(n, factor_degrees, seed, tag):
    return P(f'dprod-{n}-{tag}-s{seed}', PROD, seed, n=n, factor_degrees=factor_degrees)


def homogenized(name, n):
    return P(f'h{name}-{n}', HLAD, name=name, n=n)


def steps(n, terms, homogeneous, seed):
    kind = 'hom' if homogeneous else 'inh'
    return P(f'steps-{kind}-{n}-t{terms}-s{seed}', STEPS, seed, n=n, terms=terms, homogeneous=homogeneous)


def planted(n, degrees, seed, tag, terms=None):
    kind, family = ('ps', PS) if terms else ('pd', PD)
    extra = dict(terms=terms) if terms else {}
    return P(f'{kind}-{n}-{len(degrees)}-{tag}-s{seed}', family, seed, n=n, degrees=degrees, **extra)


# (problem or public id, fields, role). Development: the rows the two issues and the notes they
# cite already read, and every M34 development-cohort row `DegreeSpread` refuses today.
DEVELOPMENT = [
    (ladder('cyclic', 7), ['p31'], 'target'),
    (ladder('cyclic', 8), ['p31'], 'target'),
    (planted(6, [2] * 4 + [4] * 4, 1, 'd2d4'), ['p31'], 'target'),
    (planted(7, [2] * 4 + [4] * 3, 1, 'd2d4'), ['p31'], 'target'),
    (planted(6, [3] * 4 + [5] * 2, 1, 'd3d5'), ['p31'], 'target'),
    ('sd-ellipsoid-m2', ['p31'], 'target'),
    (ladder('cyclic', 6), ['p31'], 'adverse'),
    (ladder('reimer', 6), ['p31'], 'adverse'),
    (ladder('reimer', 7), ['p31'], 'adverse'),
    ('sd-hairer-2', ['p31'], 'adverse'),
    ('sd-hairer-2-1', ['p31'], 'adverse'),
    ('sd-butcher', ['p31'], 'adverse'),
    ('sd-fourbodyproblem', ['p31'], 'adverse'),
    ('sd-heron', ['p31'], 'adverse'),
    ('sd-ellipsoid-2', ['p31'], 'adverse'),
    ('sd-ellipsoid-4', ['p31'], 'adverse'),
    # Where between Reimer's density and the planted rows' the engines cross.
    *[(thinned(7, [2] * 4 + [4] * 3, pc, 1, 'd2d4'), ['p31'], 'threshold') for pc in (5, 10, 20, 35, 50, 75)],
    *[(thinned(6, [3] * 4 + [5] * 2, pc, 1, 'd3d5'), ['p31'], 'threshold') for pc in (5, 10, 20, 35, 50, 75)],
    # Is it homogeneity that sets Cyclic apart from Reimer? Cyclic's degree profile on random supports.
    *[(steps(n, t, hom, 1), ['p31'], 'hypothesis') for n in (6, 7) for t in (n, 2 * n) for hom in (True, False)],
]

# Held-out: declared on #1249 before any of these was solved. Sizes, seeds, shapes and primes the
# development set does not hold. The primes are the ones `sig_f4_study` instantiates at the row's
# variable count: the first submission named 2^64 - 59, BabyBear and KoalaBear on rows it cannot
# build there, stopped on its first attempts with nothing solved, and was amended on the issue.
# Roles: `dense` rows change route at every worker count (density rule), `homogeneous` rows at one
# worker only (homogeneity rule), `adverse` rows keep today's route under the candidate.
HELD_OUT = [
    (planted(6, [3] * 4 + [5] * 2, 2, 'd3d5'), ['w353'], 'dense'),
    (planted(7, [2] * 4 + [4] * 3, 2, 'd2d4'), ['gf32003'], 'dense'),
    (planted(6, [2] * 5 + [5] * 2, 1, 'd2d5'), ['p31'], 'dense'),
    (planted(6, [2] * 2 + [3] * 2 + [4] * 2, 1, 'd2d3d4'), ['goldilocks'], 'dense'),
    (planted(8, [2] * 6 + [4] * 2, 1, 'd2d4'), ['p31'], 'dense'),
    (thinned(7, [2] * 4 + [4] * 3, 25, 2, 'd2d4'), ['p31'], 'dense'),
    (thinned(6, [3] * 4 + [5] * 2, 60, 2, 'd3d5'), ['goldilocks'], 'dense'),
    (chain(6, [2] * 3 + [4] * 3, 1, 'd2d4'), ['p31'], 'dense'),
    (chain(6, [3] * 4 + [5] * 2, 1, 'd3d5'), ['w353'], 'dense'),
    (column_minors(6, [1] * 5 + [2] * 2, 1), ['p31'], 'dense'),
    (ladder('cyclic', 7), ['gf32003'], 'homogeneous'),
    (ladder('cyclic', 8), ['p64'], 'homogeneous'),
    (steps(7, 10, True, 2), ['p31'], 'homogeneous'),
    (steps(6, 9, True, 3), ['w353'], 'homogeneous'),
    (homogeneous(6, [2] * 3 + [4] * 3, 8, 1, 'd2d4'), ['p31'], 'homogeneous'),
    (homogeneous(6, [2, 2, 3, 3, 5, 5], 8, 1, 'd2d3d5'), ['gf32003'], 'homogeneous'),
    (ladder('reimer', 6), ['w353'], 'adverse'),
    (ladder('reimer', 7), ['goldilocks'], 'adverse'),
    ('sd-hairer-2', ['p64'], 'adverse'),
    (steps(6, 8, False, 2), ['p31'], 'adverse'),
    (thinned(7, [2] * 4 + [4] * 3, 5, 2, 'd2d4'), ['p31'], 'adverse'),
    (thinned(6, [3] * 4 + [5] * 2, 12, 2, 'd3d5'), ['p31'], 'adverse'),
    (ladder('eco', 10), ['p31'], 'adverse'),
]

# Second read: declared on #1249 before any of these was solved by either arm. No row of the first
# read's dense or homogeneous sets is here; shapes it used reappear only at a new seed and prime.
# Sizes were chosen by analogy with the first read's base times, without solving anything.
SECOND = [
    # (A) planted dense: new seeds and primes, and four shapes the first read did not hold.
    (planted(7, [2] * 4 + [4] * 3, 3, 'd2d4'), ['goldilocks'], 'dense'),
    (planted(7, [2] * 4 + [4] * 3, 4, 'd2d4'), ['gf31'], 'dense'),
    (planted(6, [3] * 4 + [5] * 2, 3, 'd3d5'), ['gf32003'], 'dense'),
    (planted(8, [2] * 6 + [4] * 2, 2, 'd2d4'), ['w353'], 'dense'),
    (planted(7, [2] * 3 + [3] * 2 + [4] * 2, 1, 'd2d3d4'), ['p31'], 'dense'),
    (planted(6, [2] * 3 + [4] * 3, 2, 'd2d4'), ['gf32003'], 'dense'),
    (planted(6, [2] * 4 + [5] * 2, 1, 'd2d5'), ['goldilocks'], 'dense'),
    (planted(7, [2] * 5 + [4] * 3, 1, 'd2d4'), ['w353'], 'dense'),
    (planted(6, [3] * 3 + [5] * 3, 1, 'd3x3d5x3'), ['p31'], 'dense'),
    # (A) thinned planted at densities and sizes the first read did not hold.
    (thinned(7, [2] * 4 + [4] * 3, 40, 3, 'd2d4'), ['gf32003'], 'dense'),
    (thinned(6, [3] * 4 + [5] * 2, 30, 3, 'd3d5'), ['p31'], 'dense'),
    (thinned(8, [2] * 6 + [4] * 2, 50, 1, 'd2d4'), ['goldilocks'], 'dense'),
    # (A) other dense mixed-degree generators: chains, column minors, and products (new family).
    (chain(6, [2] * 3 + [4] * 3, 2, 'd2d4'), ['goldilocks'], 'dense'),
    (chain(7, [2] * 4 + [4] * 3, 1, 'd2d4'), ['p31'], 'dense'),
    (chain(6, [2, 2, 3, 3, 4, 4], 1, 'd2d3d4'), ['w353'], 'dense'),
    (column_minors(6, [1] * 3 + [2] * 3 + [3], 2, '-d123'), ['p31'], 'dense'),
    (column_minors(7, [1] * 4 + [2] * 4, 1), ['gf32003'], 'dense'),
    (column_minors(6, [1] * 3 + [2] * 3, 1), ['goldilocks'], 'dense'),
    (products(6, [[1, 1]] * 3 + [[2, 2]] * 3, 1, 'd2d4'), ['p31'], 'dense'),
    (products(7, [[1, 1]] * 4 + [[1, 3]] * 3, 1, 'd2d4'), ['goldilocks'], 'dense'),
    # (B) Cyclic at primes no read of this rule has used (Goldilocks was #1076's, which opened #1249).
    (ladder('cyclic', 7), ['w353'], 'homogeneous'),
    (ladder('cyclic', 8), ['gf32003', 'w353'], 'homogeneous'),
    # (B) Cyclic's degree profile on random supports, and sparse homogeneous systems off the ladder.
    (steps(7, 12, True, 3), ['gf32003'], 'homogeneous'),
    (steps(7, 8, True, 4), ['goldilocks'], 'homogeneous'),
    (steps(6, 14, True, 5), ['p31'], 'homogeneous'),
    (homogeneous(6, [2] * 3 + [4] * 3, 12, 2, 'd2d4'), ['goldilocks'], 'homogeneous'),
    (homogeneous(7, [2] * 4 + [4] * 3, 8, 2, 'd2d4'), ['p31'], 'homogeneous'),
    (homogeneous(6, [3] * 4 + [5] * 2, 10, 2, 'd3d5'), ['w353'], 'homogeneous'),
    # (B) a family the rule never saw: ladders made homogeneous, none of their generators
    # inhomogeneous. Homogenized Reimer keeps the structure the refusal is right about.
    (homogenized('reimer', 6), ['p31'], 'homogeneous'),
    (homogenized('reimer', 5), ['w353'], 'homogeneous'),
    (homogenized('cyclic', 7), ['goldilocks'], 'homogeneous'),
    # Adverse controls: the route must not change at any worker count.
    (ladder('reimer', 6), ['p31', 'goldilocks'], 'adverse'),
    (ladder('reimer', 7), ['gf32003'], 'adverse'),
    ('sd-hairer-2', ['p31', 'p64'], 'adverse'),
    ('sd-butcher', ['p31'], 'adverse'),
    ('sd-fourbodyproblem', ['p31'], 'adverse'),
    (steps(6, 8, False, 2), ['p31'], 'adverse'),
    (steps(6, 10, False, 3), ['goldilocks'], 'adverse'),
    (thinned(7, [2] * 4 + [4] * 3, 5, 2, 'd2d4'), ['p31'], 'adverse'),
    (thinned(7, [2] * 4 + [4] * 3, 10, 3, 'd2d4'), ['p31'], 'adverse'),
    (thinned(6, [3] * 4 + [5] * 2, 15, 3, 'd3d5'), ['gf32003'], 'adverse'),
    (ladder('eco', 10), ['p31'], 'adverse'),
    (ladder('katsura', 9), ['p31'], 'adverse'),
    (ladder('noon', 7), ['goldilocks'], 'adverse'),
]
# The first read's 16 route-changing rows and the issues' development rows, re-read as a
# reproduction. They gate nothing where the candidate changes their route; where it does not
# (Cyclic at 16 workers) they are adverse controls like any other.
REPRODUCTION = ([(p, f, r) for p, f, r in HELD_OUT if r != 'adverse']
                + [(p, f, r) for p, f, r in DEVELOPMENT[:5]])


def records(rows, split):
    public = {r['id']: r for r in json.loads(PUBLIC.read_text())}
    cohorts = json.loads((ROOT / 'research/m34-gate-h/s0/cohorts.json').read_text())['assignments']
    out = []
    for problem, fields, role in rows:
        for field in fields:
            if isinstance(problem, str):
                key = f'{problem}@{field}'
                assert cohorts[key] == 'development', key
                rec = dict(public[key])
            else:
                rec = corpus.record(problem, corpus.build(problem), field)
            rec['read'] = dict(issue=1249, split=split, role=role)
            out.append(rec)
    return out


def main():
    sets = {'development': DEVELOPMENT, 'held-out': HELD_OUT, 'second': SECOND}
    if sys.argv[1] == 'list':
        for split, rows in sets.items():
            for rec in records(rows, split):
                print(split, rec['id'], rec['read']['role'])
        return
    recs = records(sets[sys.argv[1]], sys.argv[1])
    sys.stdout.write('[\n' + ',\n'.join(json.dumps(r, separators=(',', ':')) for r in recs) + '\n]\n')


if __name__ == '__main__':
    main()
