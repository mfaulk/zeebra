#!/usr/bin/env python3
"""#2478: the admitted permutation models as the two-variable slice the bivariate route takes.

    tools/permutation_slice_corpus.py catalog poseidon2-slice-rf2-rp2-s0@koalabear > catalog.json
    tools/permutation_slice_corpus.py degrees --row poseidon2-slice-rf2-rp3-s0@m31
    tools/permutation_slice_corpus.py verify --row feistel-mimc-slice-r3@w59 --point X,Y

A slice row is `poseidon2-slice-rf<R_F>-rp<R_P>-s<seed>@<field>` or
`feistel-mimc-slice-r<rounds>[-s<seed>]@w59`. It names the same statement as the row without
`-slice` (`tools/permutation_models.py`), reduced to the two-variable form the bivariate resultant
route takes: two polynomials in two variables whose common base-field roots are the statement's
solutions with the named inputs fixed.

## The slice, per statement

- **CICO-2** (Poseidon2 at KoalaBear and 2^31 − 1): the surviving unknowns are the two kept
  inputs `x1`, `x2`; the other free inputs are fixed to `seed * j` exactly as the model fixes
  them; the pair is the two constrained output words, evaluated symbolically. Each polynomial is
  dense of total degree `alpha^(R_F + R_P)` in both variables.
- **CICO-1** (Poseidon2 at Goldilocks, Feistel-MiMC): one constrained output, so a slice that
  kept two inputs would be one equation in two unknowns, a curve. The surviving unknowns are the
  free input `x1` and the first free output `y1`; the pair is the constrained output word `f(x1)`
  and the reconstruction equation `y1 - out1(x1)`. The reference attacks these statements carry
  are univariate root finding, which is this pair with `y1` eliminated: the direction whose
  resultant is `f` itself. `sylvester_setup` in `src/grobner/resultant.rs` refuses a polynomial
  of degree zero in the eliminated variable, so the shipped route eliminates `x1` instead and
  roots the output-side eliminant.

## The reduction's contract (#1929)

Point-preserving with reconstruction. Every auxiliary S-box variable of the model system is
defined by an equation `v - g(earlier) = 0` and every fixed input by `x_i - c_i = 0`;
substituting `v = g(...)` and `x_i = c_i` is an exact ring isomorphism, so the slice ideal is the
elimination ideal of the CICO system in the surviving variables, and each slice point lifts to
exactly one statement point. For CICO-1 the `y1` coordinate is the reconstructed output, and the
reconstruction equation makes the slice ideal isomorphic to the elimination ideal in `x1`. It is
not ideal-preserving: the ring, the generators and the order's meaning all change.

## The verifier

`verify --row NAME@FIELD --point X,Y` checks that both slice polynomials vanish and lifts the
input coordinate(s) to the statement, which the independent permutation code of
`tools/permutation_models.py` accepts or rejects; exit 0, 1 or 2. A mutation check (M41 package K,
#1731): the committed slice points in `tools/test/fixtures/permutation-slice-points.json` are
accepted, and each one with any single coordinate moved is rejected.

## The build budget

The substitution trades the S-box variables back for degree, and the pair is dense. A row whose
polynomials would hold more than `TERM_BUDGET` terms each is refused as *not built here*, with
its degree recorded; the manifest admits the rungs this generator builds and
`docs/research/crypto-corpus-families.md` §8 records the degrees of the admitted rungs and the
rungs not built. The frontier rule of `tools/permutation_corpus.py` applies to the slice ids
unchanged: a rung at or past the best published attack is refused before the build is considered.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus_lineage  # noqa: E402
import permutation_corpus as corpus  # noqa: E402
import permutation_models as models  # noqa: E402

REPOSITORY = corpus.REPOSITORY
PATH = 'tools/permutation_slice_corpus.py'

# Terms per slice polynomial. The pair is dense of degree alpha^rounds: (d+1)(d+2)/2 terms for a
# CICO-2 polynomial, d+1 for a CICO-1 one. 65 536 admits every rung below alpha^rounds = 3^6 and
# the univariate ladder to 3^10, and keeps one record a few megabytes.
TERM_BUDGET = 65_536


# --- The slice: which inputs are fixed, which unknowns survive --------------------------------

def parse(name, field):
    """A slice row as (primitive, parameters); a ValueError for anything else."""
    primitive, parameters = corpus.parse(name, field)
    if not parameters.get('slice'):
        raise ValueError(f'{name}@{field}: not a slice row id')
    return primitive, parameters


def slice_spec(name, field, survivors=None):
    """The slice of the statement: the surviving unknowns, the fixed inputs and the constrained
    outputs. The fixed values are the model's: the j-th fixed input, in index order, gets
    `seed * j`, and the statement's own zero inputs stay zero.

    `survivors` is the slice's choice of unknowns: `(i, j)`, two 0-based indices into the
    statement's free inputs, for CICO-2, or `(input, output)`, a free-input index and a
    free-output index, for CICO-1. It defaults to the canonical slice: the first two kept inputs,
    and for CICO-1 the first free output.
    """
    primitive, parameters = parse(name, field)
    if primitive == 'poseidon2':
        shape = models.FIELDS[field]
        p, zero = shape['p'], shape['zero']
        free = list(range(shape['t'] - len(zero)))
        values = corpus.fixed_inputs(name, field)
        if len(zero) == 2:
            kept = list(survivors if survivors is not None else (0, 1))
            if len(set(kept)) != 2 or any(i not in free for i in kept):
                raise ValueError(f'{name}@{field}: the survivors are two distinct free input indices')
            fixed = [(i, values.pop(0)) for i in free if i not in kept]
            return dict(kind='cico-2', variables=['x1', 'x2'], constrained=list(zero),
                        kept=tuple(kept), fixed=fixed)
        kept = [survivors[0] if survivors is not None else 0]
        output = survivors[1] if survivors is not None else 0
        if kept[0] not in free or output not in range(shape['t'] - len(zero)):
            raise ValueError(f'{name}@{field}: the survivors are a free input index and a free output index')
        fixed = [(i, values.pop(0)) for i in free if i not in kept]
        return dict(kind='cico-1', variables=['x1', 'y1'], constrained=list(zero),
                    free_output=output, kept=tuple(kept), fixed=fixed)
    if survivors not in (None, (0, 0)):
        raise ValueError(f'{name}@{field}: the statement has one free input and one free output')
    return dict(kind='cico-1', variables=['x1', 'y1'], constrained=[1], free_output=0,
                kept=(0,), fixed=[])


def build_refusal(name, field):
    """Why the dense pair is not built here, or `None`. The frontier rule runs first (#2478:
    `permutation_corpus.refusal` must refuse a slice id at or past the reference)."""
    primitive, parameters = parse(name, field)
    if primitive == 'feistel-mimc':
        degree = 3 ** parameters['rounds']
        terms = degree + 1
    else:
        shape = models.FIELDS[field]
        alpha = models.sbox_exponent(shape['p'])
        degree = alpha ** (parameters['r_f'] + parameters['r_p'])
        terms = (degree + 1) * (degree + 2) // 2 if len(shape['zero']) == 2 else degree + 1
    if terms > TERM_BUDGET:
        return (f'{name}@{field} is not built here: the substitution trades the auxiliary '
                f'variables for degree, the slice pair is dense of degree {degree}, and each '
                f'polynomial would hold about {terms} terms, past this generator\'s '
                f'{TERM_BUDGET}-term budget (the degrees are recorded in '
                f'crypto-corpus-families.md §8)')
    return None


def refusal(name, field):
    """The frontier rule, then the build budget; `None` when the row is admitted and built."""
    frontier = corpus.refusal(name, field)
    if frontier:
        return frontier
    return build_refusal(name, field)


# --- Sparse polynomials over two variables, {(x1 exponent, x2 exponent): coefficient} ----------

def _constant(c, p):
    return {(0, 0): c % p} if c % p else {}


def _combine(terms, p):
    """The sum of `coefficient * polynomial` over `terms`."""
    out = {}
    for coefficient, polynomial in terms:
        for monomial, c in polynomial.items():
            out[monomial] = (out.get(monomial, 0) + coefficient * c) % p
    return {m: c for m, c in out.items() if c}


def _add(a, b, p):
    out = dict(a)
    for monomial, c in b.items():
        value = (out.get(monomial, 0) + c) % p
        if value:
            out[monomial] = value
        else:
            out.pop(monomial, None)
    return out


def _multiply(a, b, p):
    out = {}
    get = out.get
    for (a1, a2), ca in a.items():
        for (b1, b2), cb in b.items():
            key = (a1 + b1, a2 + b2)
            out[key] = (get(key, 0) + ca * cb) % p
    return {m: c for m, c in out.items() if c}


def _power(a, exponent, p):
    result = {(0, 0): 1}
    base = a
    while exponent:
        if exponent & 1:
            result = _multiply(result, base, p)
        exponent >>= 1
        if exponent:
            base = _multiply(base, base, p)
    return result


def _apply(matrix, state, p):
    return [_combine(zip(row, state), p) for row in matrix]


def _degrees(polynomial):
    """([degree in x1, degree in x2], total degree, terms) of one polynomial."""
    per = [max((m[i] for m in polynomial), default=0) for i in (0, 1)]
    return per, max((m[0] + m[1] for m in polynomial), default=0), len(polynomial)


# --- The symbolic evaluation: the pair, from the parameters both tools share -------------------

def polynomials(name, field, survivors=None):
    """The two slice polynomials `(f, g)`: the constrained output words first, then the
    reconstruction equation, as sparse maps over `(x1, x2)` — for CICO-1 `g` carries `y1` as the
    second variable and `f` never uses it. `survivors` chooses the unknowns as [`slice_spec`].
    Raises on a refused row."""
    reason = refusal(name, field)
    if reason:
        raise ValueError(reason)
    primitive, parameters = parse(name, field)
    spec = slice_spec(name, field, survivors)
    if primitive == 'feistel-mimc':
        return _feistel_mimc_pair(parameters['rounds'], parameters['seed'] or 0)
    shape = models.FIELDS[field]
    return _poseidon2_pair(shape['p'], shape['t'], shape['zero'], parameters['r_f'],
                           parameters['r_p'], parameters['seed'], spec)


def _poseidon2_pair(p, t, zero, r_f, r_p, seed, spec):
    """The slice pair. The statement's state is [free inputs..., statement zeros...]; the
    permutation is `permutation_models.poseidon2`, applied symbolically with the surviving inputs
    as variables and the rest fixed to the model's values. CICO-2: the two constrained words.
    CICO-1: the constrained word, and `y1 - out_k(x1)` for the chosen free output k."""
    alpha, external, internal, constants = models.poseidon2_parameters(p, t, r_f, r_p)
    fixed = dict(spec['fixed'])
    kept = spec['kept']
    variables = [{(1, 0): 1}, {(0, 1): 1}] if spec['kind'] == 'cico-2' else [{(1, 0): 1}]
    state = []
    for index in range(t - len(zero)):
        if index in kept:
            state.append(variables[kept.index(index)])
        else:
            state.append(_constant(fixed[index], p))
    state += [{} for _ in zero]
    state = _apply(external, state, p)
    for round_constants in constants:
        if len(round_constants) == 1:
            state[0] = _power(_add(state[0], _constant(round_constants[0], p), p), alpha, p)
            state = _apply(internal, state, p)
        else:
            state = _apply(external, [_power(_add(s, _constant(c, p), p), alpha, p)
                                      for s, c in zip(state, round_constants)], p)
    words = [dict(state[i]) for i in zero]
    if spec['kind'] == 'cico-2':
        return words[0], words[1]
    out = state[spec['free_output']]
    return words[0], _add({(0, 1): 1}, {m: (-c) % p for m, c in out.items()}, p)


def _feistel_mimc_pair(rounds, seed):
    """The constrained right output `f(x1)`, and `y1 - left(x1)` for the free left output."""
    p = models.W59
    constants = models.feistel_mimc_constants(rounds, p)
    left, right = {(1, 0): 1}, _constant(seed, p)
    for index, constant in enumerate(constants):
        right = _add(right, _power(_add(left, _constant(constant, p), p), 3, p), p)
        if index + 1 < rounds:
            left, right = right, left
    return right, _add({(0, 1): 1}, {m: (-c) % p for m, c in left.items()}, p)


def evaluate(polynomial, point, p):
    """The polynomial at `(x1, x2)`, as a residue."""
    total = 0
    for (e1, e2), c in polynomial.items():
        term = c
        if e1:
            term = term * pow(point[0], e1, p) % p
        if e2:
            term = term * pow(point[1], e2, p) % p
        total += term
    return total % p


# --- The record -------------------------------------------------------------------------------

def record(name, field, revision, task='T-GB'):
    """The `corpus-instance-v1` record of one slice row: two variables, the two polynomials.
    Refuses a row the frontier rule excludes or the build budget does not admit."""
    reason = refusal(name, field)
    if reason:
        raise ValueError(reason)
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError(f'{revision}: not a full commit id')
    primitive, parameters = parse(name, field)
    spec = slice_spec(name, field)
    if primitive == 'feistel-mimc':
        p, frontier, reference = models.W59, corpus.FRONTIER[('feistel-mimc', 'w59')], models.REFERENCES['feistel-mimc']
        rounds = parameters['rounds']
        if rounds < 2:
            raise ValueError(f'{name}: at least two rounds')
        seed = parameters['seed']
        if seed is not None and seed >= models.W59:
            raise ValueError(f'{name}: the seed is not a residue below {models.W59}')
        family_parameters = dict(rounds=rounds, alpha=3, t=2, constrained=1)
        if seed is not None:
            family_parameters['seed'] = seed
    else:
        shape = models.FIELDS[field]
        p = shape['p']
        frontier = corpus.FRONTIER[('poseidon2', field)]
        reference = models.REFERENCES['poseidon2']
        family_parameters = dict(rounds=parameters['r_f'] + parameters['r_p'],
                                 r_f=parameters['r_f'], r_p=parameters['r_p'],
                                 alpha=models.sbox_exponent(p), t=shape['t'],
                                 constrained=len(shape['zero']), seed=parameters['seed'])
    f, g = polynomials(name, field)
    family_parameters['slice'] = dict(
        variables=spec['variables'], kept=list(spec['kept']),
        fixed={str(i): v for i, v in spec['fixed']},
        constrained=spec['constrained'], free_output=spec.get('free_output'))
    variables = spec['variables']
    equations = [_render(f, 2), _render(g, 2)]
    kept_inputs = 2 if spec['kind'] == 'cico-2' else 1
    if primitive == 'feistel-mimc':
        restriction = (f'the statement fixes the second input to the seed ({parameters["seed"]} for '
                       f'a seeded row, zero for the bounty row); the slice keeps `x1` as the '
                       f'surviving input')
    else:
        shape = models.FIELDS[field]
        restriction = (f'the statement leaves {shape["t"] - len(shape["zero"])} inputs free; the '
                       f'slice keeps {kept_inputs} as the surviving input'
                       f'{"s" if kept_inputs == 2 else ""} and fixes {len(spec["fixed"])} to the '
                       f'model\'s `seed * j` values')
    transformations = [
        dict(kind='input-restriction', description=restriction),
        dict(kind='substitution', description=(
            'every S-box output is evaluated symbolically; the auxiliary variables of the S-box '
            'model are substituted away by their definitions, an exact substitution, so the slice '
            'ideal is the elimination ideal in the surviving variables (#1929: point-preserving '
            'with reconstruction)')),
    ]
    if spec['kind'] == 'cico-1':
        transformations.append(dict(kind='output-parameterisation', description=(
            'one constrained output leaves a two-input slice as a curve, so the first free output '
            'is the second unknown with the reconstruction equation y1 - out1(x1) (#1929: the '
            'reconstruction step)')))
    value = {
        'schema': 'corpus-instance-v1',
        'id': f'{name}@{field}',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': task,
        'equations': equations,
        'generator': {'repository': REPOSITORY, 'revision': revision, 'path': PATH,
                      'call': ['python3', PATH, 'catalog', f'{name}@{field}'],
                      'seed': parameters['seed'],
                      'parameters': dict(family_parameters, statement=corpus.statement(name, field),
                                         frontier=frontier['instance'],
                                         frontier_source=frontier['source'])},
        'source': {'url': f'{reference["url"]}/blob/{reference["revision"]}/{reference["path"]}',
                   'revision': reference['revision'], 'license': reference['license']},
        'transformations': transformations,
        'lineage': {
            'support_id': None,
            'formulation_id': f'zb/{primitive}-cico-slice/{name}@{field}',
            'family_id': f'zb/{primitive}-cico-slice',
            'source_id': f'zeebra/permutation_slice_corpus/{primitive}',
            'presentation_parent': None,
            'family_parameters': family_parameters,
        },
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def _render(polynomial, count):
    terms = []
    for monomial, c in sorted(polynomial.items()):
        exponents = [0] * count
        exponents[0], exponents[1] = monomial
        terms.append(dict(exponents=exponents, coefficient=[str(c)]))
    return terms


def accepts(name, field, point):
    """(ok, note) for a candidate point of the slice: both polynomials must vanish, and the
    lifted input coordinates must solve the statement, checked by the independent permutation."""
    primitive, _ = parse(name, field)
    p = models.W59 if primitive == 'feistel-mimc' else models.FIELDS[field]['p']
    if any(type(x) is not int or not 0 <= x < p for x in point):
        raise ValueError(f'{name}@{field}: a coordinate is not a residue below {p}')
    f, g = polynomials(name, field)
    if evaluate(f, point, p) or evaluate(g, point, p):
        return False, 'the slice polynomials do not both vanish'
    kept = 1 if slice_spec(name, field)['kind'] == 'cico-1' else 2
    statement = corpus.statement(name, field)
    lifted = corpus.point(name, field, [int(x) for x in point[:kept]])
    if not models.accepts(statement, lifted):
        return False, 'the lift is not a solution of the statement'
    return True, 'accepted'


def main():
    parser = argparse.ArgumentParser(description='Permutation-model slice rows (#2478).')
    sub = parser.add_subparsers(dest='command', required=True)
    cat = sub.add_parser('catalog', help='write the rows as one corpus-instance-v1 catalog')
    cat.add_argument('rows', nargs='+', metavar='NAME@FIELD')
    cat.add_argument('--task', default='T-GB', choices=['T-GB', 'T-PT1'])
    cat.add_argument('--revision', help='the commit to record as the generator (default: HEAD)')
    degrees = sub.add_parser('degrees', help='the degree of each polynomial in each variable')
    degrees.add_argument('--row', required=True, metavar='NAME@FIELD')
    verify = sub.add_parser('verify', help='check a candidate point against the slice and the statement')
    verify.add_argument('--row', required=True, metavar='NAME@FIELD')
    verify.add_argument('--point', required=True, help='x1,x2 (or x1,y1), decimal, comma-separated')
    args = parser.parse_args()
    name, field = args.row.rsplit('@', 1) if hasattr(args, 'row') else (None, None)
    try:
        if args.command == 'degrees':
            spec = slice_spec(name, field)
            f, g = polynomials(name, field)
            out = {}
            for label, polynomial in [('f', f), ('g', g)]:
                per, total, terms = _degrees(polynomial)
                out[label] = dict(degree_in=dict(zip(spec['variables'], per)), total=total,
                                  terms=terms)
            json.dump(out, sys.stdout, indent=1)
            sys.stdout.write('\n')
            return 0
        if args.command == 'verify':
            try:
                point = [int(x) for x in args.point.split(',')]
            except ValueError:
                print(f'error: {args.point}: not decimal integers', file=sys.stderr)
                return 2
            ok, note = accepts(name, field, point)
            print(note)
            return 0 if ok else 1
        revision = args.revision or subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True,
                                                   text=True, check=True).stdout.strip()
        records = [record(*row.rsplit('@', 1), revision, args.task) for row in args.rows]
    except (ValueError, TypeError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    json.dump(records, sys.stdout)
    sys.stdout.write('\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
