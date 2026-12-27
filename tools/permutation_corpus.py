#!/usr/bin/env python3
"""#1731: reduced-round permutation models as constrained-input constrained-output systems.

    tools/permutation_corpus.py catalog poseidon2-rf2-rp1-s0@goldilocks feistel-mimc-r6@w59 > catalog.json
    tools/permutation_corpus.py frontier        # every model, its reference attack and its source

A row is `poseidon2-rf<R_F>-rp<R_P>-s<seed>@<field>` or `feistel-mimc-r<rounds>[-s<seed>]@w59`,
written as a `corpus-instance-v1` record. The statement is the bounty's
(`tools/permutation_models.py`); the record is one polynomial model of it:

- **Variables.** The first k are the free inputs the model keeps (k = the number of constrained
  outputs). A Poseidon2 statement leaves more inputs free than that; the model fixes the others
  to `seed * j` for the j-th of them, so seed 0 is all zeros. Then one variable per S-box input
  that is not affine in the inputs, in round order. Feistel-MiMC: the left branch after each round.
  The bounty's Feistel-MiMC statement has no input left to fix, so its row takes no seed. A row
  with `-s<seed>`, from 1, sets the fixed input to `seed` in place of zero (#1854): a second
  statement of the same permutation, there so that a rung with no base-field point has a next
  seed to offer.
- **Equations.** Each auxiliary variable's definition, in the same order, then the constrained
  outputs. Every equation has the S-box degree.

**The frontier rule** (M41 plan, section 6). `FRONTIER` holds, per primitive and field, the best
published attack that was carried out, and its source. A rung at or past it is refused here: it is
"not attempted here". A primitive at a field with no entry is not admitted at all. The rule covers
the `-slice` ids of #2478 too; those rows are built by `tools/permutation_slice_corpus.py`, which
`record` here refuses with a pointer to it.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus_lineage  # noqa: E402
import permutation_models as models  # noqa: E402

REPOSITORY = 'https://github.com/mfaulk/zeebra'
PATH = 'tools/permutation_corpus.py'
ROW = re.compile(r'(?:poseidon2(?:-slice)?-rf(?P<rf>[0-9]+)-rp(?P<rp>[0-9]+)-s(?P<seed>[0-9]+)'
                 r'|feistel-mimc(?:-slice)?-r(?P<r>[0-9]+)(?:-s(?P<fseed>[1-9][0-9]*))?)')
CHARACTERISTIC = {'goldilocks': models.GOLDILOCKS, 'koalabear': models.KOALABEAR,
                  'm31': models.MERSENNE31, 'w59': models.W59}

# The best published attack that was carried out, per primitive and field. `rounds` is what a rung
# is compared against: R_F + R_P for Poseidon2 (with R_F no larger than the attacked instance's),
# and the degree exponent for Feistel-MiMC (see `refusal`). `checked` says what was read.
FRONTIER = {
    ('poseidon2', 'koalabear'): dict(
        instance='Poseidon2-31 over KoalaBear, d = 3, t = 16, R_F = 6, R_P = 4 (the "32-bit" bounty instance)',
        r_f=6, rounds=10,
        attack='CICO-2 solved with a resultant-based attack: Bak, Bariant, Boeuf, Hostettler, Jazeron, '
               '"Claiming bounties on small scale Poseidon and Poseidon2 instances using resultant-based '
               'algebraic attacks", ePrint 2026/150',
        source='https://eprint.iacr.org/2026/150',
        checked='abstract page (first three Poseidon2-31k instances solved) and the Poseidon initiative '
                'page, which gives their round numbers and lists all three as claimed; paper body not read'),
    ('poseidon2', 'm31'): dict(
        instance='Poseidon2-31 over 2^31 - 1, d = 5, t = 16, R_F = 6, R_P = 1 (the "32-bit" bounty instance)',
        r_f=6, rounds=7,
        attack='CICO-2 solved with a resultant-based attack: ePrint 2026/150, as for KoalaBear',
        source='https://eprint.iacr.org/2026/150',
        checked='abstract page (first three Poseidon2-31m instances solved) and the Poseidon initiative '
                'page; the page also lists the R_P = 4 instance as claimed, with no write-up read, so it '
                'is not used; paper body not read'),
    ('poseidon2', 'goldilocks'): dict(
        instance='Poseidon2-64 over Goldilocks, d = 7, t = 8, R_F = 6, R_P = 10 (the "32-bit" bounty instance)',
        r_f=6, rounds=16,
        attack='CICO-1 by univariate root finding with Graeffe transforms: Zhao and Ding, "Breaking '
               'Poseidon Challenges with Graeffe Transforms and Complexity Analysis by FFT Lower Bounds", '
               'ePrint 2025/950; Sanso and Vitto, ePrint 2025/937, is the same method',
        source='https://www.poseidon-initiative.info/',
        checked='the Poseidon initiative page lists R_P = 7, 8 and 10 as claimed (April and May 2025) and '
                'R_P = 13 as open; both abstract pages read, and neither names the instances it solved; '
                'paper bodies not read'),
    ('feistel-mimc', 'w59'): dict(
        instance='Feistel-MiMC over 2^64 - 59, exponent 3, 18 rounds (a root of a degree 3^17 polynomial)',
        rounds=17,
        attack='CICO by univariate root finding: Bariant, Bouvier, Leurent, Perrin, "Algebraic Attacks '
               'against Some Arithmetization-Oriented Primitives", ToSC 2022(3), 73-101',
        source='https://doi.org/10.46586/tosc.v2022.i3.73-101',
        checked='paper read: Table 1 marks r = 6, 10, 14 and 18 as implemented and r = 22 as estimated'),
}

# Asked for in #1731 and not admitted, with the reason. `refusal` reports these.
NOT_ADMITTED = {
    ('poseidon2', 'babybear'): 'no published attack on reduced-round Poseidon2 over BabyBear was found; '
                               'the bounty instances are over KoalaBear, 2^31 - 1 and Goldilocks',
    ('poseidon2', 'bn254'): 'no published attack on reduced-round Poseidon2 over BN254 was found; the '
                            '256-bit bounty instance is the original Poseidon over BLS12-381',
    ('feistel-mimc', 'babybear'): 'no published parameter set or attack at this field',
    ('feistel-mimc', 'koalabear'): 'no published parameter set or attack at this field',
    ('feistel-mimc', 'goldilocks'): 'no published parameter set or attack at this field; the bounty '
                                    'instance is over 2^64 - 59',
    ('feistel-mimc', 'bn254'): 'circomlib publishes a parameter set (exponent 5, 220 rounds), and no '
                               'published reduced-round attack at this field was found',
    ('anemoi', 'babybear'): 'the carried-out attack is at a 55-bit prime with exponent 3; none at this field',
    ('anemoi', 'koalabear'): 'the carried-out attack is at a 55-bit prime with exponent 3; none at this field',
    ('anemoi', 'goldilocks'): 'the carried-out attack is at a 55-bit prime with exponent 3; none at this field',
    ('anemoi', 'bn254'): 'the carried-out attack is at a 55-bit prime with exponent 3; none at this field',
}


def parse(name, field):
    """A row as (primitive, parameters), or a ValueError naming what is wrong with it.

    A `-slice` id names the two-variable slice of the same statement (#2478), built by
    `tools/permutation_slice_corpus.py`; its parameters carry `slice: True` and the frontier rule
    of [`refusal`](#refusal) is the same one.
    """
    m = ROW.fullmatch(name)
    if not m:
        primitive = name.split('-r')[0]
        if (primitive, field) in NOT_ADMITTED:
            return primitive, {}
        raise ValueError(f'{name}: not a permutation row')
    sliced = '-slice-' in name
    if m['r']:
        return 'feistel-mimc', dict(rounds=int(m['r']), seed=int(m['fseed']) if m['fseed'] else None,
                                    slice=sliced)
    return 'poseidon2', dict(r_f=int(m['rf']), r_p=int(m['rp']), seed=int(m['seed']), slice=sliced)


def refusal(name, field):
    """Why this row is not generated, or `None` when it is admitted below its frontier."""
    primitive, parameters = parse(name, field)
    frontier = FRONTIER.get((primitive, field))
    if frontier is None:
        reason = NOT_ADMITTED.get((primitive, field), 'no reference attack is recorded')
        return f'{primitive} at {field} is not admitted: {reason}'
    if primitive == 'feistel-mimc':
        # The bounty's reference code constrains the right output, a polynomial of degree 3^r in
        # the input. The paper's 18-round attack found a root at degree 3^17.
        past = parameters['rounds'] >= frontier['rounds']
    else:
        past = (parameters['r_f'] > frontier['r_f']
                or parameters['r_f'] + parameters['r_p'] >= frontier['rounds'])
    if past:
        return (f'{name}@{field} is at or past the best published attack ({frontier["instance"]}): '
                'not attempted here')
    return None


def statement(name, field):
    """The `permutation_models` id of the statement this row models."""
    primitive, parameters = parse(name, field)
    if primitive == 'feistel-mimc':
        suffix = '' if parameters['seed'] is None else f'-s{parameters["seed"]}'
        return f'feistel-mimc-{field}-r{parameters["rounds"]}{suffix}'
    return f'poseidon2-{field}-rf{parameters["r_f"]}-rp{parameters["r_p"]}'


def fixed_inputs(name, field):
    """The values the model gives the statement's free inputs it does not keep as variables."""
    primitive, parameters = parse(name, field)
    if primitive == 'feistel-mimc':
        return []
    shape = models.FIELDS[field]
    count = shape['t'] - 2 * len(shape['zero'])
    return [parameters['seed'] * j % shape['p'] for j in range(1, count + 1)]


def point(name, field, values):
    """A solution of the model as a point of the statement: the kept inputs, then the fixed ones."""
    kept = 1 if parse(name, field)[0] == 'feistel-mimc' else len(models.FIELDS[field]['zero'])
    return [int(v) for v in values[:kept]] + fixed_inputs(name, field)


# --- Sparse polynomials: {((variable, exponent), ...): coefficient} -----------------------------

def _constant(c, p):
    return {(): c % p} if c % p else {}


def _combine(terms, p):
    """The sum of `coefficient * polynomial` over `terms`."""
    out = {}
    for coefficient, polynomial in terms:
        for monomial, c in polynomial.items():
            out[monomial] = (out.get(monomial, 0) + coefficient * c) % p
    return {m: c for m, c in out.items() if c}


def _multiply(a, b, p):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            exponents = dict(ma)
            for variable, e in mb:
                exponents[variable] = exponents.get(variable, 0) + e
            monomial = tuple(sorted(exponents.items()))
            out[monomial] = (out.get(monomial, 0) + ca * cb) % p
    return {m: c for m, c in out.items() if c}


def _degree(polynomial):
    return max((sum(e for _, e in m) for m in polynomial), default=0)


class _System:
    """The unknowns and equations of one model, with the S-box rule both primitives share."""

    def __init__(self, p, alpha, unknowns):
        self.p, self.alpha, self.count, self.equations = p, alpha, unknowns, []

    def sbox(self, value):
        """`value ** alpha`. An affine input is expanded; any other becomes a new unknown `v` with
        the equation `v - value`, so no equation exceeds the S-box degree."""
        if _degree(value) > 1:
            variable = self.count
            self.count += 1
            self.equations.append(_combine([(1, {((variable, 1),): 1}), (-1, value)], self.p))
            return {((variable, self.alpha),): 1}
        out = {(): 1}
        for _ in range(self.alpha):
            out = _multiply(out, value, self.p)
        return out

    def require_zero(self, value):
        self.equations.append(dict(value))

    def rendered(self):
        equations = []
        for equation in self.equations:
            terms = []
            for monomial, c in sorted(equation.items()):
                exponents = [0] * self.count
                for variable, e in monomial:
                    exponents[variable] = e
                terms.append(dict(exponents=exponents, coefficient=[str(c)]))
            equations.append(terms)
        return [f'x{i + 1}' for i in range(self.count)], equations


def _poseidon2(field, r_f, r_p, seed):
    shape = models.FIELDS[field]
    p, t, zero = shape['p'], shape['t'], shape['zero']
    alpha, external, internal, constants = models.poseidon2_parameters(p, t, r_f, r_p)
    system = _System(p, alpha, len(zero))
    fixed = [seed * j % p for j in range(1, t - 2 * len(zero) + 1)]
    state = ([{((i, 1),): 1} for i in range(len(zero))] + [_constant(c, p) for c in fixed]
             + [{} for _ in zero])

    def apply(matrix, vector):
        return [_combine(list(zip(row, vector)), p) for row in matrix]

    state = apply(external, state)
    for round_constants in constants:
        if len(round_constants) == 1:
            first = system.sbox(_combine([(1, state[0]), (1, _constant(round_constants[0], p))], p))
            state = apply(internal, [first] + state[1:])
        else:
            state = apply(external, [system.sbox(_combine([(1, s), (1, _constant(c, p))], p))
                                     for s, c in zip(state, round_constants)])
    for index in zero:
        system.require_zero(state[index])
    return system, alpha


def _feistel_mimc(rounds, seed=0):
    p = models.W59
    constants = models.feistel_mimc_constants(rounds, p)
    system = _System(p, 3, 1)
    left, right = {((0, 1),): 1}, _constant(seed, p)
    for index, constant in enumerate(constants):
        if index:
            # The left branch after a round is the next unknown; round 0's is the input itself.
            variable = system.count
            system.count += 1
            system.equations.append(_combine([(1, {((variable, 1),): 1}), (-1, left)], p))
            left = {((variable, 1),): 1}
        cube = {(): 1}
        for _ in range(3):
            cube = _multiply(cube, _combine([(1, left), (1, _constant(constant, p))], p), p)
        right = _combine([(1, right), (1, cube)], p)
        if index + 1 < rounds:
            left, right = right, left
    system.require_zero(right)
    return system


def record(name, field, revision, task='T-GB'):
    """The `corpus-instance-v1` record of one admitted row. Refuses a row the frontier rule excludes."""
    reason = refusal(name, field)
    if reason:
        raise ValueError(reason)
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError(f'{revision}: not a full commit id')
    primitive, parameters = parse(name, field)
    if parameters.get('slice'):
        raise ValueError(f'{name}: a slice row is built by tools/permutation_slice_corpus.py')
    frontier, reference = FRONTIER[(primitive, field)], models.REFERENCES[primitive]
    if primitive == 'feistel-mimc':
        rounds = parameters['rounds']
        if rounds < 2:
            raise ValueError(f'{name}: at least two rounds')
        seed = parameters['seed']
        if seed is not None and seed >= models.W59:
            raise ValueError(f'{name}: the seed is not a residue below {models.W59}')
        system, alpha = _feistel_mimc(rounds, seed or 0), 3
        family_parameters = dict(rounds=rounds, alpha=3, t=2, constrained=1)
        transformations = [dict(kind='auxiliary-variables', description=(
            'one unknown per round for the left branch; the system has the bounty statement\'s '
            'solutions, Perm(X, 0) = (Y, 0), with X the first variable'))]
        if seed is not None:
            family_parameters['seed'] = seed
            transformations = [
                dict(kind='input-restriction', description=(
                    f'the bounty statement fixes the second input to zero; this row fixes it to {seed}, '
                    f'so its solutions are those of Perm(X, {seed}) = (Y, 0) and not the bounty\'s')),
                dict(kind='auxiliary-variables', description=(
                    'one unknown per round for the left branch, with X the first variable'))]
    else:
        shape = models.FIELDS[field]
        seed, rounds = parameters['seed'], parameters['r_f'] + parameters['r_p']
        system, alpha = _poseidon2(field, parameters['r_f'], parameters['r_p'], seed)
        kept = len(shape['zero'])
        family_parameters = dict(rounds=rounds, r_f=parameters['r_f'], r_p=parameters['r_p'], alpha=alpha,
                                 t=shape['t'], constrained=kept, seed=seed)
        transformations = [
            dict(kind='input-restriction', description=(
                f'the statement leaves {shape["t"] - kept} inputs free; the model keeps the first {kept} '
                f'as variables and fixes input j + {kept} to {seed} * j, so its ideal is a slice of the '
                'statement\'s solution set')),
            dict(kind='auxiliary-variables', description=(
                'one unknown per S-box input that is not affine in the kept inputs, in round order'))]
    variables, equations = system.rendered()
    value = {
        'schema': 'corpus-instance-v1',
        'id': f'{name}@{field}',
        'field': {'characteristic': str(system.p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': task,
        'equations': equations,
        'generator': {'repository': REPOSITORY, 'revision': revision, 'path': PATH,
                      'call': ['python3', PATH, 'catalog', f'{name}@{field}'], 'seed': seed,
                      'parameters': dict(family_parameters, statement=statement(name, field),
                                         frontier=frontier['instance'], frontier_source=frontier['source'])},
        'source': {'url': f'{reference["url"]}/blob/{reference["revision"]}/{reference["path"]}',
                   'revision': reference['revision'], 'license': reference['license']},
        'transformations': transformations,
        'lineage': {
            'support_id': None,
            'formulation_id': f'zb/{primitive}-cico/{name}@{field}',
            'family_id': f'zb/{primitive}-cico',
            'source_id': f'zeebra/permutation_corpus/{primitive}',
            'presentation_parent': None,
            'family_parameters': family_parameters,
        },
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def head():
    out = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True)
    return out.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description='Permutation-model corpus rows (#1731).')
    sub = parser.add_subparsers(dest='command', required=True)
    cat = sub.add_parser('catalog', help='write the rows as one corpus-instance-v1 catalog')
    cat.add_argument('rows', nargs='+', metavar='NAME@FIELD')
    cat.add_argument('--task', default='T-GB', choices=['T-GB', 'T-PT1'])
    cat.add_argument('--revision', help='the commit to record as the generator (default: HEAD)')
    sub.add_parser('frontier', help='every model with its reference attack, and the ones not admitted')
    args = parser.parse_args()
    if args.command == 'frontier':
        admitted = [dict(primitive=k[0], field=k[1], **v) for k, v in FRONTIER.items()]
        refused = [dict(primitive=k[0], field=k[1], reason=v) for k, v in NOT_ADMITTED.items()]
        json.dump(dict(admitted=admitted, not_admitted=refused), sys.stdout, indent=1)
        sys.stdout.write('\n')
        return 0
    try:
        revision = args.revision or head()
        records = [record(*row.rsplit('@', 1), revision, args.task) for row in args.rows]
    except (ValueError, TypeError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    json.dump(records, sys.stdout)
    sys.stdout.write('\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
