#!/usr/bin/env python3
"""#1431 step 1: steady states of the curated BioModels models, by their number of linear generators.

    biomodels.py RELEASE.tar.bz2 SURVEY.jsonl CATALOG.json

A steady-state system is the right-hand side of each state species' ODE, with one right-hand side per
conservation law replaced by that law at the initial amounts (the convention of
`tools/m34_public_corpus.py`'s phosphorylation networks). Parameters, compartments, fixed species and
species no reaction changes take their declared values. A model is refused, with the reason, if a rate
is not a polynomial with rational coefficients, or if it has events, rate rules or algebraic rules.
`CATALOG.json` gets the systems with at least `MIN_LINEAR` linear generators and one nonlinear one.
"""
import json
import sys
import tarfile
import xml.etree.ElementTree as ET
from fractions import Fraction
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(Path(__file__).resolve().parent))
import m34_public_corpus as m34  # noqa: E402
from survey import P31, survey  # noqa: E402

MIN_LINEAR = 5
MAX_TERMS = 20000
URL = 'https://ftp.ebi.ac.uk/pub/databases/biomodels/releases/latest/BioModels_Database-r31_pub-sbml_files.tar.bz2'


class Refused(Exception):
    pass


# A polynomial is {((name, exponent), ...) sorted by name: Fraction}.
def const(c):
    return {(): Fraction(c)} if c else {}


def add(a, b, scale=1):
    out = dict(a)
    for k, c in b.items():
        out[k] = out.get(k, 0) + scale * c
        if not out[k]:
            del out[k]
    return out


def mul(a, b):
    if len(a) * len(b) > MAX_TERMS:
        raise Refused('expansion too large')
    out = {}
    for ka, ca in a.items():
        for kb, cb in b.items():
            e = dict(ka)
            for v, n in kb:
                e[v] = e.get(v, 0) + n
            k = tuple(sorted(e.items()))
            out[k] = out.get(k, 0) + ca * cb
    return {k: c for k, c in out.items() if c}


def constant(p):
    if any(p) or len(p) > 1:
        raise Refused('not polynomial: a non-constant divisor or exponent')
    return p.get((), Fraction(0))


def divide(a, b):
    d = constant(b)
    if not d:
        raise Refused('division by zero')
    return mul(a, const(1 / d))


def power(a, n):
    n = constant(n)
    if n.denominator != 1 or (n < 0 and any(a)) or abs(n) > 40:
        raise Refused('not polynomial: exponent')
    if n < 0:
        return const(1 / constant(a) ** int(-n)) if constant(a) else divide(const(1), a)
    out = const(1)
    for _ in range(int(n)):
        out = mul(out, a)
    return out


def tag(e):
    return e.tag.split('}')[-1]


def child(e, *path):
    for name in path:
        e = next((c for c in e if tag(c) == name), None) if e is not None else None
    return e


def items(e, *path):
    found = child(e, *path)
    return [] if found is None else [c for c in found if tag(c) not in ('annotation', 'notes')]


def number(text):
    try:
        return Fraction(text.strip())
    except (ValueError, AttributeError, ZeroDivisionError):
        raise Refused('a value that is not a number') from None


def cn(e):
    kind = e.get('type', 'real')
    parts = [e.text] + [s.tail for s in e]
    if kind == 'e-notation':
        return number(parts[0]) * Fraction(10) ** int(parts[1])
    if kind == 'rational':
        return number(parts[0]) / number(parts[1])
    return number(parts[0])


class Model:
    def __init__(self, root):
        m = child(root, 'model')
        if items(m, 'listOfEvents'):
            raise Refused('events')
        self.functions = {f.get('id'): child(f, 'math', 'lambda') for f in items(m, 'listOfFunctionDefinitions')}
        self.rules, self.values, self.busy = {}, {}, set()
        for r in items(m, 'listOfRules'):
            if tag(r) != 'assignmentRule':
                raise Refused(tag(r))
            self.rules[r.get('variable')] = child(r, 'math')
        initial = {a.get('symbol'): child(a, 'math') for a in items(m, 'listOfInitialAssignments')}
        for c in items(m, 'listOfCompartments') + items(m, 'listOfParameters'):
            self.values[c.get('id')] = c.get('value') or c.get('size') or c.get('volume') or (
                '1' if tag(c) == 'compartment' else None)
        self.reactions = []
        touched = set()
        for r in items(m, 'listOfReactions'):
            change = {}
            for side, sign in (('listOfReactants', -1), ('listOfProducts', 1)):
                for s in items(r, side):
                    if child(s, 'stoichiometryMath') is not None or s.get('id') in self.rules:
                        raise Refused('variable stoichiometry')
                    n = number(s.get('stoichiometry', '1')) / number(s.get('denominator', '1'))
                    change[s.get('species')] = change.get(s.get('species'), 0) + sign * n
            self.reactions.append(({s: n for s, n in change.items() if n}, child(r, 'kineticLaw')))
            touched |= {s for s, n in change.items() if n}
        self.state, self.amount, self.start = [], {}, {}
        species = items(m, 'listOfSpecies')
        for s in species:
            name = s.get('id')
            # A symbol is an amount or a concentration; `amount[name]` is the amount per unit of the symbol.
            self.amount[name] = (None, s.get('compartment'), s.get('hasOnlySubstanceUnits') == 'true')
            fixed = s.get('boundaryCondition') == 'true' or s.get('constant') == 'true'
            if name not in self.rules and not fixed and name in touched:
                self.state.append(name)
        for s in species:
            name = s.get('id')
            self.start[name] = (s, initial.get(name))
        for name, math in initial.items():
            if name not in self.start:
                self.values.pop(name, None)
                self.rules.setdefault(name, math)

    def size(self, name):
        _, compartment, whole = self.amount[name]
        if whole:
            return Fraction(1)
        size = constant(self.symbol(compartment, {}))
        if not size:
            raise Refused('empty compartment')
        return size

    def initial(self, name):
        s, math = self.start[name]
        if math is not None:
            return constant(self.evaluate(math[0], {}, at_start=True))
        if s.get('initialConcentration') is not None:
            size = constant(self.symbol(s.get('compartment'), {}))
            return number(s.get('initialConcentration')) * (size if s.get('hasOnlySubstanceUnits') == 'true' else 1)
        if s.get('initialAmount') is None:
            raise Refused('no initial value')
        return number(s.get('initialAmount')) / self.size(name)

    def symbol(self, name, local, at_start=False):
        if name in local:
            return local[name]
        if name in self.busy:
            raise Refused('circular rule')
        if name in self.state and not at_start:
            return {((name, 1),): Fraction(1)}
        self.busy.add(name)
        try:
            if name in self.rules:
                return self.evaluate(self.rules[name][0], {}, at_start)
            if name in self.start:
                return const(self.initial(name))
            if self.values.get(name) is None:
                raise Refused('an undefined symbol or a parameter without a value')
            return const(number(self.values[name]))
        finally:
            self.busy.discard(name)

    def evaluate(self, e, local, at_start=False):
        kind = tag(e)
        if kind == 'cn':
            return const(cn(e))
        if kind == 'ci':
            return self.symbol(e.text.strip(), local, at_start)
        if kind == 'semantics':
            return self.evaluate(e[0], local, at_start)
        if kind != 'apply':
            raise Refused(f'not polynomial: {kind}')
        op = e[0]
        args = [self.evaluate(a, local, at_start) for a in e[1:] if tag(a) not in ('degree', 'logbase')]
        name = tag(op)
        if name == 'ci':
            f = self.functions.get(op.text.strip())
            if f is None:
                raise Refused('an undefined function')
            bound = [b[0].text.strip() for b in f if tag(b) == 'bvar']
            return self.evaluate(f[-1], dict(zip(bound, args)), at_start)
        if name in ('plus', 'times'):
            out = const(0 if name == 'plus' else 1)
            for a in args:
                out = add(out, a) if name == 'plus' else mul(out, a)
            return out
        if name == 'minus':
            return add(args[0], args[1], -1) if len(args) == 2 else mul(const(-1), args[0])
        if name == 'divide':
            return divide(*args)
        if name == 'power':
            return power(*args)
        raise Refused(f'not polynomial: {name}')

    def system(self):
        if not self.state:
            raise Refused('no state species')
        rhs = {s: {} for s in self.state}
        for change, law in self.reactions:
            if not any(s in rhs for s in change):
                continue
            if law is None or child(law, 'math') is None:
                raise Refused('a reaction without a rate')
            local = {p.get('id'): const(number(p.get('value')))
                     for p in items(law, 'listOfParameters') + items(law, 'listOfLocalParameters')}
            rate = self.evaluate(child(law, 'math')[0], local)
            for s, n in change.items():
                if s in rhs:
                    rhs[s] = add(rhs[s], rate, n)
        laws = conservation([[c.get(s, Fraction(0)) for c, _ in self.reactions] for s in self.state])
        texts, dependent = [], {pivot for pivot, _ in laws}
        for i, s in enumerate(self.state):
            if i not in dependent and rhs[s]:
                texts.append(rhs[s])
        for _, weights in laws:
            law = {}
            for s, w in zip(self.state, weights):
                if w:
                    w *= self.size(s)
                    law = add(law, {((s, 1),): w})
                    law = add(law, const(-w * self.initial(s)))
            texts.append(law)
        return self.state, [integer(p, self.state) for p in texts], len(laws)


def conservation(matrix):
    """The left kernel of the species-by-reaction matrix, reduced so each vector owns its last species."""
    n = len(matrix)
    rows = [list(row) + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(matrix)]
    width, rank = len(matrix[0]), 0
    for c in range(width):
        k = next((r for r in range(rank, n) if rows[r][c]), None)
        if k is None:
            continue
        rows[rank], rows[k] = rows[k], rows[rank]
        for r in range(rank + 1, n):
            if rows[r][c]:
                f = rows[r][c] / rows[rank][c]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rank])]
        rank += 1
    kernel = [row[width:] for row in rows[rank:]]
    laws, done = [], 0
    for c in reversed(range(n)):
        k = next((r for r in range(done, len(kernel)) if kernel[r][c]), None)
        if k is None:
            continue
        kernel[done], kernel[k] = kernel[k], kernel[done]
        kernel[done] = [a / kernel[done][c] for a in kernel[done]]
        for r in range(len(kernel)):
            if r != done and kernel[r][c]:
                f = kernel[r][c]
                kernel[r] = [a - f * b for a, b in zip(kernel[r], kernel[done])]
        laws.append(c)
        done += 1
    return list(zip(laws, kernel))


def integer(p, variables):
    """{exponent vector: int}, scaled by the lcm of the denominators."""
    scale = lcm(*(c.denominator for c in p.values())) if p else 1
    if scale % P31 == 0:
        raise Refused('the prime divides a denominator')
    at = {v: i for i, v in enumerate(variables)}
    out = {}
    for k, c in p.items():
        e = [0] * len(variables)
        for v, n in k:
            e[at[v]] = n
        out[tuple(e)] = int(c * scale)
    return out


def main():
    release, survey_path, catalog_path = map(Path, sys.argv[1:])
    lines, records = [], []
    sha = m34.hashlib.sha256(release.read_bytes()).hexdigest()
    with tarfile.open(release) as tar:
        for member in tar:
            stem = Path(member.name).stem
            if not member.isfile() or not stem.startswith('BIOMD') or not member.name.endswith('.xml'):
                continue
            try:
                variables, polynomials, laws = Model(ET.fromstring(tar.extractfile(member).read())).system()
            except (Refused, ET.ParseError, RecursionError) as error:
                lines.append({'system': stem, 'refused': str(error)[:80]})
                continue
            row = {'system': stem, **survey(variables, polynomials), 'conservation_laws': laws}
            lines.append(row)
            if row['linear'] < MIN_LINEAR or row['degree'] < 2:
                continue
            entry = {'variables': variables, 'equations': [m34.format_polynomial(p, variables) for p in polynomials],
                     'license': 'CC0-1.0', 'revision': f'r31, sha256 {sha}', 'url': URL}
            problem = {'id': stem, 'formulation_id': f'biomodels/{stem}', 'source_id': f'biomodels/{stem}',
                       'family_id': f'biomodels/{stem.lower()}', 'family_parameters': {'n': len(variables)}}
            records.append(m34.reduce_record(problem, entry, 'p31', P31))
    lines.sort(key=lambda r: r['system'])
    records.sort(key=lambda r: r['id'])
    survey_path.write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in lines))
    catalog_path.write_text(m34.dump_catalog(records))
    refused = sum('refused' in r for r in lines)
    print(f'{len(lines)} models, {refused} refused, {len(records)} with {MIN_LINEAR} or more linear generators')


if __name__ == '__main__':
    main()
