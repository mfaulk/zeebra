#!/usr/bin/env python3
"""#2010: the frozen fields, order, families and seeds, and the held-out fixtures they generate.

    fixtures.py write DIR            # one <cell>.sys file a cell, from manifest.json
    fixtures.py check DIR            # regenerate and compare every file with its digest; rc 0/1/2
    fixtures.py freeze               # rewrite manifest.json's digests (only when the ladder changes)

manifest.json is the frozen part. It fixes the admitted moduli (#2006's three, each tied to a crate
type), one prime-field control, the variable order, the two families with #2006's construction,
the rungs, and the seeds. #2006's development rows used seed 2006 through Rust's StdRng; these
fixtures are held out from them by seed and by generator: every coefficient here comes from a
SHA-256 counter stream keyed by `2010/<row>/<field>`, so the bench host regenerates the same bytes
in any language or library version, and `check` proves it did.

Families (#2006's, generic random coefficients, no cryptographic structure):
  mq        planted dense MQ, n variables, m = 2n equations: every monomial of degree <= 2 with a
            uniformly random nonzero coefficient, and the constant set so a random point with
            nonzero coordinates is a root
  bilinear  planted bilinear, k + k variables, m = 2k + 2 equations: every product of one of the
            first k variables with one of the last k, every linear term, then the planted constant

A .sys file is line-based, so the Rust arm needs no JSON reader:
  row <name>
  field <label> <characteristic> <degree> <defining polynomial or ->
  variables x1 ... xn
  point a1 ... an
  g <generator>            (one line a generator, coefficients as the instance text writes them:
                            the decimal of the bit pattern over GF(2^k), 0..p-1 over GF(p))
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / 'manifest.json'


# --- fields ---------------------------------------------------------------------------------------

class Field:
    """GF(p) or GF(2^k) modulo `modulus` (a bit pattern), elements as integers."""

    def __init__(self, spec):
        self.label = spec['label']
        self.characteristic = spec['characteristic']
        self.degree = spec['degree']
        self.modulus = int(spec['modulus_bits'], 16) if spec.get('modulus_bits') else None
        self.defining_polynomial = spec.get('defining_polynomial')
        self.order = self.characteristic ** self.degree

    def add(self, a, b):
        return a ^ b if self.modulus else (a + b) % self.characteristic

    def neg(self, a):
        return a if self.modulus else (-a) % self.characteristic

    def mul(self, a, b):
        if not self.modulus:
            return a * b % self.characteristic
        product = 0
        while b:
            if b & 1:
                product ^= a
            b >>= 1
            a <<= 1
            if a >> self.degree:
                a ^= self.modulus
        return product

    def pow(self, a, e):
        result = 1
        while e:
            if e & 1:
                result = self.mul(result, a)
            a = self.mul(a, a)
            e >>= 1
        return result


def bits_of(text):
    """The bit pattern of a defining polynomial written in t, e.g. 't^4+t+1' -> 0x13."""
    bits = 0
    for term in text.replace(' ', '').split('+'):
        if term == '1':
            bits |= 1
        elif term == 't':
            bits |= 2
        elif term.startswith('t^'):
            bits |= 1 << int(term[2:])
        else:
            raise ValueError(f'unreadable term {term!r} in {text!r}')
    return bits


def irreducible(bits, degree):
    """Whether a degree-k polynomial over GF(2) is irreducible (trial division by every lower
    polynomial; k <= 8 here)."""
    if bits >> degree != 1:
        return False
    for divisor in range(2, 1 << (degree // 2 + 1)):
        remainder = bits
        dlen = divisor.bit_length()
        while remainder.bit_length() >= dlen:
            remainder ^= divisor << (remainder.bit_length() - dlen)
        if remainder == 0:
            return False
    return True


# --- the seeded stream ----------------------------------------------------------------------------

class Stream:
    """Uniform integers from SHA-256 in counter mode, keyed by a string."""

    def __init__(self, key):
        self.key = key.encode()
        self.counter = 0

    def u64(self):
        block = hashlib.sha256(self.key + b'/' + str(self.counter).encode()).digest()
        self.counter += 1
        return int.from_bytes(block[:8], 'little')

    def below(self, bound):
        limit = (1 << 64) - (1 << 64) % bound
        while True:
            x = self.u64()
            if x < limit:
                return x % bound


def element(stream, field, nonzero):
    low = 1 if nonzero else 0
    return low + stream.below(field.order - low)


# --- the families ---------------------------------------------------------------------------------

def row_name(family, size):
    if family == 'mq':
        return f'mq-n{size}-m{2 * size}'
    return f'bilinear-{size}x{size}-m{2 * size + 2}'


def shape(family, size):
    """(variables, equations, the quadratic pairs (i, j) with i <= j, as 0-based indices)."""
    if family == 'mq':
        n = size
        return n, 2 * n, [(i, j) for i in range(n) for j in range(i, n)]
    k = size
    return 2 * k, 2 * k + 2, [(i, j) for i in range(k) for j in range(k, 2 * k)]


def monomial_text(exponents):
    factors = []
    for index, e in enumerate(exponents):
        if e == 1:
            factors.append(f'x{index + 1}')
        elif e > 1:
            factors.append(f'x{index + 1}^{e}')
    return '*'.join(factors)


def generate(family, size, field, seed):
    """(variables, point, generators as {exponent tuple: coefficient}) for one cell."""
    n, m, pairs = shape(family, size)
    stream = Stream(f'{seed}/{row_name(family, size)}/{field.label}')
    point = [element(stream, field, True) for _ in range(n)]
    monomials = []
    for i, j in pairs:
        e = [0] * n
        e[i] += 1
        e[j] += 1
        monomials.append(tuple(e))
    for i in range(n):
        e = [0] * n
        e[i] = 1
        monomials.append(tuple(e))
    generators = []
    for _ in range(m):
        terms = {mono: element(stream, field, True) for mono in monomials}
        value = 0
        for mono, c in terms.items():
            value = field.add(value, field.mul(c, evaluate_monomial(field, mono, point)))
        constant = field.neg(value)
        if constant:
            terms[tuple([0] * n)] = constant
        generators.append(terms)
    return n, point, generators


def evaluate_monomial(field, exponents, point):
    value = 1
    for e, a in zip(exponents, point):
        if e:
            value = field.mul(value, field.pow(a, e))
    return value


def evaluate(field, terms, point):
    value = 0
    for mono, c in terms.items():
        value = field.add(value, field.mul(c, evaluate_monomial(field, mono, point)))
    return value


def polynomial_text(terms):
    def key(item):
        mono = item[0]
        return (-sum(mono), [-e for e in mono])
    parts = []
    for mono, c in sorted(terms.items(), key=key):
        text = monomial_text(mono)
        parts.append(f'{c}*{text}' if text else str(c))
    return ' + '.join(parts) if parts else '0'


def fixture_text(cell, field, n, point, generators):
    spec = field.defining_polynomial or '-'
    lines = [
        f'row {cell["row"]}',
        f'field {field.label} {field.characteristic} {field.degree} {spec}',
        'variables ' + ' '.join(f'x{i + 1}' for i in range(n)),
        'point ' + ' '.join(str(a) for a in point),
    ]
    lines += [f'g {polynomial_text(g)}' for g in generators]
    return '\n'.join(lines) + '\n'


# --- the manifest ---------------------------------------------------------------------------------

def load_manifest(path=MANIFEST):
    return json.loads(Path(path).read_text())


def fields_of(manifest):
    return {spec['label']: Field(spec) for spec in manifest['fields']}


def cells(manifest):
    """Every (family, size, field label) the ladder names, in run order: family, field, size."""
    out = []
    for family in manifest['families']:
        for label in manifest['field_order']:
            for size in family['sizes']:
                out.append({'family': family['name'], 'size': size, 'field': label,
                            'row': row_name(family['name'], size),
                            'cell': f'{row_name(family["name"], size)}@{label}'})
    return out


def render(manifest, cell):
    field = fields_of(manifest)[cell['field']]
    n, point, generators = generate(cell['family'], cell['size'], field, manifest['seeds']['held_out'])
    for g in generators:
        if evaluate(field, g, point):
            raise AssertionError(f'{cell["cell"]}: the planted point is not a root')
    return fixture_text(cell, field, n, point, generators)


def check_fields(manifest):
    """Each extension's modulus is irreducible, matches its written polynomial, and #2006's list."""
    problems = []
    admitted = {int(x, 16) for x in manifest['admitted_moduli_bits']}
    for spec in manifest['fields']:
        if spec['degree'] == 1:
            continue
        bits = int(spec['modulus_bits'], 16)
        if bits_of(spec['defining_polynomial']) != bits:
            problems.append(f'{spec["label"]}: {spec["defining_polynomial"]} is not {spec["modulus_bits"]}')
        if not irreducible(bits, spec['degree']):
            problems.append(f'{spec["label"]}: modulus is reducible')
        if bits not in admitted:
            problems.append(f'{spec["label"]}: modulus is not one #2006 admitted')
    return problems


def sha256_text(text):
    return hashlib.sha256(text.encode()).hexdigest()


def write(manifest, directory):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    for cell in cells(manifest):
        (directory / f'{cell["cell"]}.sys').write_text(render(manifest, cell))


def check(manifest, directory):
    """Problems found: field checks, then every cell regenerated and compared with its frozen
    digest and with the file in `directory`."""
    problems = check_fields(manifest)
    frozen = manifest['digests']
    for cell in cells(manifest):
        text = render(manifest, cell)
        digest = sha256_text(text)
        if frozen.get(cell['cell']) != digest:
            problems.append(f'{cell["cell"]}: regenerated digest {digest[:12]} is not the frozen one')
        path = Path(directory) / f'{cell["cell"]}.sys'
        if not path.is_file() or sha256_text(path.read_text()) != frozen.get(cell['cell']):
            problems.append(f'{cell["cell"]}: {path} is missing or differs from the manifest')
    extra = set(frozen) - {c['cell'] for c in cells(manifest)}
    problems += [f'{name}: frozen digest names no cell' for name in sorted(extra)]
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    for name in ('write', 'check'):
        sub.add_parser(name).add_argument('directory')
    sub.add_parser('freeze')
    args = parser.parse_args()
    try:
        manifest = load_manifest()
    except (OSError, ValueError) as error:
        print(f'fixtures: cannot read the manifest: {error}', file=sys.stderr)
        return 2
    if args.command == 'freeze':
        manifest['digests'] = {c['cell']: sha256_text(render(manifest, c)) for c in cells(manifest)}
        MANIFEST.write_text(json.dumps(manifest, indent=2) + '\n')
        print(f'froze {len(manifest["digests"])} cells')
        return 0
    if args.command == 'write':
        write(manifest, args.directory)
        return 0
    problems = check(manifest, args.directory)
    for problem in problems:
        print(problem)
    return 1 if problems else 0


if __name__ == '__main__':
    sys.exit(main())
