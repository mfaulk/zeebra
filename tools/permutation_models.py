#!/usr/bin/env python3
"""#1731: reduced-round permutation models: their parameters, and the verifier of a `T-PT1` point.

Two public primitives, each from its published reference and neither from an equation system:

- **Poseidon2** (ePrint 2023/323). Round constants and the internal diagonal are a port of the
  designers' `poseidon2_rust_params.sage` (HorizenLabs/poseidon2 at `REFERENCES`): the Grain LFSR
  seeded with (field size, t, R_F, R_P), so every reduced instance has its own constants, as the
  Poseidon initiative's bounty asks. The port is checked against the published Goldilocks tables
  and known-answer test. The script's three subspace-trail checks only abort; they are not ported.
- **Feistel-MiMC** as the 2021 zk-hash bounty fixed it (IAIK zkfriendlyhashzoo, `bounties/`):
  exponent 3 over 2^64 - 59, constants from SHAKE128, checked against that code's five KATs.
  `feistel-mimc-w59-r<rounds>-s<seed>` (#1854) is the same permutation with the fixed input set to
  `seed`, from 1: Perm(X, seed) = (Y, 0). It is not the bounty statement, which is seed 0 and has
  no suffix.

    tools/permutation_models.py verify --model poseidon2-goldilocks-rf2-rp1 --point 5,0,0,0,0,0,0
    tools/permutation_models.py describe --model feistel-mimc-w59-r6

`verify` exits 0 when the point satisfies the original statement, 1 when it does not, 2 when it
could not be read. `tools/permutation_corpus.py` builds the equations; it shares the parameters
below and no evaluation code, so a point it yields is checked by a second implementation.
"""
import argparse
import functools
import hashlib
import re
import sys

REFERENCES = {
    'poseidon2': dict(
        url='https://github.com/HorizenLabs/poseidon2',
        revision='055bde3f4782731ba5f5ce5888a440a94327eaf3',
        path='poseidon2_rust_params.sage',
        license='MIT OR Apache-2.0 (HorizenLabs/poseidon2); parameters regenerated, no file copied'),
    'feistel-mimc': dict(
        url='https://extgit.isec.tugraz.at/krypto/zkfriendlyhashzoo',
        revision='e69d08f612f8534ef60651cb01fc326b67230ec1',
        path='bounties/src/feistel_mimc/feistel_mimc_params.rs',
        license='MIT (Graz University of Technology); parameters regenerated, no file copied'),
}

GOLDILOCKS = 2**64 - 2**32 + 1
KOALABEAR = 2**31 - 2**24 + 1
MERSENNE31 = 2**31 - 1
W59 = 2**64 - 59

# The statements are the bounties': which inputs are fixed to zero and which outputs must be zero.
# Poseidon initiative 2025: Perm(X1..X7, 0) = (Y1..Y7, 0) at t = 8, and
# Perm(X1..X14, 0, 0) = (Y1..Y14, 0, 0) at t = 16. zk-hash bounty 2021: Perm(X, 0) = (Y, 0).
FIELDS = {
    'goldilocks': dict(p=GOLDILOCKS, t=8, zero=(7,)),
    'koalabear': dict(p=KOALABEAR, t=16, zero=(14, 15)),
    'm31': dict(p=MERSENNE31, t=16, zero=(14, 15)),
}
MODEL = re.compile(r'(?:poseidon2-(?P<field>[a-z0-9]+)-rf(?P<rf>[0-9]+)-rp(?P<rp>[0-9]+)'
                   r'|feistel-mimc-w59-r(?P<r>[0-9]+)(?:-s(?P<s>[1-9][0-9]*))?)')


def sbox_exponent(p):
    """The reference's `get_alpha`: the least exponent from 3 that permutes the field."""
    alpha = 3
    while _gcd(alpha, p - 1) != 1:
        alpha += 1
    return alpha


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# --- Poseidon2 parameters: a port of poseidon2_rust_params.sage -------------------------------

def _grain(n, t, r_f, r_p):
    """The script's `grain_sr_generator` after `init_generator` (FIELD = 1, SBOX = 0)."""
    bits = [int(b) for b in f'{1:02b}{0:04b}{n:012b}{t:012b}{r_f:010b}{r_p:010b}' + '1' * 30]

    def step():
        new = bits[62] ^ bits[51] ^ bits[38] ^ bits[23] ^ bits[13] ^ bits[0]
        bits.pop(0)
        bits.append(new)
        return new

    for _ in range(160):
        step()
    while True:
        new = step()
        while new == 0:
            step()
            new = step()
        yield step()


def _random_bits(stream, n):
    value = 0
    for _ in range(n):
        value = value << 1 | next(stream)
    return value


def _mat_mul(a, b, p):
    return [[sum(x * y for x, y in zip(row, column)) % p for column in zip(*b)] for row in a]


def _characteristic_polynomial(m, p):
    """Faddeev-LeVerrier, coefficients from the constant term up; needs p above the dimension."""
    t = len(m)
    identity = [[int(i == j) for j in range(t)] for i in range(t)]
    coefficients, current = [1], identity
    for k in range(1, t + 1):
        product = _mat_mul(m, current, p)
        c = -sum(product[i][i] for i in range(t)) * pow(k, -1, p) % p
        coefficients.append(c)
        current = [[(product[i][j] + c * identity[i][j]) % p for j in range(t)] for i in range(t)]
    return coefficients[::-1]


def _poly_mod(a, f, p):
    a = list(a)
    for i in range(len(a) - 1, len(f) - 2, -1):
        c = a[i]
        if c:
            for j, fj in enumerate(f):
                a[i - len(f) + 1 + j] = (a[i - len(f) + 1 + j] - c * fj) % p
    return a[:len(f) - 1]


def _poly_mul_mod(a, b, f, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return _poly_mod(out, f, p)


def _poly_gcd_is_one(a, b, p):
    """Whether two polynomials over GF(p), coefficients from the constant term up, are coprime."""
    def trimmed(c):
        c = [x % p for x in c]
        while c and not c[-1]:
            c.pop()
        return c

    a, b = trimmed(a), trimmed(b)
    while b:
        inverse = pow(b[-1], -1, p)
        b = [c * inverse % p for c in b]
        a, b = b, trimmed(_poly_mod(a, b, p) if len(a) >= len(b) else a)
    return len(a) == 1


def _frobenius_powers(f, p):
    """x^(p^k) modulo the monic `f`, for k = 1 to its degree."""
    degree = len(f) - 1
    first, base, e = [1] + [0] * (degree - 1), [0, 1] + [0] * (degree - 2), p
    while e:
        if e & 1:
            first = _poly_mul_mod(first, base, f, p)
        base = _poly_mul_mod(base, base, f, p)
        e >>= 1
    powers = [first]
    while len(powers) < degree:
        # Frobenius fixes the coefficients, so the next power is the last one evaluated at x^p.
        value = [0] * degree
        for coefficient in reversed(powers[-1]):
            value = _poly_mul_mod(value, first, f, p)
            value[0] = (value[0] + coefficient) % p
        powers.append(value)
    return powers


def _prime_divisors(n):
    return [q for q in range(2, n + 1) if n % q == 0 and all(q % r for r in range(2, q))]


def _irreducible(f, p, powers=None):
    """Rabin's test for a monic polynomial, coefficients from the constant term up."""
    degree = len(f) - 1
    x = [0, 1] + [0] * (degree - 2)
    powers = powers or _frobenius_powers(f, p)
    if powers[-1] != x:
        return False
    for q in _prime_divisors(degree):
        difference = [(a - b) % p for a, b in zip(powers[degree // q - 1], x)]
        if not _poly_gcd_is_one(difference, f, p):
            return False
    return True


def _minpoly_condition_by_powers(m, p):
    """`check_minpoly_condition` as the script writes it: M, M^2, ..., M^(2t) each have an
    irreducible minimal polynomial of degree t, which is an irreducible characteristic polynomial."""
    power = m
    for _ in range(2 * len(m)):
        if not _irreducible(_characteristic_polynomial(power, p), p):
            return False
        power = _mat_mul(m, power, p)
    return True


def _minpoly_condition(m, p):
    """The same condition from one irreducibility test. With f the characteristic polynomial of M,
    irreducible, x is an eigenvalue of M in GF(p)[x]/f, and M^i has an irreducible characteristic
    polynomial exactly when x^i lies in no proper subfield: Frobenius^(t/q) moves it, for each
    prime q dividing t."""
    t = len(m)
    f = _characteristic_polynomial(m, p)
    powers = _frobenius_powers(f, p)
    if not _irreducible(f, p, powers):
        return False
    x = [0, 1] + [0] * (t - 2)
    images = [powers[t // q - 1] for q in _prime_divisors(t)]
    current, moved = x, list(images)
    for _ in range(2 * t):
        if any(image == current for image in moved):
            return False
        current = _poly_mul_mod(current, x, f, p)
        moved = [_poly_mul_mod(image, base, f, p) for image, base in zip(moved, images)]
    return True


def external_matrix(t):
    """`generate_matrix_full`: circ(2, 1, 1) below t = 4, else M4 blocks, doubled on the diagonal."""
    if t in (2, 3):
        return [[2 if i == j else 1 for j in range(t)] for i in range(t)]
    if t % 4:
        raise ValueError(f'no external matrix at t = {t}')
    m4 = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]
    if t == 4:
        return m4
    return [[m4[i % 4][j % 4] * (2 if i // 4 == j // 4 else 1) for j in range(t)] for i in range(t)]


@functools.lru_cache(maxsize=None)
def poseidon2_parameters(p, t, r_f, r_p):
    """(alpha, external matrix, internal matrix, constants) as the reference script derives them.

    `constants` holds t per full round and one per partial round, in round order. The stream is
    read in the script's order: every round constant first, then the internal diagonal.
    """
    if r_f < 2 or r_f % 2 or r_p < 0:
        raise ValueError('R_F is even and at least 2, and R_P is not negative')
    n = p.bit_length()
    stream = _grain(n, t, r_f, r_p)
    flat = []
    while len(flat) < r_f * t + r_p:
        value = _random_bits(stream, n)
        if value < p:
            flat.append(value)
    half = r_f // 2 * t
    constants = ([flat[i:i + t] for i in range(0, half, t)] + [[c] for c in flat[half:half + r_p]]
                 + [flat[i:i + t] for i in range(half + r_p, len(flat), t)])
    if t == 2:
        internal = [[2, 1], [1, 3]]
    elif t == 3:
        internal = [[2, 1, 1], [1, 2, 1], [1, 1, 3]]
    else:
        while True:
            diagonal = [_random_bits(stream, n) % p for _ in range(t)]
            internal = [[diagonal[i] if i == j else 1 for j in range(t)] for i in range(t)]
            if _minpoly_condition(internal, p):
                break
    return sbox_exponent(p), external_matrix(t), internal, constants


def _apply(matrix, state, p):
    return [sum(m * s for m, s in zip(row, state)) % p for row in matrix]


def poseidon2(state, p, r_f, r_p):
    """The Poseidon2 permutation of `state`, with the reference parameters of this instance."""
    alpha, external, internal, constants = poseidon2_parameters(p, len(state), r_f, r_p)
    state = _apply(external, state, p)
    for index, round_constants in enumerate(constants):
        if len(round_constants) == 1:
            state[0] = pow(state[0] + round_constants[0], alpha, p)
            state = _apply(internal, state, p)
        else:
            assert index < r_f // 2 or index >= r_f // 2 + r_p
            state = _apply(external, [pow(s + c, alpha, p) for s, c in zip(state, round_constants)], p)
    return state


# --- Feistel-MiMC parameters: zkfriendlyhashzoo's bounty instance ------------------------------

def feistel_mimc_constants(rounds, p=W59):
    """`FeistelMimcParams::instantiate_rc`: SHAKE128 over "FeistelMimc" and the modulus' limbs,
    read 64 bits at a time, little-endian, rejecting values outside the field. The reference's
    field type holds a 64-bit modulus in two limbs, so the seed ends in eight zero bytes; it masks
    the top byte to the field's bit length, which is the identity at 64 bits."""
    if p.bit_length() != 64:
        raise ValueError('the bounty instance is defined over a 64-bit prime')
    need, constants = 8 * rounds, []
    while len(constants) < rounds:
        need *= 2
        stream = hashlib.shake_128(b'FeistelMimc' + p.to_bytes(16, 'little')).digest(need)
        values = (int.from_bytes(stream[i:i + 8], 'little') for i in range(0, need, 8))
        constants = [v for v in values if v < p][:rounds]
    return constants


def feistel_mimc(state, rounds, p=W59):
    """The reference's `permutation`: `rounds` rounds of x^3, the last without the swap."""
    left, right = state
    constants = feistel_mimc_constants(rounds, p)
    for index, constant in enumerate(constants):
        right = (right + pow(left + constant, 3, p)) % p
        if index + 1 < rounds:
            left, right = right, left
    return [left, right]


# --- The statements ----------------------------------------------------------------------------

def parse(model):
    """A model id as (kind, p, parameters). `poseidon2-<field>-rf<R_F>-rp<R_P>` or
    `feistel-mimc-w59-r<rounds>[-s<seed>]`. `fixed` holds the values of the fixed inputs."""
    m = MODEL.fullmatch(model)
    if not m:
        raise ValueError(f'{model}: not a model id')
    if m['r']:
        rounds = int(m['r'])
        if rounds < 2:
            raise ValueError(f'{model}: at least two rounds')
        seed = int(m['s'] or 0)
        if seed >= W59:
            raise ValueError(f'{model}: the seed is not a residue below {W59}')
        return 'feistel-mimc', W59, dict(rounds=rounds, t=2, zero=(1,), fixed=(seed,))
    if m['field'] not in FIELDS:
        raise ValueError(f'{model}: no Poseidon2 statement at {m["field"]}')
    field = FIELDS[m['field']]
    return 'poseidon2', field['p'], dict(r_f=int(m['rf']), r_p=int(m['rp']), t=field['t'],
                                         zero=field['zero'], fixed=(0,) * len(field['zero']))


def free_inputs(model):
    """How many field elements a point of `model` has: the inputs the statement leaves free."""
    _, _, parameters = parse(model)
    return parameters['t'] - len(parameters['zero'])


def permute(model, point):
    """The permutation's output on the statement's input: `point` then the fixed inputs."""
    kind, p, parameters = parse(model)
    if len(point) != parameters['t'] - len(parameters['zero']):
        raise ValueError(f'{model}: a point has {parameters["t"] - len(parameters["zero"])} elements')
    if any(type(x) is not int or not 0 <= x < p for x in point):
        raise ValueError(f'{model}: a coordinate is not a residue below {p}')
    state = list(point) + list(parameters['fixed'])
    if kind == 'feistel-mimc':
        return feistel_mimc(state, parameters['rounds'], p)
    return poseidon2(state, p, parameters['r_f'], parameters['r_p'])


def accepts(model, point):
    """Whether `point` solves the statement: the constrained outputs are all zero."""
    _, _, parameters = parse(model)
    output = permute(model, point)
    return all(output[i] == 0 for i in parameters['zero'])


def main():
    parser = argparse.ArgumentParser(description='Reduced-round permutation statements (#1731).')
    sub = parser.add_subparsers(dest='command', required=True)
    verify = sub.add_parser('verify', help='check one point against the original statement')
    verify.add_argument('--model', required=True)
    verify.add_argument('--point', required=True, help='the free inputs, decimal, comma-separated')
    describe = sub.add_parser('describe', help="print a model's field, shape and reference")
    describe.add_argument('--model', required=True)
    args = parser.parse_args()
    try:
        kind, p, parameters = parse(args.model)
        if args.command == 'describe':
            print(dict(kind=kind, characteristic=str(p), reference=REFERENCES[kind], **parameters))
            return 0
        point = [int(x) for x in args.point.split(',')]
        ok = accepts(args.model, point)
    except ValueError as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    print('accepted' if ok else 'rejected')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
