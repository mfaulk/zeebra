#!/usr/bin/env python3
"""Smoke test of linbox-driver against a third evaluation, in Python integers (#2003).

    smoke.py --driver PATH [--dimension 60] [--keep DIR]

For each of five primes it writes a random cyclic operator in the `zeebra-fglm-operator v1` format
(a companion matrix conjugated by a random sparse unitriangular change of basis, so its minimal
polynomial has degree D and is known), evaluates the products, the scalar sequence, the block
sequences and the minimal polynomial with Python's own integers, writes them as a
`zeebra-fglm-reference v1` file, and runs the driver on it in every Givaro field it offers.
Neither Zeebra nor LinBox computes the expected values here.

The result is held to the README's table of what LinBox 1.7.1 computes exactly in which field:
`int64` below 2^32 and `recint` and `integer` everywhere must agree on every product, sequence and
polynomial and recover a generator whose determinant is the minimal polynomial at every width; the
two unsigned fields must fail where the README says they fail.

Exit 0: as documented. 1: a field did better or worse than documented (printed). 2: the driver
could not be run.
"""
import argparse
import hashlib
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

PRIMES = {
    'koalabear': 2**31 - 2**24 + 1,
    'm31': 2**31 - 1,
    'goldilocks': 2**64 - 2**32 + 1,
    'w59': 2**64 - 59,
    'w353': 2**64 - 353,
}
BLOCK = 8
WIDTHS = (1, 2, 4, 8)
SLACK = 32


def operator(d, p, rng):
    """(columns, minpoly): column j is {row: value}; minpoly ascending and monic."""
    poly = [rng.randrange(p) for _ in range(d)] + [1]
    # Companion matrix C of `poly`: C e_j = e_{j+1}, C e_{d-1} = -sum poly[i] e_i.
    comp = [{j + 1: 1} for j in range(d - 1)] + [{i: (-poly[i]) % p for i in range(d) if poly[i]}]
    # S = I + N, N strictly lower triangular and sparse; T = S C S^{-1}, column by column.
    lower = [{i: rng.randrange(1, p) for i in rng.sample(range(j + 1, d), min(3, d - j - 1))}
             for j in range(d)]

    def s_apply(v):
        out = dict(v)
        for j, c in v.items():
            for i, a in lower[j].items():
                out[i] = (out.get(i, 0) + a * c) % p
        return {i: c for i, c in out.items() if c}

    def s_inverse(v):                      # forward substitution, ascending
        out, rest = {}, dict(v)
        for j in range(d):
            c = rest.pop(j, 0) % p
            if not c:
                continue
            out[j] = c
            for i, a in lower[j].items():
                rest[i] = (rest.get(i, 0) - a * c) % p
        return out

    def c_apply(v):
        out = {}
        for j, c in v.items():
            for i, a in comp[j].items():
                out[i] = (out.get(i, 0) + a * c) % p
        return {i: c for i, c in out.items() if c}

    return [s_apply(c_apply(s_inverse({j: 1}))) for j in range(d)], poly


def apply(columns, v, p):
    out = [0] * len(v)
    for j, c in enumerate(v):
        if c:
            for i, a in columns[j].items():
                out[i] = (out[i] + a * c) % p
    return out


def transpose(columns, v, p):
    return [sum(a * v[i] for i, a in column.items()) % p for column in columns]


def lengths(d):
    """Terms the reference carries at each width: enough for either length rule."""
    return {w: 2 * -(-d // w) + SLACK for w in WIDTHS}


def write_case(directory, name, p, d, rng):
    columns, poly = operator(d, p, rng)
    left = [[rng.randrange(p) for _ in range(BLOCK)] for _ in range(d)]
    right = [[rng.randrange(p) for _ in range(BLOCK)] for _ in range(d)]
    for i in range(d):
        right[i][0] = int(i == 0)
    entries = [(i, j, a) for j, column in enumerate(columns) for i, a in sorted(column.items())]
    text = [f'zeebra-fglm-operator v1', f'row smoke-{name}', 'input_digest none', f'modulus {p}',
            'variables 1 x', 'variable 0 x', f'dimension {d}', 'orientation column',
            'order none', f'block {BLOCK}', 'seed_scalar none', 'seed_block none', 'staircase 0',
            f'entries {len(entries)}']
    text += [f'{i} {j} {a}' for i, j, a in entries]
    text += [f'left {d} {BLOCK}'] + [' '.join(map(str, row)) for row in left]
    text += [f'right {d} {BLOCK}'] + [' '.join(map(str, row)) for row in right]
    text += ['end', '']
    body = '\n'.join(text).encode()
    path = directory / f'{name}.zfo'
    path.write_bytes(body)

    x = [row[1] for row in left]
    want = lengths(d)
    powers = [[row[c] for row in right] for c in range(BLOCK)]
    scalar, block = [], []
    for k in range(max(want[1], 2 * d + 2)):
        width = max((w for w in WIDTHS if k < want[w]), default=0)
        if width:
            term = [sum(left[i][r] * powers[c][i] for i in range(d)) % p
                    for r in range(width) for c in range(width)]
            scalar.append(term[0])
            block.append((k, width, term))
        for c in range(width):
            powers[c] = apply(columns, powers[c], p)
    scalar = scalar[:2 * d + 2]
    ref = ['zeebra-fglm-reference v1', f'operator_sha256 {hashlib.sha256(body).hexdigest()}',
           f'modulus {p}', f'dimension {d}', f'forward {d}']
    ref += map(str, apply(columns, x, p))
    ref += [f'transpose {d}'] + list(map(str, transpose(columns, x, p)))
    ref += [f'scalar {len(scalar)}'] + list(map(str, scalar))
    ref += [f'block {len(block)}'] + [f'{k} {w} ' + ' '.join(map(str, t)) for k, w, t in block]
    ref += [f'minpoly {d + 1}'] + list(map(str, poly)) + ['conversion skipped', 'end', '']
    reference = directory / f'{name}.zfr'
    reference.write_text('\n'.join(ref))
    return path, reference


STAGES = ('products', 'scalar', 'block sequence', 'massey-rec w=1', 'massey-rec w>1', 'coppersmith')


def stages(reply, d):
    """Which stages of one reply are exact: {stage: bool}, for the stages that ran."""
    out = {'products': all(reply.get(k) is True for k in (
        'forward_product_matches', 'transpose_product_matches',
        'transpose_stored_equals_apply_transpose'))}
    if 'scalar_sequence_matches' in reply:
        out['scalar'] = (reply['scalar_sequence_matches'] is True
                         and reply.get('scalar_minpoly_is_zeebra_minpoly') is True
                         and reply.get('scalar_minpoly_degree') == d
                         and all(x == d for x in reply.get('independent_minpoly_degree', [])))
    if reply['blocks']:
        out['block sequence'] = all(b.get('sequence_matches') is True for b in reply['blocks'])
    for block in reply['blocks']:
        for result in block['results']:
            if 'method' not in result:
                continue
            good = (result['ran'] and result.get('determinant_degree') == d
                    and result.get('determinant_is_zeebra_minpoly') is True
                    and result.get('annihilates_recorded') is True)
            if result['method'] == 'coppersmith':
                key = 'coppersmith'
                good = good and result['terms_read'] == 2 * -(-d // block['width']) + 10
            else:
                key = 'massey-rec w=1' if block['width'] == 1 else 'massey-rec w>1'
            out[key] = out.get(key, True) and good
    return out


def expected(field, p):
    """What LinBox 1.7.1 was found to do (README, "Fields"): {stage: exact}."""
    word = p < 2**32
    if field in ('recint', 'integer') or (field == 'int64' and word):
        return dict.fromkeys(STAGES, True)
    if word:        # uint64, uint128: the order basis is wrong for a block wider than one
        return {**dict.fromkeys(STAGES, True), 'massey-rec w>1': False}
    # uint128 above 2^32: the lazy accumulator multiplies two words into one. Only the products
    # are asked of it, since what follows a wrong product need not terminate.
    return {'products': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--driver', required=True)
    parser.add_argument('--dimension', type=int, default=60)
    parser.add_argument('--keep', type=Path)
    a = parser.parse_args()
    rng = random.Random(2003)
    failed = False
    with tempfile.TemporaryDirectory() as scratch:
        directory = a.keep or Path(scratch)
        directory.mkdir(parents=True, exist_ok=True)
        for name, p in PRIMES.items():
            path, reference = write_case(directory, name, p, a.dimension, rng)
            for field in (['int64', 'uint64'] if p < 2**32 else []) + ['uint128', 'recint', 'integer']:
                want = expected(field, p)
                argv = [a.driver, 'run', '--operator', str(path), '--reference', str(reference),
                        '--field', field, '--apply-repeats', '3', '--independent', '2']
                if len(want) == 1:
                    argv += ['--no-scalar', '--independent', '0', '--widths', '']
                try:
                    done = subprocess.run(argv, capture_output=True, text=True, timeout=600)
                    reply = json.loads(done.stdout)
                except (OSError, ValueError, subprocess.TimeoutExpired) as error:
                    print(f'smoke: {name} ({field}): the driver did not answer: {error}',
                          file=sys.stderr)
                    return 2
                got = stages(reply, a.dimension)
                same = got == want
                failed = failed or not same
                cells = ', '.join(f"{stage}: {'exact' if exact else 'WRONG'}"
                                  for stage, exact in got.items())
                print(f"{name:10} {reply['field']:52} {'as documented' if same else 'DIFFERS'}  {cells}")
                if not same:
                    print(f'    documented: {want}')
    return int(failed)


if __name__ == '__main__':
    sys.exit(main())
