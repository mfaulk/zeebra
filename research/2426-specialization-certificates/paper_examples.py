#!/usr/bin/env python3
"""The nine examples of Kudo–Yokoyama (ePrint 2026/3151, Proposition 3.9) as system files.

    paper_examples.py convert EXAMPLES_M OUTDIR     # from the authors' examples.m
    paper_examples.py check OUTDIR                   # the committed files against their hashes

`examples.m` is the Magma file in the authors' repository
(github.com/Momonari-Kudo/moreno-socias-magma-examples, commit 82a9ec00): the 36 quadratic
monomial exponent vectors `MonomialExponents` and, for m = 8..16, an integer matrix `C_m` whose
row j holds the coefficients of f_j on those monomials, residues modulo 31. This script reads
those two things and writes `kudo-yokoyama-m08.json` … `kudo-yokoyama-m16.json`, each a system
file `examples/specialization_certificate.rs produce --system` takes: the characteristic, the
variables `x1..x8` (the paper's x_1 ≻ ⋯ ≻ x_8), the degrees, and the forms as text. Nothing is
computed; a zero coefficient drops its monomial. The Magma code in the repository is not read
by this script and none of it is reproduced here.
"""
import hashlib
import json
import re
import sys
from pathlib import Path

P = 31
N = 8
VARIABLES = [f'x{i}' for i in range(1, N + 1)]


def parse_examples_m(text):
    """`MonomialExponents` and `{m: C_m}` from the Magma source, by reading the integer lists."""
    def int_lists(block):
        return [[int(x) for x in row.split(',')] for row in re.findall(r'\[([^\[\]]*)\]', block)]

    exponents_block = re.search(r'MonomialExponents\s*:=\s*\[(.*?)\];', text, re.S).group(1)
    exponents = int_lists(exponents_block)
    matrices = {}
    for match in re.finditer(r'C_(\d+)\s*:=\s*\[(.*?)\];', text, re.S):
        matrices[int(match.group(1))] = int_lists(match.group(2))
    return exponents, matrices


def monomial_text(exponent):
    factors = []
    for name, e in zip(VARIABLES, exponent):
        if e == 1:
            factors.append(name)
        elif e > 1:
            factors.append(f'{name}^{e}')
    return '*'.join(factors)


def form_text(row, exponents):
    terms = []
    for c, exponent in zip(row, exponents):
        c %= P
        if c == 0:
            continue
        monomial = monomial_text(exponent)
        terms.append(monomial if c == 1 else f'{c}*{monomial}')
    return ' + '.join(terms)


def convert(source, outdir):
    text = Path(source).read_text()
    exponents, matrices = parse_examples_m(text)
    assert len(exponents) == 36 and all(sum(e) == 2 and len(e) == N for e in exponents)
    assert sorted(matrices) == list(range(8, 17)), sorted(matrices)
    outdir = Path(outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    for m, rows in sorted(matrices.items()):
        assert len(rows) == m and all(len(r) == 36 for r in rows)
        record = {
            'schema': 'system-file-v1',
            'name': f'kudo-yokoyama-m{m:02d}',
            'source': ('Kudo and Yokoyama, ePrint 2026/3151, Proposition 3.9, type (8; 2^%d): '
                       'coefficient matrix C_%d of examples.m in '
                       'github.com/Momonari-Kudo/moreno-socias-magma-examples at 82a9ec00' % (m, m)),
            'characteristic': P,
            'variables': VARIABLES,
            'degrees': [2] * m,
            'generators': [form_text(row, exponents) for row in rows],
        }
        path = outdir / f'kudo-yokoyama-m{m:02d}.json'
        path.write_text(json.dumps(record, indent=1) + '\n')
        print(path, hashlib.sha256(path.read_bytes()).hexdigest())


def check(outdir):
    for path in sorted(Path(outdir).glob('kudo-yokoyama-m*.json')):
        record = json.loads(path.read_text())
        m = len(record['generators'])
        assert record['characteristic'] == P and record['variables'] == VARIABLES
        assert record['degrees'] == [2] * m
        print(path, m, hashlib.sha256(path.read_bytes()).hexdigest())


def main(argv):
    if len(argv) == 3 and argv[0] == 'convert':
        convert(argv[1], argv[2])
    elif len(argv) == 2 and argv[0] == 'check':
        check(argv[1])
    else:
        print(__doc__, file=sys.stderr)
        return 64
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
