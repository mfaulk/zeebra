#!/usr/bin/env python3
"""Export or check one public, exact T-GB comparison from a Zeebra checkout.

    python3 tools/solver_exchange.py export sparse example
    python3 tools/solver_exchange.py check example --zeebra zeebra

Only the two built-in systems are redistributable. No catalog or job directory is read.
"""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

import corpus_lineage as lineage
from external import basis_digest
from minrank_corpus import ms_text

ROOT = Path(__file__).resolve().parents[1]
SOURCE = 'tools/solver_exchange.py'
REPO = 'https://github.com/mfaulk/zeebra'
VARIABLES = ['x', 'y']
PRIME = 7

# Original, explicitly redistributable MIT examples. The references are derived by
# hand below and hashed separately with examples/support/basis_digest.rs.
PUBLIC = {
    'sparse': (
        ['x^2+6', 'y^2+6'],
        ['x^2+6', 'y^2+6'],
        '2875ec412f94ea5cf49fd1b9bbf8861d02eecc281fcd04d9cf128b27141f7577',
        'The two generators already form the reduced basis. Each variable squares to one.'),
    'dense': (
        ['x^2+x*y+y^2+x+y+1', 'x^2+x*y+2*y^2+x+2*y+2'],
        ['x^2+x*y+x', 'y^2+y+1'],
        'c5f2ea4e2d5f4af75f1607b95799898b7226f8596c622ad6e498ef98ba0f8466',
        'Subtract the first generator from the second to get y²+y+1. Subtract this from the '
        'first to get x²+xy+x. These reversible operations preserve the ideal.'),
}


def files(name, revision):
    if name not in PUBLIC:
        raise ValueError('unknown or non-public fixture')
    generators, basis, expected, proof = PUBLIC[name]
    if basis_digest.basis_digest(basis, PRIME, VARIABLES) != expected:
        raise ValueError('reference differs from the Rust digest')
    record = dict(
        schema='corpus-instance-v1', id='exchange-' + name,
        field=dict(characteristic=str(PRIME), extension_degree=1, defining_polynomial=[]),
        variables=VARIABLES, order='grevlex', task='T-GB',
        equations=[lineage.parse_prime(g, PRIME, VARIABLES) for g in generators],
        generator=dict(repository=REPO, revision=revision, path=SOURCE, seed=None,
                       call=['python3', SOURCE, 'export', name, 'example'], parameters=dict(case=name)),
        source=dict(url=f'{REPO}/blob/{revision}/{SOURCE}', revision=revision,
                    license='MIT (Zeebra, original redistributable examples)'),
        transformations=[],
        lineage=dict(family_id='zb/exchange', formulation_id='zb/exchange/' + name,
                     source_id='zeebra/solver_exchange', presentation_parent=None,
                     family_parameters=dict(case=name)))
    record['lineage']['support_id'] = lineage.support_digest(record)
    record['normalized_input_digest'] = lineage.input_digest(record)
    lineage.validate_record(record)
    data = ms_text(record).encode()
    manifest = dict(schema='solver-exchange-v1', fixture=name, instance=record,
                    exactness='exact', generators=generators, input_sha256=hashlib.sha256(data).hexdigest())
    request = dict(variables=VARIABLES, generators=generators, modulus=PRIME, order='grevlex',
                   workers=1, mode='certified', exact_reduction=True, digest_only=True, wall_ns=10**10)
    guide = f"""# {name.capitalize()} comparison over GF(7)

Run `zeebra -f input.ms` here. Use the default exact reduced grevlex basis,
with x before y. Compare the two monic polynomials with `expected.json`
in either order. Zeebra prints unit coefficients and first powers explicitly.

{proof}
The leading monomials x² and y² are coprime, so the pair is a Gröbner basis.
Both polynomials are monic and no tail term is divisible by either lead.

With a Zeebra checkout, `python3 tools/solver_exchange.py check example`
from its root verifies the files and the {basis_digest.FORMAT} digest using Zeebra
on PATH. Replace `example` with this directory.

Optionally run `grobx-driver grobx.json` here with the contract 2 driver.
Require a completed, certified reply with no stop and compare `basis_m33`
with `sha256` in `expected.json`. The inputs are redistributable under MIT.
"""
    def encoded(value):
        return (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()

    return {'input.ms': data, 'manifest.json': encoded(manifest), 'README.md': guide.encode(),
            'expected.json': encoded(dict(format=basis_digest.FORMAT, basis=basis, sha256=expected)),
            'grobx.json': encoded(request)}


def export(name, directory, revision):
    contents = files(name, revision)
    directory.mkdir()
    for filename, data in contents.items():
        (directory / filename).write_bytes(data)


def validate(directory, revision):
    manifest = json.loads((directory / 'manifest.json').read_bytes())
    if not isinstance(manifest, dict) or not isinstance(manifest.get('fixture'), str):
        raise ValueError('invalid exchange manifest')
    contents = files(manifest['fixture'], revision)
    for filename, data in contents.items():
        if (directory / filename).read_bytes() != data:
            raise ValueError(f'stale or altered {filename}')
    return contents


def reply_digest(reply):
    if '#answer:' in reply:
        raise ValueError('expected exact output')
    read = runpy.run_path(str(ROOT / 'tools/external/comparand-scaling.py'))['msolve_basis']
    basis = read(reply, dict(modulus=PRIME, variables=VARIABLES))
    return basis_digest.basis_digest(basis, PRIME, VARIABLES)


def check(directory, revision, zeebra):
    contents = validate(directory, revision)
    reply = subprocess.check_output([zeebra, '-f', '-'], input=contents['input.ms'])
    actual = reply_digest(reply.decode())
    if actual != json.loads(contents['expected.json'])['sha256']:
        raise ValueError('unexpected basis digest')
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    create = commands.add_parser('export')
    create.add_argument('fixture', choices=PUBLIC)
    create.add_argument('directory', type=Path)
    verify = commands.add_parser('check')
    verify.add_argument('directory', type=Path)
    verify.add_argument('--zeebra', default='zeebra')
    args = parser.parse_args()
    try:
        revision = subprocess.check_output(['git', 'log', '-1', '--format=%H', '--', SOURCE],
                                           cwd=ROOT, text=True).strip()
        if not revision:
            raise OSError('missing generator revision')
        if args.command == 'export':
            export(args.fixture, args.directory, revision)
        else:
            print(check(args.directory, revision, args.zeebra))
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, subprocess.CalledProcessError) as error:
        print(error, file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
