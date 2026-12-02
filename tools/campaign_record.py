#!/usr/bin/env python3
"""#1442 gap 3: a generated row as a corpus-instance-v1 catalog record, for `m34_matrix --catalog`.

Reads the JSON lines `sig_f4_study --generate ... --input-only` or `m33_qualify ... --input-only`
prints (field, name, modulus, digest, variables, generators) and writes one catalog, a JSON array,
with each record validated against tools/corpus-lineage.schema.json. The generator text is the
external contract's canonical form, so a record is the generated system term for term.

    sig_f4_study --generate --engine f4 --field gf31 --name mq-dense-26-s26 --input-only \
      | tools/campaign_record.py --tool sig_f4_study > catalog.json

Gap 4: `--gamba FILE...` imports public gamba fixtures instead (a variables line, a characteristic
line, comma-separated generators). `--revision` is then the gamba commit the files came from. The
corpus is GPL-3.0, so fixtures and the catalogs made from them stay out of this repository.

    tools/campaign_record.py --gamba reimer6-15.txt --revision f18c2db3... \
      --same-as zeebra-catalog.json > catalog.json
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus_lineage  # noqa: E402

REPOSITORY = 'https://github.com/mfaulk/zeebra'
TOOLS = {'sig_f4_study': 'examples/sig_f4_study.rs', 'm33_qualify': 'examples/m33_qualify.rs'}
# `katsura-15`, `mq-dense-26-s26`, `mq-dense-unplanted-22-s0`, `mq-full-16-s1`.
NAME = re.compile(r'(?P<family>[a-z][a-z-]*?)-(?P<n>[0-9]+)(?:-s(?P<seed>[0-9]+))?')

# `bilinear-8x8-s1`: the x and y block sizes.
BILINEAR = re.compile(r'bilinear-(?P<x>[0-9]+)x(?P<y>[0-9]+)-s(?P<seed>[0-9]+)')


def parameters(name):
    if b := BILINEAR.fullmatch(name):
        x, y, seed = int(b['x']), int(b['y']), int(b['seed'])
        return 'bilinear', dict(n=x + y, x=x, y=y, seed=seed), seed
    m = NAME.fullmatch(name)
    if not m:
        raise ValueError(f'{name}: not a generated row name (family-N or family-N-sS)')
    seed = None if m['seed'] is None else int(m['seed'])
    return m['family'], dict(n=int(m['n']), seed=seed), seed


def contract_digest(row):
    """`Instance::digest` of the row: SHA-256 of the external contract's canonical text."""
    transformation = row.get('transformation')
    text = (f'characteristic {row["modulus"]}\nextension-degree 1\norder grevlex\n'
            f'variables {",".join(row["variables"])}\n'
            + (f'transformation {transformation}\n' if transformation else '')
            + ''.join(f'generator {g}\n' for g in row['generators']))
    return hashlib.sha256(text.encode()).hexdigest()


def record(row, tool, revision, task='T-GB'):
    """The corpus-instance-v1 record of one `--input-only` row.

    Refuses a row whose generator text is not what its contract digest covers, so a record is the
    generated system exactly, with no transformation between the generator and the catalog.
    """
    if contract_digest(row) != row['digest']:
        raise ValueError(f'{row["name"]}: generator text does not match its contract digest')
    family, family_parameters, seed = parameters(row['name'])
    p = int(row['modulus'])
    variables = list(row['variables'])
    equations = [corpus_lineage.parse_prime(g, p, variables) for g in row['generators']]
    call = ['cargo', 'run', '--release', '--example', tool]
    if tool == 'sig_f4_study':
        call += ['--features', 'research-sigf4', '--', '--generate', '--engine', 'f4']
    else:
        call += ['--']
    call += ['--field', row['field'], '--name', row['name'], '--input-only']
    value = {
        'schema': 'corpus-instance-v1',
        'id': f'{row["name"]}@{row["field"]}',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': task,
        'equations': equations,
        'generator': {'repository': REPOSITORY, 'revision': revision, 'path': TOOLS[tool],
                      'call': call, 'seed': seed, 'parameters': family_parameters},
        'source': {'url': f'{REPOSITORY}/blob/{revision}/{TOOLS[tool]}', 'revision': revision,
                   'license': 'MIT (Zeebra repository; generated data)'},
        # The generator's own description of a seeded construction, which the contract digest covers.
        'transformations': ([{'kind': 'generation', 'description': row['transformation']}]
                            if row.get('transformation') else []),
        'lineage': {
            'support_id': None,
            'formulation_id': f'zb/{family}/{row["name"]}',
            'family_id': f'zb/{family}',
            'source_id': f'zeebra/{tool}/zb/{family}',
            'presentation_parent': None,
            'family_parameters': family_parameters,
        },
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


GAMBA = 'https://github.com/gblanco92/gamba'
# Fixture families whose trailing integer is known to be the variable count.
GAMBA_SIZED = re.compile(r'(?P<family>reimer|cyclic|eco|kat)(?P<n>[0-9]+)')
# `minrank_d_2_p_2_q_11_r_2`: the parameters as the file name spells them, uninterpreted.
GAMBA_NAMED = re.compile(r'(?P<family>[a-z]+)(?P<parameters>(?:_[a-z]_[0-9]+)+)')


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def gamba_system(text, name):
    """(variables, characteristic, generator texts) of a gamba fixture."""
    lines = text.split('\n', 2)
    if len(lines) < 3:
        raise ValueError(f'{name}: expected a variables line, a characteristic line and generators')
    variables = [v.strip() for v in lines[0].strip().removesuffix(',').split(',')]
    characteristic = lines[1].strip().removesuffix(',').strip()
    if not re.fullmatch('[0-9]{1,10}', characteristic) or not is_prime(int(characteristic)):
        raise ValueError(f'{name}: {characteristic!r} is not a prime characteristic below 10^10')
    body = lines[2].strip().removesuffix(',')
    return variables, int(characteristic), [g.strip() for g in body.split(',')]


def gamba_record(data, filename, revision, task='T-GB', same_as=()):
    """The corpus-instance-v1 record of one gamba fixture, from its exact bytes.

    A record of `same_as` with the same field and equations, up to variable names and generator
    order, lends its formulation and family: lineage identifiers are global, and a fixture that is
    one of our rows must not count as an independent one.
    """
    name = re.sub(r'-[0-9]+$', '', Path(filename).stem)
    variables, p, generators = gamba_system(data.decode('ascii'), filename)
    sized, named = GAMBA_SIZED.fullmatch(name), GAMBA_NAMED.fullmatch(name)
    if sized:
        family, family_parameters = sized['family'], dict(n=int(sized['n']))
        if len(variables) != family_parameters['n']:
            raise ValueError(f'{filename}: {len(variables)} variables do not match the name')
    elif named:
        family = named['family']
        family_parameters = {k: int(v) for k, v in
                             re.findall('_([a-z])_([0-9]+)', named['parameters'])}
    else:
        family, family_parameters = name, {}
    value = {
        'schema': 'corpus-instance-v1',
        'id': f'gamba/{Path(filename).stem}',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': task,
        'equations': [corpus_lineage.parse_prime(g, p, variables) for g in generators],
        'generator': None,
        'source': {'url': f'{GAMBA}/blob/{revision}/examples/{Path(filename).name}',
                   'revision': revision, 'license': 'GPL-3.0 (gamba repository)'},
        'transformations': [{'kind': 'import', 'description':
                             'gamba fixture, file sha256 ' + hashlib.sha256(data).hexdigest()}],
        'lineage': {
            'support_id': None,
            'formulation_id': f'gamba/{name}',
            'family_id': f'gamba/{family}',
            'source_id': f'gamba/{family}',
            'presentation_parent': None,
            'family_parameters': family_parameters,
        },
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError(f'{revision}: not a full commit id')
    corpus_lineage.validate_record(value)
    for other in same_as:
        if (other['field'] == value['field'] and corpus_lineage.normalized_equations(other)
                == corpus_lineage.normalized_equations(value)):
            for key in ('formulation_id', 'family_id', 'support_id', 'family_parameters'):
                value['lineage'][key] = other['lineage'][key]
            value['transformations'].append(
                {'kind': 'identity', 'description': f'same equations as {other["id"]}, '
                                                    'up to variable names and generator order'})
            break
    return value


def head():
    out = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True)
    return out.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description='A generated row as a corpus-instance-v1 record.')
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--tool', choices=sorted(TOOLS), help='the example that printed the rows')
    mode.add_argument('--gamba', nargs='+', metavar='FILE', help='gamba fixtures to import')
    parser.add_argument('--same-as', metavar='CATALOG',
                        help='with --gamba: every fixture must equal a record of this catalog')
    parser.add_argument('--revision', help='the commit the rows came from (default: HEAD)')
    parser.add_argument('--task', default='T-GB', choices=['T-GB', 'T-GB-conv', 'T-PT1', 'T-PTALL'])
    parser.add_argument('rows', nargs='?', help='a file of --input-only rows (default: stdin)')
    args = parser.parse_args()
    if args.same_as and not args.gamba:
        parser.error('--same-as needs --gamba')
    if args.gamba:
        if not args.revision:
            parser.error('--gamba needs --revision, the gamba commit')
        known = json.loads(Path(args.same_as).read_text()) if args.same_as else []
        records = [gamba_record(Path(f).read_bytes(), f, args.revision, args.task, known)
                   for f in args.gamba]
        for r in records:
            if args.same_as and len(r['transformations']) == 1:
                raise SystemExit(f'{r["id"]}: no record of {args.same_as} has its equations')
        return write(records)
    revision = args.revision or head()
    # `--input-only` pretty-prints one object per run; decode objects back to back.
    text = Path(args.rows).read_text() if args.rows else sys.stdin.read()
    rows, decoder, at = [], json.JSONDecoder(), 0
    while True:
        while at < len(text) and text[at].isspace():
            at += 1
        if at == len(text):
            break
        row, at = decoder.raw_decode(text, at)
        rows.append(row)
    write([record(row, args.tool, revision, args.task) for row in rows])


def write(records):
    ids = [r['id'] for r in records]
    if len(set(ids)) != len(ids):
        raise SystemExit('duplicate row ids')
    json.dump(records, sys.stdout, indent=1)
    sys.stdout.write('\n')


if __name__ == '__main__':
    main()
