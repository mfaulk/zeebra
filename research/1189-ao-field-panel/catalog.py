#!/usr/bin/env python3
"""#1189 item 1: the AO-field panel as `corpus-instance-v1` records, so Zeebra (`m34_matrix
--catalog`) and grobx solve byte-identical inputs.

    catalog.py build --qualify BIN [--out catalog.json]

Katsura, Eco, Cyclic and Noon come from `m33_qualify --input-only` at the 31- and 64-bit fields.
`m33_qualify` has no pairing field, so at bn254 and bls12-381 the generator's coefficients are
lifted from its m31 and goldilocks records as symmetric residues; the two lifts must agree, which
holds only when every coefficient is a small integer. Chandrasekhar-H is reduced from its exact
M34 input by `m34_public_corpus.reduce_record` at every prime, as #1162 and #1200 do.
"""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402

PAIRING = {'bn254', 'bls12-381'}


def panel_rows(panel):
    for family in panel['families']:
        for row in family['rows']:
            for field in family['fields']:
                yield family, row, field


def prime(panel, field):
    return int(panel['fields'][field]['characteristic'])


def lineage(family, row):
    return {'family_id': family['lineage'], 'formulation_id': f'{family["lineage"]}/{row}',
            'split': 'development', 'role': family['role'], 'panel': 'ao-field-panel-v1 (#1189)'}


def finish(rec):
    rec['lineage']['support_id'] = corpus_lineage.support_digest(rec)
    rec['normalized_input_digest'] = corpus_lineage.input_digest(rec)
    return rec


def qualify_case(qualify, field, row):
    argv = [qualify, '--field', field, '--name', row, '--input-only']
    return argv, json.loads(subprocess.check_output(argv, text=True))


def integer_equations(case):
    """The generator's equations over Z, as symmetric residues of its modulus."""
    p = int(case['modulus'])
    names = case['variables']
    lifted = []
    for text in case['generators']:
        terms = {}
        for k, c in public.parse_integer_polynomial(text, names).items():
            c %= p
            if c:
                terms[k] = c - p if c > p // 2 else c
        lifted.append(terms)
    return lifted


def record(family, row, field, p, names, equations, generator):
    terms = []
    for equation in equations:
        reduced = {k: c % p for k, c in equation.items() if c % p}
        terms.append([{'exponents': list(k), 'coefficient': [str(c)]} for k, c in sorted(reduced.items())])
    return finish({
        'schema': 'corpus-instance-v1',
        'id': f'{row}@{field}',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': names,
        'order': 'grevlex',
        'task': 'T-GB',
        'equations': terms,
        'generator': generator,
        'lineage': lineage(family, row),
    })


def generated(panel, family, row, field, qualify):
    p = prime(panel, field)
    if field not in PAIRING:
        argv, case = qualify_case(qualify, field, row)
        assert int(case['modulus']) == p, (row, field)
        return record(family, row, field, p, case['variables'], integer_equations(case),
                      {'call': [Path(argv[0]).name, *argv[1:]], 'zeebra_input_digest': case['digest']})
    lifts = [qualify_case(qualify, f, row) for f in ('m31', 'goldilocks')]
    (argv, small), (_, wide) = lifts
    equations = integer_equations(small)
    assert equations == integer_equations(wide), f'{row}: coefficients are not small integers'
    assert small['variables'] == wide['variables']
    return record(family, row, field, p, small['variables'], equations,
                  {'call': [Path(argv[0]).name, *argv[1:]], 'lift': 'symmetric residues of the m31 and '
                   'goldilocks records, asserted equal, reduced at the pairing prime'})


def chandrasekhar(panel, family, row, field):
    m34 = json.loads(public.PANEL.read_text())
    problem = next(q for q in m34['problems'] if q['id'] == row)
    entry = public.problem_entry(problem, m34, json.loads(public.INPUTS.read_text()))
    rec = public.reduce_record(problem, entry, field, prime(panel, field))
    rec = dict(rec, lineage=dict(rec['lineage'], **{k: v for k, v in lineage(family, row).items()
                                                    if k in ('split', 'role', 'panel')}))
    return finish(rec)


def build(args):
    panel = json.loads((HERE / 'panel.json').read_text())
    out = []
    for family, row, field in panel_rows(panel):
        if row.startswith('gen-'):
            rec = chandrasekhar(panel, family, row, field)
        else:
            rec = generated(panel, family, row, field, args.qualify)
        out.append(rec)
        print(rec['id'], len(rec['variables']), len(rec['equations']), file=sys.stderr)
    ids = [r['id'] for r in out]
    assert len(ids) == len(set(ids)), 'duplicate record ids'
    text = '[\n' + ',\n'.join(json.dumps(r, sort_keys=True) for r in out) + '\n]\n'
    digests = {'catalog_sha256': hashlib.sha256(text.encode()).hexdigest(),
               'records': {r['id']: r['normalized_input_digest'] for r in out}}
    if digests != json.loads((HERE / 'catalog-digests.json').read_text()):
        raise SystemExit('rebuilt catalog differs from the frozen #1189 digests')
    Path(args.out).write_text(text)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('command', choices=['build'])
    p.add_argument('--qualify', required=True)
    p.add_argument('--out', required=True)
    build(p.parse_args())


if __name__ == '__main__':
    main()
