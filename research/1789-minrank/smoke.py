#!/usr/bin/env python3
"""Small-rung smoke of #1789's planted MinRank modellings: Zeebra beside msolve and Singular.

    python3 research/1789-minrank/smoke.py --bin DIR [--row ROW ...] > smoke.jsonl

`--bin` holds the `m34_matrix` example. For each row (default: `ROWS`, three pencils at each of
GF(31), GF(32003) and 2^31 - 1, each in the three modellings): the reduced grevlex basis digest
(`reduced-basis-v1`) from `m34_matrix --task gb`, from msolve (`-g 2`) and from Singular (`std`),
which also gives the dimension and quotient dimension; then `m34_matrix --task point`, whose x
coordinates `tools/minrank_pencil.py` must accept, and must reject with any one coordinate moved.
A row is ok when every reference that finished agrees with Zeebra, Singular's quotient dimension
is the predicted one, and the point checks. Its `outcome` is `agree`, `harness-shape` (the
`m34_matrix` build has no instantiation for its variable count) or `fail`; exit 1 on any `fail`.
No time is recorded: the reads are development runs.
"""
import argparse
import json
from math import factorial
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_public_corpus as oracle  # noqa: E402
import minrank_corpus as corpus  # noqa: E402
import minrank_pencil as pencils  # noqa: E402

LIMIT = 300
PENCILS = ('m4-n4-k3-r2-s1', 'm5-n5-k4-r2-s1', 'm5-n5-k4-r3-s1', 'm6-n6-k4-r3-s1', 'm4-n4-k4-r2-s1')
FIELDS = ('gf31', 'gf32003', 'm31')
ROWS = [f'minrank-{model}-{pencil}@{field}' for field in FIELDS for pencil in PENCILS for model in corpus.MODELS]


def predicted_vdim(row):
    """The quotient dimension a generic pencil predicts: 1 (the planted point) when K is below the
    codimension (m - r)(n - r) of the rank-r locus, its degree when K equals it, else None."""
    shape = pencils.parse(corpus.parse(row)[1])
    m, n, k, r = shape['m'], shape['n'], shape['k'], shape['r']
    codimension = (m - r) * (n - r)
    if k < codimension:
        return 1
    if k > codimension:
        return None
    degree = 1
    for i in range(n - r):
        degree = degree * factorial(m + i) * factorial(i) // (factorial(r + i) * factorial(m - r + i))
    return degree


def zeebra(binary, catalog, ident, task):
    try:
        out = subprocess.run([binary, '--catalog', catalog, '--id', ident, '--workers', '4', '--task', task],
                             capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return dict(status=f'over {LIMIT} s')
    if out.returncode:
        return dict(status='failed', error=out.stderr.strip()[-200:])
    reply = json.loads(out.stdout)
    return {k: reply.get(k) for k in ('status', 'error', 'basis_sha256', 'basis_elements', 'point', 'coordinates',
                                      'quotient_dimension') if reply.get(k) is not None}


def msolve(record, scratch, binary):
    source, target = Path(scratch) / 'in.ms', Path(scratch) / 'out.gb'
    source.write_text(corpus.ms_text(record))
    try:
        run = subprocess.run([binary, '-f', str(source), '-o', str(target), '-g', '2', '-t', '1'],
                             capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return dict(status='frontier', oracle='msolve', reason=f'msolve exceeded {LIMIT} s')
    if run.returncode or not target.exists():
        return dict(status='error', oracle='msolve', reason=(run.stderr or run.stdout).strip()[-200:])
    text = re.sub(r'^#.*$', '', target.read_text(), flags=re.M)
    basis = oracle.parse_grobx_basis(text, record['variables'])
    return dict(status='reference', oracle='msolve', basis_size=len(basis),
                reduced_basis_digest=oracle.basis_digest(record, basis))


def checked_point(row, coordinates):
    instance = pencils.pencil(corpus.parse(row)[1])
    x = corpus.point(row, [int(c) for c in coordinates])
    accepted = pencils.accepts(instance, x)
    return dict(x=[str(v) for v in x], planted=x == instance['x'], accepted=accepted,
                mutations_rejected=accepted and pencils.mutations_rejected(instance, x))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--bin', required=True)
    parser.add_argument('--row', action='append')
    parser.add_argument('--msolve', default='msolve')
    parser.add_argument('--singular', default='Singular')
    args = parser.parse_args()
    rows = args.row or ROWS
    version = subprocess.run([args.msolve, '-V'], capture_output=True, text=True).stdout.strip()
    print(json.dumps(dict(comparands=dict(msolve=version, singular=oracle.singular_version(args.singular)),
                          limit_seconds=LIMIT, rows=len(rows), revision=corpus.head())), flush=True)
    failures = 0
    binary = str(Path(args.bin) / 'm34_matrix')
    for row in rows:
        record = corpus.record(row, corpus.head(), task='T-PT1')
        with tempfile.TemporaryDirectory() as scratch:
            catalog = Path(scratch) / 'catalog.json'
            catalog.write_text(json.dumps([record]))
            out = dict(id=row, model=corpus.parse(row)[0], characteristic=record['field']['characteristic'],
                       variables=len(record['variables']), equations=len(record['equations']),
                       degree=max(sum(t['exponents']) for e in record['equations'] for t in e),
                       normalized_input_digest=record['normalized_input_digest'],
                       predicted_vdim=predicted_vdim(row),
                       zeebra=zeebra(binary, str(catalog), row, 'gb'))
            entry = dict(variables=record['variables'], equations=oracle.generator_texts(record))
            references = dict(msolve=msolve(record, scratch, args.msolve),
                              singular=oracle.singular_reference(record, entry, args.singular, LIMIT))
            out['references'] = references
            digests = {r['reduced_basis_digest'] for r in references.values() if r.get('reduced_basis_digest')}
            out['digests_agree'] = bool(digests) and digests == {out['zeebra'].get('basis_sha256')}
            solved = zeebra(binary, str(catalog), row, 'point')
            out['point'] = dict(status=solved.get('point') or solved.get('status'),
                                quotient_dimension=solved.get('quotient_dimension'))
            if solved.get('coordinates'):
                out['point'].update(checked_point(row, solved['coordinates']))
        vdim = references['singular'].get('vdim')
        out['vdim_as_predicted'] = None if vdim is None else vdim == out['predicted_vdim']
        ok = (out['digests_agree'] and out['point'].get('mutations_rejected') is True
              and out['vdim_as_predicted'] is not False)
        out['ok'] = bool(ok)
        # The harness compiles fixed variable counts per field; a row past them is not a disagreement.
        out['outcome'] = ('agree' if ok else 'harness-shape' if 'no instantiation' in out['zeebra'].get('error', '')
                          else 'fail')
        failures += out['outcome'] == 'fail'
        print(json.dumps(out), flush=True)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
