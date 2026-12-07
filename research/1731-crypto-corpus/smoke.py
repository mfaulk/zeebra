#!/usr/bin/env python3
"""Small-rung smoke of #1731's rows: every M41 `smoke` row of the campaign manifest, Zeebra beside
one comparand.

    python3 research/1731-crypto-corpus/smoke.py --bin DIR --gamba DIR --grobx GROBX_DRIVER > smoke.jsonl

`--bin` holds the `sig_f4_study`, `m33_qualify` and `m34_matrix` examples. One JSON row per
manifest row: the reduced grevlex basis digest (`reduced-basis-v1`) from `m34_matrix` and from the
comparand, Singular below 2^31 and certified grobx above. A `T-PT1` row also solves for one point,
maps it to the statement and asks `tools/permutation_models.py`'s verifier about it and about the
same point with one coordinate moved. A `T-GB-conv` row also converts to lex. No time is recorded.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as manifest  # noqa: E402
import m34_public_corpus as oracle  # noqa: E402
import permutation_corpus  # noqa: E402
import permutation_models  # noqa: E402

LIMIT = 300


def zeebra(binary, catalog, ident, task):
    try:
        out = subprocess.run([binary, '--catalog', catalog, '--id', ident, '--workers', '4', '--task', task],
                             capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return dict(status=f'over {LIMIT} s')
    if out.returncode:
        return dict(status='failed', error=out.stderr.strip()[-200:])
    reply = json.loads(out.stdout)
    return {k: reply.get(k) for k in ('status', 'error', 'basis_sha256', 'basis_elements', 'point', 'coordinates')
            if reply.get(k) is not None}


def verified_point(row, coordinates):
    """The verifier's answer on the statement point, and on each one-coordinate mutation of it."""
    name, field = row['source']['name'], row['source']['field']
    statement = permutation_corpus.statement(name, field)
    point = permutation_corpus.point(name, field, [int(c) for c in coordinates])
    p = int(permutation_models.parse(statement)[1])
    mutated = [permutation_models.accepts(statement, point[:i] + [(point[i] + 1) % p] + point[i + 1:])
               for i in range(len(point))]
    return dict(statement=statement, point=[str(x) for x in point],
                accepted=permutation_models.accepts(statement, point), mutations_rejected=not any(mutated))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--bin', required=True)
    parser.add_argument('--gamba', required=True)
    parser.add_argument('--grobx', required=True)
    parser.add_argument('--singular', default='Singular')
    args = parser.parse_args()
    rows = [r for r in json.loads(manifest.MANIFEST.read_text())['rows'] if r['role'] == 'smoke' and 'split' in r]
    print(json.dumps(dict(comparands=dict(singular=oracle.singular_version(args.singular),
                                          grobx=oracle.grobx_version(args.grobx)),
                          limit_seconds=LIMIT, rows=len(rows))), flush=True)
    failures = 0
    for row in rows:
        record = manifest.build(row, args.bin, args.gamba)
        manifest.check_identity(row, record)
        with tempfile.TemporaryDirectory() as scratch:
            catalog = Path(scratch) / 'catalog.json'
            catalog.write_text(json.dumps([record]))
            binary = str(Path(args.bin) / 'm34_matrix')
            out = dict(id=row['id'], issue=row['issue'], task=row['task'], split=row['split'],
                       characteristic=record['field']['characteristic'], variables=len(record['variables']),
                       equations=len(record['equations']), zeebra=zeebra(binary, str(catalog), row['id'], 'gb'))
            if int(record['field']['characteristic']) < 2 ** 31:
                entry = dict(variables=record['variables'], equations=oracle.generator_texts(record))
                out['comparand'] = oracle.singular_reference(record, entry, args.singular, LIMIT)
            else:
                out['comparand'] = oracle.grobx_reference(record, args.grobx, LIMIT)
            out['digests_agree'] = (out['comparand'].get('reduced_basis_digest') is not None
                                    and out['comparand'].get('reduced_basis_digest') == out['zeebra'].get('basis_sha256'))
            ok = out['digests_agree']
            if row['task'] == 'T-GB-conv':
                out['lex'] = zeebra(binary, str(catalog), row['id'], 'lex')
                ok = ok and out['lex'].get('status') == 'complete'
            if row['task'] == 'T-PT1':
                solved = zeebra(binary, str(catalog), row['id'], 'point')
                out['point'] = dict(status=solved.get('status'), point=solved.get('point'))
                if solved.get('coordinates'):
                    out['point'].update(verified_point(row, solved['coordinates']))
                ok = ok and out['point'].get('accepted') is True and out['point'].get('mutations_rejected') is True
        out['ok'] = bool(ok)
        failures += not ok
        print(json.dumps(out), flush=True)
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
