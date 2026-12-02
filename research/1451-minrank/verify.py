"""Admission check of gamba's MinRank fixtures (#1451, part 1).

usage: python3 -I verify.py WORKTREE FIXTURE... [--solve SINGULAR M34_MATRIX]

Prints one JSON row per fixture: its identity, the shape and quotient dimension that the parameter
convention in docs/research/minrank-fixtures.md predicts, and, with --solve, the reduced grevlex
basis digest of Singular and of m34_matrix's three engines. Fixtures are GPL-3.0 and are not
committed; fetch them from the revision below.
"""
import argparse
import hashlib
import json
import math
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

REVISION = 'f18c2db3a288f20f63f752b44e0171cf1cb86163'
LIMIT = 300


def quotient_dimension(d, p, q, r):
    """arXiv:1112.4411, Corollary 3, at n = p, m = q, D = d and rank bound r - 1."""
    rank, top, bottom = r - 1, 1, 1
    for i in range(q - rank):
        top *= math.comb(p + q - rank - 1, rank + i)
        bottom *= math.comb(p + q - rank - 1, i)
    value, rest = divmod(d ** ((p - rank) * (q - rank)) * top, bottom)
    assert rest == 0
    return value


def engine(binary, catalog, record, name):
    try:
        out = subprocess.run([binary, '--catalog', catalog, '--id', record['id'], '--workers', '4', '--task', 'gb',
                              '--engine', name], capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return f'timeout {LIMIT} s'
    child = json.loads(out.stdout) if out.returncode == 0 else {'error': out.stderr[-200:]}
    return child.get('basis_sha256') or child.get('error')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('worktree')
    parser.add_argument('fixtures', nargs='+')
    parser.add_argument('--solve', nargs=2, metavar=('SINGULAR', 'M34_MATRIX'))
    args = parser.parse_args()
    sys.path.insert(0, args.worktree + '/tools')
    import campaign_record
    import m34_public_corpus as corpus

    for path in map(Path, args.fixtures):
        data = path.read_bytes()
        record = campaign_record.gamba_record(data, path.name, REVISION)
        d, p, q, r = (record['lineage']['family_parameters'][k] for k in 'dpqr')
        n, equations = len(record['variables']), record['equations']
        degrees = Counter(max(sum(t['exponents']) for t in e) for e in equations)
        shape = (n, len(equations), dict(degrees))
        count = math.comb(p, r) * math.comb(q, r)
        row = dict(id=record['id'], file_sha256=hashlib.sha256(data).hexdigest(),
                   normalized_input_digest=record['normalized_input_digest'],
                   characteristic=record['field']['characteristic'], variables=n, equations=len(equations),
                   degrees=dict(degrees), terms=[min(map(len, equations)), max(map(len, equations))],
                   monomials=math.comb(n + d * r, n),
                   shape_as_predicted=shape == ((p - r + 1) * (q - r + 1), count, {d * r: count}),
                   predicted_quotient_dimension=quotient_dimension(d, p, q, r))
        if args.solve:
            singular, binary = args.solve
            entry = dict(variables=record['variables'], equations=corpus.generator_texts(record))
            row['singular'] = corpus.singular_reference(record, entry, singular, LIMIT)
            with tempfile.TemporaryDirectory() as scratch:
                catalog = Path(scratch) / 'catalog.json'
                catalog.write_text(json.dumps([record]))
                row['zeebra'] = {name: engine(binary, str(catalog), record, name) for name in ('f4', 'adaptive', 'sig')}
        print(json.dumps(row), flush=True)


if __name__ == '__main__':
    main()
