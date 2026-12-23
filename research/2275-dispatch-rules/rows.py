#!/usr/bin/env python3
"""The rows of #2275's read that the pinned store did not hold, built, identity-checked and stored.

    rows.py --exporter PATH --work DIR > inputs.json

Three sources, one `corpus-instance-v1` catalog a row:

- the 13 overdetermined Kipnis-Shamir rows M43 R read (`research/1878-r-adoption/rows.py`), written
  again by `tools/minrank_corpus.py catalog` at M43 R's revision. A row is taken only when its
  bytes hash to the SHA-256 M43 R's manifests recorded;
- `gen-phosphorylation-7@p31`, the copy M43 R's job kept, under the same check;
- #1858's seeded sparse bilinear rows, from `sparse_rows` (`build.sh`; the generator call of
  `research/1858-sparse-bilinear/rows.rs`). A row is taken only when `m34_matrix --route-only` on
  the S tree reads the variables, generators, terms, monomials and both variable sums that
  #1858's records hold for it.

Each file goes into the pinned store (`tools/pinned_store.py put`); `inputs.json` lists the store
path and SHA-256 of every row, and is what `plan.py` reads.
"""
import argparse
import glob
import gzip
import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import corpus_lineage  # noqa: E402

REPOSITORY = 'https://github.com/mfaulk/zeebra'
S_BIN = 'e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c'
M43_REVISION = '0fa5007cf85be97679816fabd4faf625e539c6b6'
M43_JOBS = ROOT / 'research/1878-r-adoption/jobs'
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')

# Kipnis-Shamir, as M43 R named them: six shapes #1850's rule was fitted on, seven held out.
KS_FITTED = [f'minrank-ks-{p}@gf31' for p in (
    'm6-n6-k4-r3-s1', 'm6-n6-k5-r3-s1', 'm6-n6-k5-r3-s2', 'm6-n6-k6-r3-s1', 'm7-n7-k4-r4-s1')] + [
    'minrank-ks-m8-n8-k5-r4-s1@m31']
KS_HELD_OUT = ['minrank-ks-m7-n7-k4-r4-s2@gf32003', 'minrank-ks-m7-n7-k6-r4-s1@gf31',
               'minrank-ks-m8-n8-k4-r4-s1@gf31', 'minrank-ks-m8-n8-k6-r4-s1@gf31',
               'minrank-ks-m9-n9-k4-r5-s1@gf31', 'minrank-ks-m9-n9-k5-r5-s1@m31',
               'minrank-ks-m9-n9-k6-r5-s1@gf31']
PHOSPHORYLATION = 'gen-phosphorylation-7@p31'


def grid(shape, seeds, equations, supports):
    return [f'bilinear-{shape}-s{s}-m{m}-d{d}' for s in seeds for m in equations for d in supports]


# #1858's refit fires on 17 fitted cells a count, 14 rows: eight of the band fit
# (`research/1858-sparse-bilinear-refit/run.py`) and six of #1866's held-out set, three of which
# #1999 read again. The held-out set is the refit's nine rows; the refit fires on one of them.
SPARSE_FITTED = (grid('7x7', (4, 5), (17, 19, 21), (100,)) + grid('8x8', (4,), (22, 24), (100,))
                 + grid('7x7', (3,), (17, 21, 28), (50, 150)))
SPARSE_HELD_OUT = (grid('7x7', (6,), (18, 20), (150, 250)) + grid('6x8', (6,), (17, 19, 21), (150,))
                   + grid('8x8', (6,), (20, 23), (150,)))
FEATURE_SOURCES = ('research/1858-sparse-bilinear-refit/runs.jsonl.gz',
                   'research/1858-sparse-bilinear/runs.jsonl.gz')
FEATURES = ('variables', 'generators', 'terms', 'monomials', 'generator_variables', 'top_variables')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def store(path, note):
    out = subprocess.run([str(ROOT / 'tools/pinned_store.py'), 'put', str(path), '--note', note],
                         capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f'{path}: pinned_store put: {out.stderr.strip()}')
    digest = sha(pathlib.Path(path).read_bytes())
    got = subprocess.run([str(ROOT / 'tools/pinned_store.py'), 'get', digest], capture_output=True, text=True)
    if got.returncode:
        raise SystemExit(f'{path}: not in the store after put: {got.stderr.strip()}')
    return got.stdout.strip(), digest


def m43_hashes():
    """Instance name -> (SHA-256, job) from the manifests M43 R submitted."""
    seen = {}
    for f in sorted(M43_JOBS.glob('*.json')):
        for i in json.loads(f.read_text())['instances']:
            digest = i['inputs']['record']['sha256']
            if seen.setdefault(i['name'], (digest, f.stem))[0] != digest:
                raise SystemExit(f"{i['name']}: M43 R's manifests disagree on its record")
    return seen


def place(work, row):
    stem, field = row.split('@')
    return work / f'{field}__{stem}.record.json', f'{field}/{stem}'


def kipnis_shamir(row, work, m43):
    path, name = place(work, row)
    text = subprocess.run([sys.executable, str(ROOT / 'tools/minrank_corpus.py'), 'catalog', row,
                           '--revision', M43_REVISION], check=True, capture_output=True, text=True).stdout
    if sha(text.encode()) != m43[name][0]:
        raise SystemExit(f'{row}: the regenerated catalog is not the file M43 R read')
    path.write_text(text)
    return path, name, dict(check="bytes equal M43 R's record", m43_job=m43[name][1])


def kept(row, work, m43):
    path, name = place(work, row)
    digest, job = m43[name]
    copy = JOBS_ROOT / job / 'inputs' / name.replace('/', '__') / 'record' / 'record.json'
    data = copy.read_bytes()
    if sha(data) != digest:
        raise SystemExit(f"{row}: {copy} is not the file M43 R's manifest recorded")
    path.write_bytes(data)
    return path, name, dict(check="M43 R's own copy, by its recorded hash", m43_job=job)


def recorded_features():
    """Row -> the feature values #1858's instruments recorded (every record of a row agrees)."""
    seen = {}
    for source in FEATURE_SOURCES:
        for line in gzip.open(ROOT / source, 'rt'):
            r = json.loads(line)
            if r.get('kind') != 'features' or r.get('field') != 'babybear':
                continue
            values = {k: r[k] for k in FEATURES}
            if seen.setdefault(r['row'], values) != values:
                raise SystemExit(f"{r['row']}: #1858's records disagree on its features")
    return seen


def sparse_record(row, s_tree):
    """`campaign_record.record` for a row whose name states its equations and support."""
    shape, seed, m, d = row['name'].removeprefix('bilinear-').split('-')
    x, y = (int(v) for v in shape.split('x'))
    parameters = dict(n=x + y, x=x, y=y, seed=int(seed[1:]), equations=int(m[1:]),
                      support_per_mille=int(d[1:]))
    canonical = (f'characteristic {row["modulus"]}\nextension-degree 1\norder grevlex\n'
                 f'variables {",".join(row["variables"])}\n'
                 + ''.join(f'generator {g}\n' for g in row['generators']))
    if sha(canonical.encode()) != row['digest']:
        raise SystemExit(f'{row["name"]}: generator text does not match its contract digest')
    p = int(row['modulus'])
    tool = 'research/2275-dispatch-rules/sparse_rows.rs'
    value = {
        'schema': 'corpus-instance-v1',
        'id': f'{row["name"]}@babybear',
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': list(row['variables']),
        'order': 'grevlex',
        'task': 'T-GB',
        'equations': [corpus_lineage.parse_prime(g, p, row['variables']) for g in row['generators']],
        'generator': {'repository': REPOSITORY, 'revision': s_tree, 'path': tool,
                      'call': ['research/2275-dispatch-rules/build.sh', s_tree, '&&', 'sparse_rows', row['name']],
                      'seed': parameters['seed'], 'parameters': parameters},
        'source': {'url': f'{REPOSITORY}/blob/{s_tree}/src/grobner/benchmark_systems/bilinear.rs',
                   'revision': s_tree, 'license': 'MIT (Zeebra repository; generated data)'},
        'transformations': [],
        'lineage': {'support_id': None, 'formulation_id': f'zb/bilinear/{row["name"]}',
                    'family_id': 'zb/bilinear', 'source_id': 'zeebra/sparse_rows/zb/bilinear',
                    'presentation_parent': None, 'family_parameters': parameters},
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def sparse(name, work, exporter, matrix, features, s_tree):
    row = f'{name}@babybear'
    path, instance = place(work, row)
    line = subprocess.run([str(exporter), name], check=True, capture_output=True, text=True).stdout
    path.write_text(json.dumps([sparse_record(json.loads(line), s_tree)], indent=1) + '\n')
    reply = json.loads(subprocess.run(
        [matrix, '--catalog', str(path), '--id', row, '--workers', '1', '--task', 'gb', '--engine',
         'adaptive', '--route-only'], check=True, capture_output=True, text=True).stdout)
    read = {k: reply['features'][k] for k in FEATURES}
    if name not in features:
        raise SystemExit(f"{name}: #1858's records hold no features for it")
    if read != features[name]:
        raise SystemExit(f'{name}: features {read} are not the recorded {features[name]}')
    return path, instance, dict(check="features equal #1858's records", features=read)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--exporter', type=pathlib.Path, required=True)
    p.add_argument('--work', type=pathlib.Path, required=True)
    a = p.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    s_tree = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', 'measured/m45-s-tree^{commit}'],
                            check=True, capture_output=True, text=True).stdout.strip()
    matrix = subprocess.run([str(ROOT / 'tools/pinned_store.py'), 'get', S_BIN], check=True,
                            capture_output=True, text=True).stdout.strip()
    m43, features, rows = m43_hashes(), recorded_features(), []
    sets = ([(r, 'ks-fitted', kipnis_shamir) for r in KS_FITTED]
            + [(r, 'ks-held-out', kipnis_shamir) for r in KS_HELD_OUT]
            + [(PHOSPHORYLATION, 'phosphorylation', kept)])
    for row, kind, make in sets:
        path, name, identity = make(row, a.work, m43)
        rows.append((row, kind, path, name, identity))
    for kind, names in (('sparse-fitted', SPARSE_FITTED), ('sparse-held-out', SPARSE_HELD_OUT)):
        for n in names:
            path, name, identity = sparse(n, a.work, a.exporter, matrix, features, s_tree)
            rows.append((f'{n}@babybear', kind, path, name, identity))
    out = []
    for row, kind, path, name, identity in rows:
        stored, digest = store(path, f'M45 S dispatch read (#2275) input {name}, set {kind}')
        out.append(dict(id=row, name=name, set=kind, path=stored, sha256=digest, identity=identity))
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
