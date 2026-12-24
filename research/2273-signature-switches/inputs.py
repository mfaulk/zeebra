#!/usr/bin/env python3
"""Put every input record of #2273's read in the pinned store and write `inputs.json`.

    inputs.py --generator SIG_F4_STUDY > inputs.json

Three sources, each checked by SHA-256:

- M40's 24 guard rows: the records M44 I read (`research/2161-integration/job-95a5a066c982.json`),
  already in the store.
- Claimed rows an earlier pinned job read: that job's own input copy under `/buildcache/bench-jobs`,
  checked against the hash its manifest recorded, then `pinned_store.py put`.
- #1538's eight planted overdetermined rows, which no job has read: generated here by
  `sig_f4_study --generate --input-only` (Z0's generator, `7c194615`, built by
  `research/2161-integration/build.sh`) through `campaign_record.record`, as
  `research/1843-l-adoption/noon_base.py` writes its rows.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
STORE = ROOT / 'tools' / 'pinned_store.py'
GUARD_MANIFEST = ROOT / 'research' / '2161-integration' / 'job-95a5a066c982.json'
Z0 = '7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922'
GENERATOR_SHA = 'eef1148f31fc598fc93301196722a68a5fdc8a4e94c3850f3ca9360bf6ced4c5'
MINRANK = 'gamba/gamba-minrank_d_3_p_2_q_{}_r_2-15'
# instance name -> the job whose input copy is taken
FROM_JOBS = {
    'babybear/bilinear-4x12-s8014': 'fcdf5c2e0b8d',   # M44 I, held out
    'goldilocks/bilinear-4x12-s1': 'da08934d1936',    # #2137
    'babybear/bilinear-8x8-s1': '0484d60c164e',       # #2137
    MINRANK.format(8): '59b488d47aac',                # #1732's discovery controls
    MINRANK.format(7): '59b488d47aac',
    'gf32003/noon-6': 'e030fec60a60',                 # M43 L
    'gf32003/noon-7': 'e030fec60a60',
    'gf32003/noon-8': 'e030fec60a60',
    'gf32003/noon-9': 'e030fec60a60',
    'gf7681/noon-7': 'e030fec60a60',
    'gf7681/noon-8': 'e030fec60a60',
    'm31/eco-13': '1876a1938934',                     # M40 I
    'm31/mq-full-12-s0': '1876a1938934',
    'm31/mq-full-11-s0': None,                        # any job that kept it
}
# #1538's rows (`research/1538-coprime-stop/measure.py`): instance name -> (field, generator name, m)
PLANTED = {
    'gf32003/planted-10x20-s1': ('gf32003', 'mq-dense-10-s1', 20),
    'gf32003/planted-11x22-s1': ('gf32003', 'mq-dense-11-s1', 22),
    'gf32003/planted-12x24-s1': ('gf32003', 'mq-dense-12-s1', 24),
    'gf31/planted-12x24-s1': ('gf31', 'mq-dense-12-s1', 24),
    'gf32003/planted-13x26-s1': ('gf32003', 'mq-dense-13-s1', 26),
    'gf32003/planted-14x28-s1': ('gf32003', 'mq-dense-14-s1', 28),
    'gf32003/planted-15x30-s1': ('gf32003', 'mq-dense-15-s1', 30),
    'gf31/planted-16x29-s1': ('gf31', 'mq-dense-16-s1', 29),
}


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def store(*argv):
    done = subprocess.run([sys.executable, str(STORE), *argv], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(f"pinned_store.py {' '.join(argv)}: rc {done.returncode}\n{done.stderr}")
    return done.stdout.strip()


def put(path, name, note, digest):
    store('put', str(path), '--name', name.replace('/', '__') + '.record.json', '--note', note,
          '--sha256', digest)
    return store('get', digest)


def job_copy(name, job):
    jobs = [job] if job else sorted(p.name for p in JOBS_ROOT.iterdir() if (p / 'manifest.json').is_file())
    for j in jobs:
        manifest = json.loads((JOBS_ROOT / j / 'manifest.json').read_text())
        for inst in manifest['instances']:
            path = JOBS_ROOT / j / 'inputs' / name.replace('/', '__') / 'record' / 'record.json'
            if inst['name'] == name and path.is_file():
                want = inst['inputs']['record']['sha256']
                if sha(path) != want:
                    raise SystemExit(f'{path}: SHA-256 is not the one job {j} recorded')
                return path, want, j, inst['params']['id']
    raise SystemExit(f'{name}: no job under {JOBS_ROOT} kept a copy')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--generator', required=True, type=pathlib.Path)
    p.add_argument('--scratch', type=pathlib.Path, default=pathlib.Path('/buildcache/cargo-target/zeebra-2273/inputs'))
    a = p.parse_args()
    if sha(a.generator) != GENERATOR_SHA:
        raise SystemExit(f'{a.generator}: SHA-256 is not the generator built at {Z0[:8]}')
    out = {}
    for inst in json.loads(GUARD_MANIFEST.read_text())['instances']:
        if '/mq-dense-' in inst['name'] or 'poseidon2' in inst['name']:
            continue  # M44 I's wide rows are not guard rows
        digest = inst['inputs']['record']['sha256']
        out[inst['name']] = dict(id=inst['params']['id'], sha256=digest, path=store('get', digest),
                                 role='guard', source='M44 I guard job 95a5a066c982')
    for name, job in FROM_JOBS.items():
        path, digest, j, rid = job_copy(name, job)
        out[name] = dict(id=rid, sha256=digest, role='claimed', source=f"job {j}'s input copy",
                         path=put(path, name, f"#2273 claimed row {name}, from job {j}'s copy", digest))
    for name, (field, stem, m) in PLANTED.items():
        path = a.scratch / name.replace('/', '__') / 'record.json'
        path.parent.mkdir(parents=True, exist_ok=True)
        lines = subprocess.run([str(a.generator), '--generate', '--engine', 'f4', '--field', field, '--name', stem,
                                '--m', str(m), '--input-only'],
                               check=True, capture_output=True, text=True, timeout=600).stdout.splitlines()
        record = campaign_record.record(json.loads(lines[-1]), 'sig_f4_study', Z0)
        if len(record['equations']) != m:
            raise SystemExit(f'{name}: {len(record["equations"])} equations, not {m}')
        path.write_text(json.dumps([record]))
        digest = sha(path)
        out[name] = dict(id=record['id'], sha256=digest, role='claimed',
                         source=f'sig_f4_study {GENERATOR_SHA[:8]} at {Z0[:8]}: --generate --field {field} --name {stem} --m {m}',
                         normalized_input_digest=record['normalized_input_digest'],
                         path=put(path, name, f'#2273 claimed row {name} (#1538), generated at {Z0[:8]}', digest))
    if len([v for v in out.values() if v['role'] == 'guard']) != 24:
        raise SystemExit('expected 24 guard rows')
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
