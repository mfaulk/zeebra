#!/usr/bin/env python3
"""The rows of M43 R's read that package A's Z0 jobs do not hold, as a base manifest (#1878).

    rows.py OUTPUT COMMIT [--cached GLOB] > base.json

Three sets, each a one-record catalog at OUTPUT/<field>__<stem>/record/record.json (the layout
`research/1878-frontier-routes/census.py` reads):

- the 11 Poseidon2 rows at KoalaBear that `sparse_cubic` takes, and `gen-phosphorylation-7@p31`:
  the newest copy an earlier job kept under `/buildcache/bench-jobs/*/inputs/` (`--cached`);
- the two AIR chain rows, from package A's kept exports;
- Kipnis-Shamir rows, written by `tools/minrank_corpus.py catalog` and stamped with COMMIT.

The base manifest is not submitted. It carries the rows with M40's guard jobs' command line and
limits (wall 300 s, 16 GiB) plus `--task gb`, so `research/1805-r-adoption/adoption_manifest.py
--base base.json` derives a job from it as it does from one of package A's. The AIR chain rows
come from package A's own job and keep the discovery tier's limits.
"""
import argparse
import glob
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
CUBIC = [f'poseidon2-rf2-rp{rp}-s{s}@koalabear' for rp, s in ((0, 0), (2, 0), (2, 1), (3, 0), (3, 1))] + [
    f'pt-poseidon2-rf2-rp{rp}-s{s}@koalabear' for rp, s in ((0, 3), (2, 0), (2, 1), (3, 0), (3, 2), (3, 3))]
PHOSPHORYLATION = 'gen-phosphorylation-7@p31'
# Kipnis-Shamir: variables K + r(n - r), equations m(n - r). `m34_matrix` builds a fixed list of
# (field, variable count) shapes, so a pencil is chosen to land on one. The first six are shapes
# #1850's rule was fitted on (13 to 16 variables at GF(31), 21 at 2^31 - 1); the next seven are
# held out (16 to 26 variables); the last is a square pencil the rule does not take.
KS = [f'minrank-ks-{p}@gf31' for p in (
    'm6-n6-k4-r3-s1', 'm6-n6-k5-r3-s1', 'm6-n6-k5-r3-s2', 'm6-n6-k6-r3-s1', 'm7-n7-k4-r4-s1')] + [
    'minrank-ks-m8-n8-k5-r4-s1@m31']
KS_HELD_OUT = ['minrank-ks-m7-n7-k4-r4-s2@gf32003', 'minrank-ks-m7-n7-k6-r4-s1@gf31',
               'minrank-ks-m8-n8-k4-r4-s1@gf31', 'minrank-ks-m8-n8-k6-r4-s1@gf31',
               'minrank-ks-m9-n9-k4-r5-s1@gf31', 'minrank-ks-m9-n9-k5-r5-s1@m31',
               'minrank-ks-m9-n9-k6-r5-s1@gf31']
KS_SQUARE = ['minrank-ks-m5-n5-k4-r3-s1@gf31']
ARGV = ['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}', '--task', 'gb',
        '--wall-s', '300', '--engine', 'adaptive']
LIMITS = dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184, live_bytes=None,
              output_bytes=1 << 30)


def place(row, output):
    stem, field = row.split('@')
    return output / f'{field}__{stem}' / 'record' / 'record.json'


def cached(row, output, pattern):
    path = place(row, output)
    if not path.is_file():
        stem, field = row.split('@')
        copies = [p for p in glob.glob(pattern)
                  if os.path.basename(os.path.dirname(os.path.dirname(p))) == f'{field}__{stem}']
        if not copies:
            raise SystemExit(f'{row}: no cached record matches {pattern}')
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(max(copies, key=os.path.getmtime), path)
    return path


def kipnis_shamir(row, output, commit):
    path = place(row, output)
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        text = subprocess.run([sys.executable, str(ROOT / 'tools' / 'minrank_corpus.py'), 'catalog', row,
                               '--revision', commit], check=True, capture_output=True, text=True).stdout
        path.write_text(text)
    return path


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('output', type=pathlib.Path)
    p.add_argument('commit')
    p.add_argument('--cached', default='/buildcache/bench-jobs/*/inputs/*/record/record.json')
    a = p.parse_args()
    instances = []
    for row in CUBIC + [PHOSPHORYLATION] + KS + KS_HELD_OUT + KS_SQUARE:
        path = (kipnis_shamir(row, a.output, a.commit) if row.startswith('minrank-ks-')
                else cached(row, a.output, a.cached))
        stem, field = row.split('@')
        instances.append(dict(name=f'{field}/{stem}', params=dict(id=row), inputs=dict(
            record=dict(path=str(path), sha256=hashlib.sha256(path.read_bytes()).hexdigest()))))
    arm = dict(name='zeebra-gb', library='zeebra', contract='T-GB', argv=ARGV)
    print(json.dumps(dict(schema='bench-job-manifest-v1', arms=[arm], instances=instances,
                          run=dict(limits=LIMITS)), indent=1))


if __name__ == '__main__':
    main()
