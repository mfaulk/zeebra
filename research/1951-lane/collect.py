"""Fresh one-worker processes. Verify sampled rows before reading solve times."""
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

binary, catalog = sys.argv[1:]
cases = json.loads(Path(catalog).read_text())
with gzip.open(Path(__file__).resolve().parents[1] / '1566-m38-g/gf65521.jsonl.gz') as f:
    digests = {r['instance'].split('/')[1] + '@gf65521': r['digest']
               for r in map(json.loads, f) if r['arm'] == 'zeebra-cli'}


def run(case, rep, arm):
    name = case['id']
    args = [binary, '--catalog', catalog, '--id', name, '--workers', '1',
            '--engine', 'adaptive', '--stages', '--wall-s', '180']
    env = os.environ.copy()
    for key in ('SLIM', 'REPLAY'):
        env.pop(key, None)
    if arm in ('scalar', 'verify'):
        args.append('--no-band')
    if arm == 'slim':
        env['SLIM'] = '1'
    if arm == 'verify':
        env['REPLAY'] = '1'
    p = subprocess.run(args, env=env, text=True, capture_output=True, timeout=210)
    if p.returncode:
        raise RuntimeError((name, arm, p.stderr[-1000:], p.stdout[-500:]))
    reply = json.loads(p.stdout)
    if (reply['team'] != 1 or reply['id'] != name
            or reply['digest'] != case['normalized_input_digest']):
        raise ValueError((name, reply['team']))
    digest = reply['basis_sha256']
    if not digest or digest != digests.setdefault(name, digest):
        raise ValueError((name, digest, digests[name]))
    probes = [list(map(int, line.split()[1:])) for line in p.stderr.splitlines()
              if line.startswith('REPLAY ')]
    print(json.dumps(dict(name=name, rep=rep, arm=arm, digest=digest,
                          input=case['normalized_input_digest'], replay=probes,
                          route=reply['route'], band=reply['band_rows'],
                          ns=reply['call_ns'], elimination=reply['stages']['elimination_ns'],
                          columns=reply['max_matrix_columns'])), flush=True)


for case in cases[:4]:
    run(case, 0, 'verify')
for rep in range(1, 4):
    for case in cases:
        arms = ['stock', 'scalar', 'slim'] if case['id'].endswith('@gf65521') else ['stock', 'slim']
        offset = (rep - 1) % len(arms)
        for arm in arms[offset:] + arms[:offset]:
            run(case, rep, arm)
