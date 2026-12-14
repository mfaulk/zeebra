"""Separate heap tracking from untraced RSS/time. One process per cell."""
import json
import os
from pathlib import Path
import subprocess
import sys

ROWS = {'poseidon2-air-chain-1@babybear': 'height1',
        'poseidon2-air-chain-2@babybear': 'height2',
        'cyclic-7@m31': 'cyclic'}
ARMS = ('stock', 'slim')


def run(folder, name, arm, rep):
    env = dict(os.environ, ARM=arm)
    env.pop('TRACE', None)
    if rep == 0:
        env['TRACE'] = '1'
    cmd = [folder / 'work/target/release/examples/m34_matrix', '--catalog', folder / ROWS[name],
           '--id', name, '--engine', 'f4', '--task', 'gb', '--workers', '1', '--wall-s', '900',
           '--matrix-side', '100000000', '--live-budget-mb', '68720']
    row = json.loads(subprocess.check_output(cmd, text=True, env=env, timeout=1000))
    keys = ('id', 'digest', 'n', 'basis_sha256')
    keys += ('history',) if rep == 0 else ('peak', 'ns')
    return dict(arm=arm, rep=rep, **{k: row[k] for k in keys})


if __name__ == '__main__':
    for rep in range(5):
        for name in ROWS:
            if name == 'cyclic-7@m31' and rep == 0:
                continue  # unchanged small-N heap, no quadratic tracing on this row
            for arm in ARMS[::1 if rep % 2 == 0 else -1]:
                print(json.dumps(run(Path(sys.argv[1]).resolve(), name, arm, rep)), flush=True)
