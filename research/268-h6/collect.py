"""Balanced fresh processes on the standard H6 corpus. Exact basis comparisons."""
import gzip
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ORDERS = tuple(itertools.permutations(('stock', 'guard', 'tiny')))


def collect(binary, out):
    commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    names = subprocess.check_output([binary], text=True).splitlines()
    assert len(set(names)) == len(names) == 18
    with tempfile.TemporaryDirectory() as temp:
        answer = Path(temp) / 'basis'
        for rep, arms in enumerate(ORDERS):
            for name in names:
                reference = None
                for arm in arms:
                    print(rep, name, arm, flush=True)
                    env = dict(os.environ, KEYS=arm, ANSWER=str(answer))
                    env.pop('CHECK_PIN', None)
                    if rep == 0:
                        env['CHECK_PIN'] = '1'
                    output = subprocess.check_output([binary, name], text=True, env=env)
                    peak, words, full, pin = output.split()
                    data = answer.read_bytes()
                    answer.unlink()
                    if reference is None:
                        reference = data
                    if len(data) <= 8 or data != reference:
                        raise ValueError(f'basis mismatch on {name} {arm}')
                    row = dict(commit=commit, name=name, rep=rep, arm=arm,
                               peak=int(peak), words=int(words), full=int(full),
                               pin=pin, checked=rep == 0, basis=hashlib.sha256(data).hexdigest())
                    print(json.dumps(row, sort_keys=True), file=out, flush=True)


if __name__ == '__main__':
    with gzip.open(sys.argv[2], 'xt') as stream:
        collect(Path(sys.argv[1]).resolve(), stream)
