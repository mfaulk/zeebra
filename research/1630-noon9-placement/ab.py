#!/usr/bin/env python3
"""ab.py ROW REPS CPU OUT NAME=BIN...: indicative paired A/B of m34_matrix arms.

One pinned CPU, arm order rotated each repetition, `call_ns` of the solve. Appends one JSON line an
attempt to OUT and prints each arm ÷ the first as the median of per-repetition ratios with a
paired-bootstrap 95% interval. Not a gate read.
The inputs are #1573's and #1605's `record.json` files on the bench host.
"""
import json
import random
import statistics
import subprocess
import sys

row, reps, cpu, out = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
arms = [spec.split('=') for spec in sys.argv[5:]]
name, field = row.split('@')
root = '/buildcache/cargo-target/zeebra-1605/inputs' if field == 'w59' else '/buildcache/cargo-target/zeebra-1573/inputs'
record = f'{root}/{field}/{name}/record.json'
times = {a: [] for a, _ in arms}
digests = set()
with open(out, 'a') as log:
    for r in range(reps):
        k = r % len(arms)
        for a, binary in arms[k:] + arms[:k]:
            p = subprocess.run(['taskset', '-c', cpu, binary, '--catalog', record, '--id', row,
                                '--workers', '1', '--wall-s', '300', '--engine', 'adaptive'],
                               capture_output=True, text=True, check=True)
            j = json.loads(p.stdout)
            assert j['status'] == 'complete', j['status']
            digests.add(j['basis_sha256'])
            times[a].append(j['call_ns'] / 1e9)
            log.write(json.dumps(dict(row=row, rep=r, arm=a, cpu=cpu, seconds=j['call_ns'] / 1e9,
                                      basis=j['basis_sha256'])) + '\n')
base = arms[0][0]
rng = random.Random(0)
print(f'{row}: {reps} repetitions, CPU {cpu}; {base} median {statistics.median(times[base]):.3f} s; '
      f'bases {"equal" if len(digests) == 1 else "DIFFER"}')
for a, _ in arms[1:]:
    ratios = [x / y for x, y in zip(times[a], times[base])]
    boots = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(2000))
    print(f'  {a:10s} {statistics.median(ratios):.3f} ({boots[50]:.3f}-{boots[1949]:.3f})')
