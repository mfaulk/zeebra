"""Reproduce matched total ratios, stage medians and the fixed-cost floor on M42."""
from pathlib import Path
import gzip
import json
from statistics import median
import sys

here = Path(__file__).resolve().parent
cases = {
    'poseidon2-rf2-rp2-s0@koalabear': 729,
    'poseidon2-rf2-rp2-s6@koalabear': 729,
    'poseidon2-rf2-rp3-s1@koalabear': 2187,
    'poseidon2-rf2-rp2-s0@goldilocks': 2401,
    **{f'feistel-mimc-r{i}@w59': 3**i for i in range(3, 8)},
}
positive = {'poseidon2-rf2-rp2-s6@koalabear', 'poseidon2-rf2-rp2-s0@goldilocks',
            'feistel-mimc-r3@w59'}
with open(sys.argv[1] if len(sys.argv) > 1 else here / 'runs.jsonl') as src:
    rows = list(map(json.loads, src))
index = {(r['name'], r['rep'], r['fast']): r for r in rows}
if len(index) != len(rows) or len(rows) != len(cases) * 8:
    raise ValueError('missing or duplicate attempts')

for name, dimension in cases.items():
    full, fast = [[index[name, rep, arm] for rep in range(4)] for arm in [False, True]]
    answer = full[0]['answer']
    if answer != ('point' if name in positive else 'none'):
        raise ValueError(name)
    for r in full + fast:
        route = ('negative' if answer == 'none' else 'lift') if r['fast'] else 'full'
        if (r['answer'] != answer or r['d'] != dimension or r['route'] != route
                or r['digest'] != full[0]['digest'] or r['sequence'] <= 0
                or (r['gate'] > 0) != r['fast'] or (r['certificate'] == 0) != (route == 'negative')):
            raise ValueError(r)
    def ms(group, key):
        return round(median(r[key] for r in group) / 1e6, 3)
    ratio = median(b['total']/a['total'] for a, b in zip(full, fast))
    print(name, dimension, answer,
          *[ms(full, k) for k in ('basis', 'operators', 'sequence', 'reconstruction',
                                  'certificate', 'search', 'total')],
          ms(fast, 'gate'), ms(fast, 'total'), round(ratio, 3))

teams = set()
with gzip.open(here.parent / '1779-s-adoption/sequence.jsonl.gz') as src:
    for r in map(json.loads, src):
        if r['commit'] != '49757a2ae30d95b3b1a4c54a4f17f839178e9d16':
            continue
        if (r['flagged'] or not r['complete'] or r['point'] != 'none'
                or r['instance'] != 'goldilocks/pt-poseidon2-rf2-rp3-s1'):
            raise ValueError(r['job'])
        team = (r['workers'], r['arm'])
        if team in teams or r['fglm']['quotient_dimension'] != 16807:
            raise ValueError(team)
        teams.add(team)
        f = r['fglm']
        seq = f['scalar_sequence_ns']
        print(r['workers'], r['arm'], *[round(x / 1e9, 3) for x in (
            r['basis_ns'], seq, f['scalar_reconstruction_ns'], f['scalar_certificate_ns'],
            r['point_stages']['extraction_ns'], r['clock_ns'])],
            round((r['basis_ns'] + seq) / r['clock_ns'], 3))
if teams != {(8, 'team-1'), (8, 'team-8'), (16, 'team-8'), (16, 'team-16')}:
    raise ValueError('incomplete M42 panel')
