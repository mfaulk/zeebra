"""Check the laptop census and bound larger rows from the M43 operator counts."""
import gzip
import json
from pathlib import Path
from statistics import median
import sys

here = Path(__file__).resolve().parent
cases = {'wide64/conv-katsura-12': (12, 2048), 'wide64/conv-katsura-13': (13, 4096),
         'wide64/conv-katsura-14': (14, 8192), 'goldilocks/pt-poseidon2-rf2-rp3-s0': (12, 16807)}
archive = {}
repetitions = {name: set() for name in cases}


def require(ok, name):
    if not ok:
        raise ValueError(name)


with gzip.open(here.parent / '1845-v-adoption/records.jsonl.gz') as src:
    for r in map(json.loads, src):
        name = r['instance']
        if name not in cases or r['arm'] != 'z0' or r['workers'] != 16:
            continue
        n, d = cases[name]
        require(r['rep'] not in repetitions[name], name)
        repetitions[name].add(r['rep'])
        f = r['fglm']
        require(r['commit'] == '9b61b17146f98443ad2b1c0fb4346b9183c4b0ba'
                and r['complete'] and not r['flagged'] and f['route'] == 'Wiedemann'
                and f['quotient_dimension'] == d and f['operator_columns'] == n*d
                and f['operators_built'] == 1 and f['normal_form_calls'] == 0, name)
        counts = (f['operator_entries'], f['operator_cells'], f['operator_bytes'])
        require(counts == archive.setdefault(name, counts), name)

for name, (n, d) in cases.items():
    entries, cells, size = archive[name]
    require(repetitions[name] == set(range(5 if n == 12 and d == 2048 else 3)), name)
    require(0 < entries <= cells and 0 < size <= 24*d + 16*entries, name)
    floor = entries * (4*n + 8)
    print(name, entries, cells, size, floor, f'<= {size/(floor+size):.2%}')

with open(sys.argv[1] if len(sys.argv) > 1 else here / 'runs.jsonl') as src:
    rows = list(map(json.loads, src))
require([r['name'] for r in rows] == ['off', 'k12', 'rp2', 'k13'], 'incomplete ladder')
for r in rows:
    name = r['name']
    d = r['d']
    require(r['standard'] + r['readable'] + r['missing'] == d and
            (r['missing'] > 0) == (name == 'off'), name)
    require(r['route'] == 'Wiedemann' and r['peak'] >= r['operator'] > 0, name)
    if name == 'off':
        require((d, r['standard'], r['readable'], r['missing']) == (4, 2, 1, 1), name)
        continue  # tiny control, below timer resolution
    require(0 < r['used_terms'] <= r['tail_terms'] and
            r['operator'] + r['used_terms'] * r['term_bytes'] <= r['peak'], name)
    require(r['operator'] <= 24*d + 16*r['used_terms'] and
            0 < r['dense'] <= r['readable'] and d*r['dense'] <= r['cells'], name)
    if name.startswith('k'):
        require(archive['wide64/conv-katsura-' + name[1:]] ==
                (r['used_terms'], r['cells'], r['operator']), name)
    print(name, d, r['standard'], f"{r['standard']/d:.2%}", r['dense'],
          r['operator'], r['tail_terms'] * r['term_bytes'], r['used_terms'] * r['term_bytes'],
          r['peak'], f"{r['operator']/r['peak']:.2%}")
    for key in ['forward', 'transpose', 'dense_ns']:
        ns = r[key]
        if not ns and key == 'dense_ns' and not r['dense']:
            continue
        require(len(ns) == 7 and min(ns) > 0, name)
        cells = d*r['dense'] if key == 'dense_ns' else r['cells']
        print(key, round(median(ns)/cells, 3) if cells else '-', 'ns/cell')
