"""Validate the complete panel and print paired speedups, wide time / slim time."""
import gzip
import json
from pathlib import Path
from statistics import median
import sys

here = Path(__file__).resolve().parent
pins = json.loads((here.parent / '1566-m38-g/gf65521-digests.json').read_text())
with gzip.open(here.parent / '1566-m38-g/gf65521.jsonl.gz') as f:
    bases = {r['instance'].split('/')[1] + '@gf65521': r['digest']
             for r in map(json.loads, f) if r['arm'] == 'zeebra-cli'}
names = list(pins) + ['katsura-12@babybear', 'mq-full-12-s0@babybear']
with open(sys.argv[1] if len(sys.argv) > 1 else here / 'runs.jsonl') as f:
    rows = list(map(json.loads, f))
data = {(r['name'], r['rep'], r['arm']): r for r in rows}
if len(rows) != 52 or len(data) != len(rows):
    raise ValueError('missing or duplicate attempts')
for name in names:
    arms = ['stock', 'scalar', 'slim'] if name in pins else ['stock', 'slim']
    attempts = [data[name, rep, arm] for rep in range(1, 4) for arm in arms]
    if name in pins:
        check = data[name, 0, 'verify']
        attempts.append(check)
        samples = check['replay']
        if len(samples) != (0 if name.startswith('noon-') else 4):
            raise ValueError('unexpected sample count')
        for cols, products, wide, slim, indices, a, b in samples:
            if not (0 < cols <= check['columns'] <= 2**32 and products >= 250000 and 0 <= indices < slim
                    and wide - indices == 2 * (slim - indices) and min(a, b) > 0):
                raise ValueError('bad replay')
        if samples:
            print(name, 'replay', len(samples), 'products', sum(s[1] for s in samples),
                  'bytes', sum(s[2] for s in samples), sum(s[3] for s in samples),
                  'ratio', round(sum(s[5] for s in samples) / sum(s[6] for s in samples), 3))
    expected = pins[name]['normalized_input_digest'] if name in pins else attempts[0]['input']
    for r in attempts:
        band = attempts[0]['band'] if name not in pins or r['arm'] == 'stock' else 0
        if (r['band'] != band or (r['rep'] and r['replay'])
                or r['input'] != expected or r['columns'] != attempts[0]['columns']
                or not r['digest'] or r['digest'] != bases.setdefault(name, r['digest'])
                or r['route'] != attempts[0]['route'] or min(r['ns'], r['elimination']) <= 0):
            raise ValueError(name)
    print(name, attempts[0]['route'], 'band', [r['band'] for r in attempts[:len(arms)]])
    for key in ['ns', 'elimination']:
        values = {a: [data[name, i, a][key] for i in range(1, 4)] for a in arms}
        print(key, [round(median(v)/1e9, 4) for v in values.values()],
              [round(median(x/y for x, y in zip(values[a], values['slim'])), 3) for a in arms[:-1]])
