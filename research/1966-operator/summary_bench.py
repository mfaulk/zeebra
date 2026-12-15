"""Tabulate the bench-stage rows: operator share of peak and the implicit product's cost."""
import json
from pathlib import Path
import sys

path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / 'bench-runs.jsonl'
print('| Row | D | Unit columns | Operator bytes | Peak extra heap | Share | '
      'Product | Stored ns/cell | Implicit ns/term | Implicit / stored |')
print('|---|---:|---:|---:|---:|---:|---|---:|---:|---:|')
for r in map(json.loads, path.open()):
    if 'transpose_1_ns' not in r:
        if r['missing'] == 0 and not r['equal']:
            raise ValueError(r['name'])
        continue
    d, cells, terms = r['d'], r['cells'], r['used_terms']
    head = (f"| {r['name']} | {d:,} | {r['standard'] / d:.2%} | {r['operator']:,} | "
            f"{r['peak']:,} | {r['operator'] / r['peak']:.2%} |")
    for key in ('forward_ns', 'transpose_1_ns', 'transpose_8_ns', 'transpose_16_ns'):
        stored, implicit = r[key]
        label = key.removesuffix('_ns').replace('_', ' ')
        print(f"{head} {label} | {stored / cells:.3f} | {implicit / terms:.3f} | "
              f"{implicit / stored:.2f} |")
        head = '| | | | | | |'
