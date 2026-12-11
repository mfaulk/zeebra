"""stages.py records.jsonl ROW: median seconds per stage counter, per arm."""
import json
import statistics
import sys

recs = [json.loads(line) for line in open(sys.argv[1]) if json.loads(line)['id'] == sys.argv[2]]
arms = sorted({r['label'] for r in recs})
keys = [k for k, v in recs[0]['reply']['counters'].items() if k.endswith('_ns')]
print('| counter | ' + ' | '.join(arms) + ' |')
print('|---|' + '--:|' * len(arms))
for k in keys + ['call_ns']:
    cells = []
    for a in arms:
        vals = [(r['reply']['counters'].get(k) if k != 'call_ns' else r['reply']['call_ns'])
                for r in recs if r['label'] == a]
        cells.append(f'{statistics.median(vals) / 1e9:.2f}')
    print(f'| {k} | ' + ' | '.join(cells) + ' |')
