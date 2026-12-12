"""#1792: per-row forward-pass totals for the shipped small lane, the u16-cell byte lane and the
pair-share rule. Usage: python3 rule.py THRESHOLD read-*.jsonl.gz ...

A batch takes the byte lane when its pair rows, those below the reducer block, are at least
THRESHOLD of its rows. `oracle` takes the faster arm on every batch."""
import collections, gzip, json, statistics as st, sys

threshold = float(sys.argv[1])
times = collections.defaultdict(list)
batch = {}
for path in sys.argv[2:]:
    with (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)) as f:
        for line in f:
            d = json.loads(line)['result']
            name = d['archive'].split('/')[-1].replace('.zmat', '').replace('gf31__', '')
            times[(name, f"{d['arm']}@{d['dense_percent']}")].append(d['forward_seconds'])
            batch[name] = d
rows = collections.defaultdict(collections.Counter)
for name, d in batch.items():
    lane = st.median(times[(name, 'lane@25')])
    byte = st.median(times[(name, 'byte16@10')])
    share = (d['rows'] - d['split']) / d['rows']
    c = rows[name.split('__')[0]]
    c['lane'] += lane
    c['byte16'] += byte
    c['rule'] += byte if share >= threshold else lane
    c['oracle'] += min(lane, byte)
for row, c in sorted(rows.items()):
    print(f"{row:22s} lane {c['lane']:8.3f}  byte16 {c['byte16']:8.3f}  rule {c['rule']:8.3f}  "
          f"oracle {c['oracle']:8.3f}  lane/byte16 {c['lane'] / c['byte16']:.3f}  lane/rule {c['lane'] / c['rule']:.3f}")
