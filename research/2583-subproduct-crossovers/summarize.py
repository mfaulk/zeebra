import sys, glob, re, collections, statistics
# usage: summarize.py <glob> ; prints per field/sweep/n: median, min, max speedup over runs
data = collections.defaultdict(list)
for path in sorted(glob.glob(sys.argv[1])):
    field = sweep = None
    for line in open(path):
        if line.startswith('## '): field = line[3:].strip()
        elif line.startswith('interpolation:'): sweep = 'interp'
        elif line.startswith('multipoint evaluation'): sweep = 'eval'
        elif line.startswith('from_zeros:'): sweep = 'from_zeros'
        elif line.startswith('|') and not line.startswith('|-') and 'log2' not in line:
            cols = [c.strip() for c in line.strip().strip('|').split('|')]
            n = int(cols[1]); a = float(cols[2]); b = float(cols[3])
            data[(field, sweep, n)].append(a / b)
cur = None
for (field, sweep, n), v in sorted(data.items()):
    if (field, sweep) != cur:
        cur = (field, sweep); print(f"\n{field} / {sweep}  (speedup = other/tree; runs={len(v)})")
    print(f"  n={n:6d}  med {statistics.median(v):5.2f}  min {min(v):5.2f}  max {max(v):5.2f}")
