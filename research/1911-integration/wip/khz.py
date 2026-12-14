import gzip, json, sys, statistics, collections
by = collections.defaultdict(list)
for line in gzip.open(sys.argv[1], 'rt'):
    r = json.loads(line)
    if len(sys.argv) > 2 and not any(w in r['instance'] for w in sys.argv[2:]):
        continue
    by[(r['job'], r['instance'], r['arm'], r['workers'])].append(r)
for k, rs in sorted(by.items()):
    khz = [r['median_khz'] for r in rs if r.get('median_khz')]
    clk = [r['clock_ns'] / 1e9 for r in rs if r.get('clock_ns')]
    rest = [r['rest_load'] for r in rs if r.get('rest_load') is not None]
    print(*k, len(rs), 'clock', round(statistics.median(clk), 2) if clk else None,
          'khz', round(statistics.median(khz) / 1e6, 2) if khz else None,
          'rest', round(statistics.median(rest), 1) if rest else None)
