import gzip, json, sys
want = sys.argv[2:]
for line in gzip.open(sys.argv[1], 'rt'):
    r = json.loads(line)
    if r['arm'] in ('grobx-gb',) and r['workers'] == 32 and any(w in r['instance'] for w in want):
        print(r['job'], r['instance'], r['rep'], 'clock', round((r.get('clock_ns') or 0) / 1e9, 2),
              'wall', round((r.get('process_wall_ns') or 0) / 1e9, 1), 'khz', r.get('median_khz'),
              'rest', r.get('rest_load'), 'load1', r.get('load1'), r.get('mode'), 'peak', r.get('peak_bytes'))
