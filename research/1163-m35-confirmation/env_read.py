import gzip, json, sys
d = '/buildcache/bench-jobs/' + sys.argv[1]
for line in open(d + '/journal/journal.jsonl'):
    r = json.loads(line)
    if r.get('kind') != 'exit':
        continue
    c = r['cell']
    out = gzip.open(f"{d}/journal/blobs/{r['stdout']}.gz", 'rt').read().strip().splitlines()
    try:
        o = json.loads(out[-1])
    except Exception:
        o = {'raw': out[-1:] if out else None}
    rss = (r.get('metadata') or {}).get('peak_rss_bytes') or o.get('peak_rss_bytes')
    print(c['arm'], c['instance'], c['rep'], o.get('status') or o.get('outcome'),
          round((o.get('call_ns') or 0) / 1e9, 2), str(o.get('error'))[:70],
          (o.get('basis_sha256') or o.get('digest') or '')[:12], rss and rss >> 20)
