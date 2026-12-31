#!/usr/bin/env python3
"""Per-batch rows of the attempts the 9x9 model reads, from the replies kept in bench-job journals.

    extract.py [--jobs-root /buildcache/bench-jobs] > batches.json

One object per attempt: job, arm, instance, status, call wall, peak RSS, the heartbeat's counts, and
every batch's degree, shape, input entries, clocks, live peak and pending pairs.
"""
import argparse
import gzip
import json
import pathlib
import sys

# (job, arm, instance, what it is)
ATTEMPTS = [
    ('1e9ebd9a3940', 'zeebra-on', 'babybear/bilinear-9x9-s1', 'M44 9x9, ranked cascade, 7e10f19d, stopped at 14,344 s'),
    ('0484d60c164e', 'zeebra-on', 'babybear/bilinear-8x8-s1', 'M44 8x8, ranked cascade, 7e10f19d'),
    ('e6f76c67ad8c', 'b8-base', 'babybear/bilinear-8x8-s1', 'M46 C dev pair, main 0c7f205a, no second lane'),
    ('e6f76c67ad8c', 'b8-lane', 'babybear/bilinear-8x8-s1', 'M46 C dev pair, second lane 17ea5556'),
    ('eac997891b5c', 'b8', 'babybear/bilinear-8x8-s1', 'M48 N, v0.12.0 8c8b6836'),
    ('eac997891b5c', 'b9', 'babybear/bilinear-9x9-s1', 'M48 N probe, v0.12.0 8c8b6836, 1,500 s wall'),
]
KEYS = ('degree', 'rows', 'columns', 'reducer_rows', 'selected', 'matrix_entries', 'symbolic_ns', 'elimination_ns',
        'bookkeeping_ns', 'wall_ns', 'peak_live_bytes', 'pending', 'completed')


def find_batches(obj):
    if isinstance(obj, list) and obj and isinstance(obj[0], dict) and 'degree' in obj[0] and 'wall_ns' in obj[0]:
        return obj
    for v in (obj.values() if isinstance(obj, dict) else obj if isinstance(obj, list) else ()):
        got = find_batches(v)
        if got:
            return got
    return None


def attempts(root):
    for job, arm, instance, what in ATTEMPTS:
        journal = root / job / 'journal'
        if not journal.exists():
            print(f'{job}: no journal under {root}', file=sys.stderr)
            continue
        for line in (journal / 'journal.jsonl').read_text().splitlines():
            x = json.loads(line)
            cell = x.get('cell') or {}
            if x.get('kind') != 'exit' or cell.get('arm') != arm or cell.get('instance') != instance:
                continue
            r = json.loads(gzip.open(journal / 'blobs' / f"{x['stdout']}.gz", 'rt').read() or 'null') or {}
            meta = x.get('metadata') or {}
            yield dict(job=job, arm=arm, instance=instance, what=what, rep=cell.get('rep'),
                       status=r.get('status'), stop=r.get('stop_class') or r.get('error'),
                       call_ns=r.get('call_ns'), main_ns=r.get('main_ns'), call_cpu_ns=r.get('call_cpu_ns'),
                       peak_rss_bytes=r.get('peak_rss_bytes') or r.get('call_peak_rss_bytes'),
                       cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                       contaminated=((meta.get('contamination') or {}).get('verdict') or {}).get('contaminated'),
                       reasons=((meta.get('contamination') or {}).get('verdict') or {}).get('reasons'),
                       median_khz=((meta.get('contamination') or {}).get('metrics') or {}).get('median_khz'),
                       heartbeat={k: (meta.get('heartbeat') or {}).get(k)
                                  for k in ('counts', 'elapsed_ns', 'open_stage', 'open_stage_ns', 'published_ns')},
                       batches=[{k: b.get(k) for k in KEYS} for b in (find_batches(r) or [])])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--jobs-root', default='/buildcache/bench-jobs', type=pathlib.Path)
    a = p.parse_args()
    print(json.dumps(list(attempts(a.jobs_root)), indent=0))


if __name__ == '__main__':
    main()
