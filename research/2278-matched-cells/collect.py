#!/usr/bin/env python3
"""Each attempt of the named `bench-job` jobs as one JSON line: the runner's reply as printed, with
the job, attempt id, verdict, contamination verdict, process wall and the harness's peak, then the
job's stop record.

    collect.py JOB_ID... [--root /buildcache/bench-jobs] > records/<name>.jsonl
"""
import argparse
import gzip
import json
import pathlib


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.decompress(path.read_bytes()).decode() if path.is_file() else ''


def lines(job, root):
    journal = root / job / 'journal'
    verdicts, out = {}, []
    entries = [json.loads(line) for line in (journal / 'journal.jsonl').read_text().splitlines()]
    for e in entries:
        if e['kind'] == 'verdict':
            verdicts[e['exit_digest']] = e['status']
    for e in entries:
        if e['kind'] == 'exit':
            meta, text = e['metadata'], blob(journal, e['stdout'])
            try:
                record = json.loads(text)
            except ValueError:
                record = None
            out.append(dict(
                job=job, attempt=meta['attempt_id'], cell=e['cell'], verdict=verdicts.get(e['digest']),
                contamination=meta.get('contamination'), process_wall_ns=meta.get('process_wall_ns'),
                observed_peak_rss_bytes=meta.get('observed_peak_rss_bytes'),
                solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'), exit=meta.get('exit'),
                stop=meta.get('stop'), heartbeat=meta.get('heartbeat'), binary_sha256=meta.get('binary_sha256'),
                argv=meta.get('argv'), record=record, stdout=None if record is not None else text[-4000:]))
        elif e['kind'] == 'stop':
            out.append(dict(job=job, stop=e['values']))
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('jobs', nargs='+')
    p.add_argument('--root', type=pathlib.Path, default=pathlib.Path('/buildcache/bench-jobs'))
    a = p.parse_args()
    for job in a.jobs:
        for line in lines(job, a.root):
            print(json.dumps(line, sort_keys=True))


if __name__ == '__main__':
    main()
