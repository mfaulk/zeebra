#!/usr/bin/env python3
"""One line per attempt of a `tools/bench-job` job of #1806's count.

    extract.py JOB_DIR [JOB_DIR ...] --arm NAME > records.jsonl

Keeps the fields `research/1798-team-idle/table.py` reads from the reply of
`m34_matrix --team-idle`, and beside them the job, the repetition, the lane the job ran on and
the harness's verdict on the attempt. By default each reply must contain team_idle.
Use --off for a matched control arm with counters disabled (#1953).
"""
import argparse
import gzip
import json
import pathlib
import sys

KEPT = ('id', 'engine', 'workers', 'call_ns', 'call_cpu_ns', 'basis_sha256', 'team_idle',
        'status', 'route', 'team')


def reply_of(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    text = gzip.open(path, 'rt', errors='replace').read().strip() if path.exists() else ''
    for candidate in (text, text.splitlines()[-1] if text else ''):
        try:
            value = json.loads(candidate)
        except ValueError:
            continue
        if isinstance(value, dict):
            return value
    return {}


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    p.add_argument('--arm', required=True)
    p.add_argument('--off', action='store_true', help='require a reply without team_idle')
    a = p.parse_args()
    missing = 0
    for job_dir in a.job_dirs:
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        arm = next(x for x in manifest['arms'] if x['name'] == a.arm)
        lane = job_dir / 'lane'
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit' or line['cell']['arm'] != a.arm:
                continue
            reply = reply_of(job_dir / 'journal', line['stdout'])
            contamination = line['metadata'].get('contamination') or {}
            verdict = contamination.get('verdict') or {}
            metrics = contamination.get('metrics') or {}
            record = {k: reply.get(k) for k in KEPT}
            record.update(
                job=job_dir.name, arm=a.arm, rep=line['cell']['rep'], commit=arm['commit'],
                binary_sha256=arm['sha256'],
                lane=lane.read_text().strip() if lane.is_file() else manifest['run']['cpus'],
                mode=contamination.get('mode'), flagged=bool(verdict.get('contaminated')),
                reasons=verdict.get('reasons'), load1=metrics.get('load1'),
                benchlock_owners=metrics.get('benchlock_owners'),
                process_wall_ns=line['metadata'].get('process_wall_ns'))
            valid = (bool(reply) and record['team_idle'] is None) if a.off else bool(record['team_idle'])
            if not valid:
                missing += 1
                print(f'{job_dir.name} {line["cell"]}: missing reply or wrong team_idle state', file=sys.stderr)
            print(json.dumps(record, sort_keys=True))
    return 1 if missing else 0


if __name__ == '__main__':
    sys.exit(main())
