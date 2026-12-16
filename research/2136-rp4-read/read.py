#!/usr/bin/env python3
"""Reads the finished jobs of #2136's bounded read.

    read.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    read.py table records.jsonl.gz                                 per job and arm: outcome, call, peak, digest
    read.py equal records.jsonl.gz                                 exit 0 if every completed arm of a row agrees

Extraction is the frontier campaign's (`../1910-frontier/records.py`), so a line carries the call clock,
the peaks, the last stage heartbeat (batches published, the batch open and for how long) and the digest.
`equal` exits 0 when the completed arms of each instance share one `digest`, 1 when two differ, and 2
when it had nothing to compare.
"""
import argparse
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('frontier_records', HERE.parent / '1910-frontier' / 'records.py')
frontier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(frontier)


def table(a):
    print('| Job | Instance | Arm | Rep | Status | Call | Peak | Flagged | Digest | Last beat |')
    print('|---|---|---|--:|---|--:|--:|---|---|---|')
    for r in sorted(frontier.load(a.records), key=lambda r: (r['job'], r['instance'], r['rep'], r['arm'])):
        beat = r.get('heartbeat') or {}
        counts = beat.get('counts') or {}
        last = (f"{counts.get('batches')} batches, `{beat.get('open_stage')}` open "
                f"{beat.get('open_stage_ns', 0) / 1e9:,.0f} s" if beat else '')
        print(f"| `{r['job']}` | {r['instance']} | {r['arm']} | {r['rep']} | {r['status']} | "
              f"{frontier.seconds(r.get('clock_ns'))} | {frontier.peak(r)} | {bool(r['flagged'])} | "
              f"`{(r.get('digest') or '')[:12]}` | {last} |")


def equal(a):
    seen = {}
    for r in frontier.load(a.records):
        if r.get('digest') and r['complete']:
            seen.setdefault(r['instance'], {}).setdefault(r['digest'], []).append(f"{r['arm']}#{r['rep']}")
    if not seen:
        print('no completed attempt with a digest', file=sys.stderr)
        return 2
    code = 0
    for instance, digests in seen.items():
        verdict = 'equal' if len(digests) == 1 else 'DIFFER'
        code = code or (0 if len(digests) == 1 else 1)
        print(f'{instance}: {verdict}', *(f'{d[:12]} <- {", ".join(arms)}' for d, arms in digests.items()))
    return code


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    for name in ('table', 'equal'):
        sub.add_parser(name).add_argument('records')
    a = p.parse_args()
    if a.cmd == 'extract':
        frontier.extract(a)
        return 0
    return {'table': table, 'equal': equal}[a.cmd](a) or 0


if __name__ == '__main__':
    sys.exit(main())
