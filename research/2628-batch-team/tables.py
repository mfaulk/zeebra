#!/usr/bin/env python3
"""#2628: records, ledger and tables of the select-and-setup A/B.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...                 # child wall spent, in seconds
    tables.py tables records.jsonl.gz...        # markdown

A record is one attempt, as `research/2443-census/tables.py` writes it, with the reply's
`remainder_stages` kept. Arms are `<group>-z0` and `<group>-cand`; a pair is the two arms of one
repetition of one cell inside one job, on the engine's `call_ns`, and the peak is the solver's
`call_peak_rss_bytes`. Flagged or incomplete attempts are left out with their pair.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('census_2443', HERE.parent / '2443-census' / 'tables.py')
census = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(census)
census.KEEP = census.KEEP + ('remainder_stages',)
REMAINDER = ('selection_ns', 'criteria_ns', 'elimination_setup_ns', 'elimination_settle_ns')


def read(paths):
    out = []
    for path in paths:
        with gzip.open(path, 'rt') as f:
            out += [json.loads(line) for line in f]
    return out


def pairs(records):
    """(group, row, workers) -> [(z0 record, cand record)], clean pairs only."""
    by = collections.defaultdict(dict)
    for r in records:
        group, arm = r['arm'].rsplit('-', 1)
        by[(r['job'], group, r['instance'], r['workers'], r['rep'])][arm] = r
    out = collections.defaultdict(list)
    for (job, group, row, workers, rep), arms in sorted(by.items()):
        z, c = arms.get('z0'), arms.get('cand')
        ok = lambda r: r and not r['flagged'] and (r.get('reply') or {}).get('status') == 'complete'  # noqa: E731
        if ok(z) and ok(c):
            out[(group, row, workers)].append((z, c))
    return out


def geo(xs):
    return math.exp(statistics.fmean(math.log(x) for x in xs))


def tables(records):
    lines = ['| Group | Row | Workers | Pairs | Z0 median (s) | cand median (s) | cand ÷ Z0, median pair | range | '
             'peak ratio, median pair | max | digests |', '|---|---|--:|--:|--:|--:|--:|---|--:|--:|---|']
    for (group, row, workers), ps in sorted(pairs(records).items()):
        call = lambda r: r['reply']['call_ns'] / 1e9  # noqa: E731
        peak = lambda r: r['reply']['call_peak_rss_bytes']  # noqa: E731
        ratios = [call(c) / call(z) for z, c in ps]
        peaks = [peak(c) / peak(z) for z, c in ps]
        digests = {r['reply']['basis_sha256'] for p in ps for r in p}
        lines.append(f'| {group} | `{row}` | {workers} | {len(ps)} | {statistics.median(call(z) for z, _ in ps):.3f} | '
                     f'{statistics.median(call(c) for _, c in ps):.3f} | {statistics.median(ratios):.3f} | '
                     f'{min(ratios):.3f}–{max(ratios):.3f} | {statistics.median(peaks):.3f} | {max(peaks):.3f} | '
                     f'{"one" if len(digests) == 1 else len(digests)} `{sorted(digests)[0][:12]}` |')
    staged = [(k, ps) for k, ps in sorted(pairs(records).items()) if ps[0][0]['reply'].get('remainder_stages')]
    if staged:
        lines += ['', '| Row | Workers | Clock | Z0 median (s) | cand median (s) | saved (s) |', '|---|--:|---|--:|--:|--:|']
        for (group, row, workers), ps in staged:
            for key in REMAINDER:
                zs = statistics.median(z['reply']['remainder_stages'][key] / 1e9 for z, _ in ps)
                cs = statistics.median(c['reply']['remainder_stages'][key] / 1e9 for _, c in ps)
                lines.append(f'| `{row}` | {workers} | `{key}` | {zs:.3f} | {cs:.3f} | {zs - cs:.3f} |')
    flagged = [r for r in records if r['flagged']]
    lines += ['', f'{len(records)} attempts, {len(flagged)} flagged'
              + ''.join(f'\n- `{r["attempt"]}` {r["arm"]} {r["instance"]} w={r["workers"]}: {"; ".join(r["reasons"])}'
                        for r in flagged)]
    return '\n'.join(lines) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    e.add_argument('--exclude', action='append', help='START,END: flag every attempt overlapping the window')
    e.add_argument('--exclude-reason', default='another session ran on the bench CPUs')
    led = sub.add_parser('ledger')
    led.add_argument('job_dirs', nargs='*')
    t = sub.add_parser('tables')
    t.add_argument('records', nargs='+')
    a = p.parse_args()
    if a.command == 'extract':
        census.extract(a)
    elif a.command == 'ledger':
        census.ledger(a)
    else:
        sys.stdout.write(tables(read(a.records)))


if __name__ == '__main__':
    main()
