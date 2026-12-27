#!/usr/bin/env python3
"""Paired call ratios and basis digests of #2457's A/B jobs.

    ab.py [--arms DENOMINATOR,NUMERATOR] JOB_DIR...
                            each a /buildcache/bench-jobs/<id> of a job made by plan.py
                            (arms base,lane, the default) or scored.py (--arms z0,final)

Prints, a row and worker count: the pairs (a pair is one repetition of one job), the median
numerator / denominator call ratio and its range, the two medians, and whether every attempt of
both arms returned one basis digest. Exits 1 if any row's digests differ, 2 if a journal cannot be
read.
"""
import collections
import gzip
import json
import pathlib
import statistics
import sys


def attempts(job_dir):
    job_dir = pathlib.Path(job_dir)
    for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
        line = json.loads(text)
        if line.get('kind') != 'exit':
            continue
        out = gzip.open(job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz").read().decode().strip()
        try:
            reply = json.loads(out.splitlines()[-1]) if out else {}
        except ValueError:
            reply = {}
        verdict = ((line['metadata'].get('contamination') or {}).get('verdict') or {})
        yield dict(line['cell'], job=job_dir.name, reply=reply, flagged=bool(verdict.get('contaminated')))


def main():
    args = sys.argv[1:]
    den, num = 'base', 'lane'
    if args[:1] == ['--arms']:
        den, num = args[1].split(',')
        args = args[2:]
    try:
        rows = [a for d in args for a in attempts(d)]
    except OSError as error:
        print(f'ab.py: {error}', file=sys.stderr)
        return 2
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    for r in rows:
        cells[(r['instance'], r['workers'])][r['arm'].rsplit('-', 1)[-1]][(r['job'], r['rep'])] = r
    differ = False
    print(f'| Row | Workers | Pairs (flagged) | {num} / {den}, median | Range | {den} (s) | {num} (s) | Digests | Status |')
    print('|---|--:|--:|--:|---|--:|--:|---|---|')
    for (instance, workers), arms in sorted(cells.items()):
        base, lane = arms.get(den, {}), arms.get(num, {})
        call = lambda r: (r['reply'].get('call_ns') or 0) / 1e9  # noqa: E731
        pairs = [(call(lane[k]), call(base[k]), lane[k]['flagged'] or base[k]['flagged'])
                 for k in sorted(set(base) & set(lane)) if call(lane[k]) and call(base[k])]
        ratios = sorted(a / b for a, b, _ in pairs)
        digests = {(r['reply'].get('basis_sha256') or 'none')[:12] for arm in (base, lane) for r in arm.values()}
        status = {r['reply'].get('status') for arm in (base, lane) for r in arm.values()}
        differ |= len(digests) != 1
        if ratios:
            print(f"| {instance} | {workers} | {len(pairs)} ({sum(f for *_, f in pairs)}) | "
                  f"{statistics.median(ratios):.3f} | [{ratios[0]:.3f}, {ratios[-1]:.3f}] | "
                  f"{statistics.median(b for _, b, _ in pairs):.2f} | {statistics.median(a for a, _, _ in pairs):.2f} | "
                  f"{', '.join(sorted(digests))} | {', '.join(sorted(map(str, status)))} |")
        else:
            print(f"| {instance} | {workers} | 0 | – | – | – | – | {', '.join(sorted(digests))} | "
                  f"{', '.join(sorted(map(str, status)))} |")
    return int(differ)


if __name__ == '__main__':
    sys.exit(main())
