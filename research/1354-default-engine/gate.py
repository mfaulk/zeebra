#!/usr/bin/env python3
"""D's adoption gate (plan §6) as a table, from `bench-job report --json` of the kernel and panel jobs.

    tools/bench-job report <job> --json --baseline conventional --bound 1.02 > kernel.json
    gate.py kernel.json panel.json

A row is an instance at a worker count. Time: the paired median of default / conventional is at
most 1.02. RSS: the ratio of median solver peaks is at most 1.10, else the row is listed. Digests:
one per instance across both arms and both counts. A row conventional F4 does not complete has no
ratio and is listed with what each arm did. Exit 1 if a time or digest clause fails.
"""
import collections
import json
import sys

TIME, RSS = 1.02, 1.10


def rows(report):
    cells = {(c['instance'], c['workers'], c['arm']): c for c in report['cells']}
    ratios = {(r['instance'], r['workers']): r for r in report['ratios'] if r['arm'] == 'default'}
    outcomes = collections.defaultdict(collections.Counter)
    for s in report['selection']:
        outcomes[(s['instance'], s['workers'], s['arm'])][s['status']] += 1
    for instance, workers in sorted({(i, w) for i, w, _ in outcomes}):
        d, c = (cells.get((instance, workers, arm)) for arm in ('default', 'conventional'))
        did = {arm: ', '.join(f'{n} {k}' for k, n in sorted(outcomes[(instance, workers, arm)].items()))
               for arm in ('default', 'conventional')}
        yield dict(instance=instance, workers=workers, default=d, conventional=c,
                   ratio=ratios.get((instance, workers)), did=did,
                   digests=len(report['digests'].get(instance, [])))


def main():
    failed = False
    print('| row | workers | default ms | conventional ms | time ratio (95%) | RSS MiB | RSS ratio | digests | verdict |')
    print('|---|--:|--:|--:|---|---|--:|--:|---|')
    for path in sys.argv[1:]:
        for r in rows(json.load(open(path))):
            d, c, ratio, notes = r['default'], r['conventional'], r['ratio'], []
            if r['digests'] > 1:
                notes.append('FAIL: digests differ')
                failed = True
            if ratio is None:
                notes.append(f"listed: default {r['did']['default']}; conventional {r['did']['conventional']}")
                time = '-'
            else:
                time = f"{ratio['median']:.3f} ({ratio['lo']:.3f}-{ratio['hi']:.3f})"
                if ratio['median'] > TIME:
                    notes.append('FAIL: time')
                    failed = True
            rss = '-'
            if d and c and d['rss_mib'] and c['rss_mib']:
                rss = f"{d['rss_mib'] / c['rss_mib']:.3f}"
                if d['rss_mib'] / c['rss_mib'] > RSS:
                    notes.append('listed: RSS')
            ms = lambda cell: f"{cell['wall_ms']:.1f}" if cell else '-'
            mib = lambda cell: f"{cell['rss_mib']:.0f}" if cell and cell['rss_mib'] else '-'
            print(f"| {r['instance']} | {r['workers']} | {ms(d)} | {ms(c)} | {time} | {mib(d)} / {mib(c)} "
                  f"| {rss} | {r['digests']} | {'; '.join(notes) or 'pass'} |")
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
