#!/usr/bin/env python3
"""Read discovery jobs and say which rung of each ladder may run next (#1732).

    ladder.py REPORT.json [REPORT.json ...] [--records OUT.jsonl] [--next]

Each REPORT is `tools/bench-job report <job> --json`. A ladder is the campaign rows of one family
at one field (same issue, field and id with its numbers masked), ordered by role and then by
variables and equations. Plan §5's promotion rule: a rung may run when the rung below it completed
at 8 workers with at least 4x headroom in wall and in memory under the discovery tier. A later
report's attempt replaces an earlier one of the same row, worker count and arm. `--next` prints
two lines of comma-separated ids and nothing else: the rungs to run at 1 and 8 workers, then the
rungs to run at 8 only, because the rung below had no such headroom at one worker (or the rung's
own one-worker attempt already ran and its 8-worker one did not).
"""
import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_manifest as campaign  # noqa: E402

ROLES = ('smoke', 'control', 'initial', 'next', 'stretch', 'separate')
SCORED = (1443, 1449, 1450, 1451, 1731, 1746)
HEADROOM = 4
PROMOTION_WORKERS = 8
WORKSTATION_SECONDS, WORKSTATION_BYTES = 60, 8 * 2**30


def name(row):
    base, _, field = row['id'].partition('@')
    return f"{field or row['source']['kind']}/{base}"


def ladder_key(row):
    base, _, field = row['id'].partition('@')
    return (row['issue'], field or row['identity']['characteristic'], row['task'],
            re.sub(r'\d+', '#', base))


def attempts(reports):
    """{(instance, workers): record}, the last report winning."""
    out = {}
    for path in reports:
        report = json.loads(pathlib.Path(path).read_text())
        rss = {(c['instance'], c['workers'], c['arm']): c['rss_mib'] for c in report['cells']}
        for s in report['selection']:
            if s['status'] == 'not-run':  # a cancelled job's last attempt is no observation
                continue
            key = (s['instance'], s['workers'])
            mib = rss.get((s['instance'], s['workers'], s['arm']))
            out[key] = dict(
                job=s['attempt'].split(':')[0], attempt=s['attempt'], arm=s['arm'],
                status=s['status'], outcome=s['campaign']['class'],
                reason=s['campaign']['reason'] or s['reason'], limit=s['campaign']['limit'],
                wall_s=None if s['completion_ms'] is None else s['completion_ms'] / 1000,
                censored_s=None if s['censored_at_ms'] is None else s['censored_at_ms'] / 1000,
                rss_bytes=None if mib is None else int(mib * 2**20))
    return out


def has_headroom(a, tier):
    return (a is not None and a['wall_s'] is not None and a['rss_bytes'] is not None
            and a['wall_s'] * HEADROOM <= tier['wall_seconds']
            and a['rss_bytes'] * HEADROOM <= tier['rss_bytes'])


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('reports', nargs='+')
    p.add_argument('--records')
    p.add_argument('--next', action='store_true')
    a = p.parse_args()
    m = json.loads(campaign.MANIFEST.read_text())
    tier = m['tiers']['discovery']
    seen = attempts(a.reports)
    ladders = {}
    for row in m['rows']:
        if row['issue'] in SCORED and row['role'] in ROLES:
            ladders.setdefault(ladder_key(row), []).append(row)
    records, runnable, eight_only = [], [], []
    for key in sorted(ladders, key=str):
        rungs = sorted(ladders[key], key=lambda r: (ROLES.index(r['role']), r['identity']['variables'],
                                                    r['identity']['equations'], r['id']))
        open_ = one_open = True  # the first rung of a ladder needs no rung below it
        for row in rungs:
            by_workers = {w: seen.get((name(row), w)) for w in (1, PROMOTION_WORKERS)}
            ran = any(by_workers.values())
            one = by_workers[1]
            # A row no count completed is a frontier entry, not a workstation row; one that timed
            # out at one worker and completed at 8 took more than the tier's wall there.
            completed = any(x and x['wall_s'] is not None for x in by_workers.values())
            workstation = None if not ran else completed and bool(
                (one and (one['wall_s'] or one['censored_s'] or 0) >= WORKSTATION_SECONDS)
                or any(x and x['rss_bytes'] is not None and x['rss_bytes'] >= WORKSTATION_BYTES
                       for x in by_workers.values()))
            state = 'ran' if ran else ('runnable' if open_ and row.get('tier') in ('default', 'discovery')
                                       else 'selected-tier' if open_ else 'held')
            if state == 'runnable':
                (runnable if one_open else eight_only).append(row['id'])
            elif ran and by_workers[PROMOTION_WORKERS] is None and row.get('tier') in ('default', 'discovery'):
                eight_only.append(row['id'])
            records.append(dict(id=row['id'], issue=row['issue'], role=row['role'], task=row['task'],
                                split=row.get('split'), tier=row.get('tier'), state=state,
                                variables=row['identity']['variables'],
                                equations=row['identity']['equations'],
                                workstation=workstation, attempts=by_workers))
            # Only a rung that ran with headroom opens the next; a runnable one holds it this stage.
            open_ = ran and has_headroom(by_workers[PROMOTION_WORKERS], tier)
            one_open = ran and has_headroom(by_workers[1], tier)
    if a.records:
        pathlib.Path(a.records).write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in records))
    if a.next:
        print(','.join(runnable))
        print(','.join(eight_only))
        return
    for r in records:
        cells = []
        for w, x in r['attempts'].items():
            if x is None:
                cells.append(f'w{w}: -')
            elif x['wall_s'] is not None:
                cells.append(f"w{w}: {x['wall_s']:.1f}s {x['rss_bytes'] / 2**30:.2f}G")
            else:
                cells.append(f"w{w}: {x['outcome']} ({x['reason'] or x['status']})")
        flag = {True: 'WS', False: '', None: ''}[r['workstation']]
        print(f"{r['state']:13} {r['role']:8} {r['id']:44} {'  '.join(cells)} {flag}")


if __name__ == '__main__':
    main()
