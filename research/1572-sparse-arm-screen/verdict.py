#!/usr/bin/env python3
"""The go rule of M38 §6, "S's step 1", over a sparse-arm screen job (#1572).

    verdict.py JOB_DIR          a table and the verdict, from the job's journal
    verdict.py --lines FILE...  the same from saved stdout lines of `sparse_arm_screen`, one
                                attempt a line

Each attempt's last stdout line is the harness's JSON. Per family and variant, the figure is the
median over the attempts that completed and were not flagged contaminated of the attempt's own
ratio (itself a median over its rounds), with the least and greatest attempt beside it. A variant
passes at 1.25x or more against the shipped loop on every family, two at least, with the control's
time within 1.03x of the shipped loop's on every family.
"""
import collections
import gzip
import json
import statistics
import sys

GO, TOLERANCE = 1.25, 1.03


def from_job(job):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged = set()
    for r in rows:
        if r['kind'] == 'stop':
            flagged |= set(r['values'].get('contamination', {}).get('flagged', {}))
    verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
    out, dropped = [], collections.Counter()
    for e in (r for r in rows if r['kind'] == 'exit'):
        if verdict.get(e['digest']) in flagged:
            dropped['contaminated'] += 1
            continue
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            out.append(json.loads(text.splitlines()[-1]))
        except (OSError, ValueError, IndexError, KeyError):
            dropped['no reply'] += 1
    return out, dropped


def decide(attempts):
    ratios = collections.defaultdict(list)
    control = collections.defaultdict(list)
    ns = collections.defaultdict(list)
    for a in attempts:
        for read in a['reads']:
            for name, v in read['variants'].items():
                ratios[read['family'], name].append(v['vs_shipped'])
                control[read['family'], name].append(v['vs_control'])
                ns[read['family'], name].append(v['ns_per_entry'])
    families = sorted({f for f, _ in ratios})
    variants = sorted({v for _, v in ratios}, key=lambda v: (v != 'shipped', v != 'control', v))
    print('| Variant | ' + ' | '.join(
        f'{f} ns/entry | {f} vs shipped | {f} [min, max] | {f} vs control' for f in families) + ' |')
    print('|---|' + '--:|--:|--:|--:|' * len(families))
    median = {k: statistics.median(v) for k, v in ratios.items()}
    for v in variants:
        cells = []
        for f in families:
            if (f, v) in median:
                cells += [f'{statistics.median(ns[f, v]):.3f}', f'{median[f, v]:.3f}',
                          f'[{min(ratios[f, v]):.3f}, {max(ratios[f, v]):.3f}]',
                          f'{statistics.median(control[f, v]):.3f}']
            else:
                cells += ['–', '–', '–', '–']
        print(f'| {v} | ' + ' | '.join(cells) + ' |')
    within = all(1 / TOLERANCE <= 1 / median[f, 'control'] <= TOLERANCE for f in families)
    # grobx-band is a different traversal order (four rows per pivot read), reported only.
    passing = [v for v in variants if v not in ('shipped', 'control', 'grobx-band')
               and len(families) >= 2
               and all(median.get((f, v), 0) >= GO for f in families)]
    print(f'\n{len(attempts)} attempts. Control within {TOLERANCE}x on every family: {within}. '
          f'Passing at {GO}x: {passing if within else "none (control out of tolerance)"}')


def main():
    if sys.argv[1:2] == ['--lines']:
        attempts = [json.loads(line) for p in sys.argv[2:] for line in open(p) if line.strip()]
    else:
        attempts, dropped = from_job(sys.argv[1])
        if dropped:
            print(f'dropped: {dict(dropped)}')
    decide(attempts)


if __name__ == '__main__':
    main()
