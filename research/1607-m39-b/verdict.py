#!/usr/bin/env python3
"""The gate of M39 §6, "B's step 1", over a band-screen job (#1607).

    verdict.py JOB_DIR [--save FILE]   a table and the verdict, from the job's journal
    verdict.py --lines FILE...         the same from saved stdout lines of `band_screen`, one
                                       process a line

The gate: the four-lane kernel is at least 1.5x faster per product than the shipped loop on
#1606's traces from two families, the control reads within 1.03x, and the figure is stable across
five processes. Read here as, for a band variant:

- **ratio**: on a family, the median over the clean processes of the process's own ratio (itself
  the median over its rounds of the shipped loop's time over the variant's) is 1.5 or more;
- **control**: on every family read, the median of the control's time over the shipped loop's is
  inside [1/1.03, 1.03];
- **stable**: there are at least five clean processes, and on a family every one of them reads
  1.5 or more and within 5% of the family's median;
- the variant passes when two families or more hold both ratio and stable, and the control holds.

A clean process completed and was not flagged contaminated by the job's session verdict.
`--save` writes the clean processes' stdout lines, and the flagged ones' beside them.
"""
import collections
import gzip
import json
import statistics
import sys

GO, FAMILIES, TOLERANCE, PROCESSES, SPREAD = 1.5, 2, 1.03, 5, 0.05
UNSCREENED = ('shipped', 'control', 'shipped-by-read', 'band-portable')


def from_job(job):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged = set()
    for r in rows:
        if r['kind'] == 'stop':
            flagged |= set(r['values'].get('contamination', {}).get('flagged', {}))
    verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
    clean, dirty, dropped = [], [], collections.Counter()
    for e in (r for r in rows if r['kind'] == 'exit'):
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            reply = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError, KeyError):
            dropped['no reply'] += 1
            continue
        if verdict.get(e['digest']) in flagged:
            dropped['contaminated'] += 1
            dirty.append(reply)
        else:
            clean.append(reply)
    return clean, dirty, dropped


def decide(attempts):
    ratios = collections.defaultdict(list)
    control = collections.defaultdict(list)
    ns = collections.defaultdict(list)
    address = collections.defaultdict(set)
    shape = {}
    for a in attempts:
        for read in a['reads']:
            f = read['family']
            address[f].add(read['band_address_mod64'])
            shape[f] = read
            for name, v in read['variants'].items():
                ratios[f, name].append(v['vs_shipped'])
                control[f, name].append(v['vs_control'])
                ns[f, name].append(v['ns_per_product'])
    families = sorted({f for f, _ in ratios})
    variants = sorted({v for _, v in ratios}, key=lambda v: (v != 'shipped', v != 'control', v))
    median = {k: statistics.median(v) for k, v in ratios.items()}

    print('| Family | Products | Lanes a read | 1 lane | 2 | 3 | 4 | Cells | Band cells mod 64 |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for f in families:
        r = shape[f]
        by = r['products_by_lanes']
        print(f"| {f} | {r['products']:,} | {r['products'] / r['read_entries']:.2f} | "
              + ' | '.join(f'{100 * n / r["products"]:.1f}%' for n in by)
              + f" | {r['cells']:,} | {sorted(address[f])} |")
    print()
    print('| Variant | Family | ns/product | vs shipped | [min, max] over processes | vs control |')
    print('|---|---|--:|--:|--:|--:|')
    for v in variants:
        for f in families:
            if (f, v) not in median:
                continue
            print(f'| {v} | {f} | {statistics.median(ns[f, v]):.3f} | {median[f, v]:.3f} | '
                  f'[{min(ratios[f, v]):.3f}, {max(ratios[f, v]):.3f}] | '
                  f'{statistics.median(control[f, v]):.3f} |')

    # The control's time over the shipped loop's is 1 / vs_shipped.
    held = {f: 1 / TOLERANCE <= 1 / median[f, 'control'] <= TOLERANCE for f in families}
    control_ok = all(held.values())
    print(f'\n{len(attempts)} clean processes. Control within {TOLERANCE}x: '
          + ', '.join(f'{f} {1 / median[f, "control"]:.3f} ({"ok" if held[f] else "OUT"})'
                      for f in families))
    passing = []
    for v in variants:
        if v in UNSCREENED:
            continue
        good = []
        for f in families:
            xs = ratios.get((f, v), [])
            if not xs:
                continue
            ratio = median[f, v] >= GO
            stable = (len(xs) >= PROCESSES and min(xs) >= GO
                      and all(abs(x / median[f, v] - 1) <= SPREAD for x in xs))
            print(f'{v} on {f}: median {median[f, v]:.3f} ({"ratio ok" if ratio else "below"}), '
                  f'{len(xs)} processes, spread {min(xs) / median[f, v] - 1:+.1%} to '
                  f'{max(xs) / median[f, v] - 1:+.1%} ({"stable" if stable else "NOT stable"})')
            if ratio and stable:
                good.append(f)
        if len(good) >= FAMILIES and control_ok:
            passing.append(v)
    print(f'\nPassing ({GO}x on {FAMILIES} families, stable across {PROCESSES} processes, control '
          f'within {TOLERANCE}x): {passing if passing else "none"}')
    print('VERDICT: ' + ('pass' if passing else 'fail'))


def main():
    if sys.argv[1:2] == ['--lines']:
        attempts = [json.loads(line) for p in sys.argv[2:] for line in open(p) if line.strip()]
    else:
        attempts, dirty, dropped = from_job(sys.argv[1])
        if dropped:
            print(f'dropped: {dict(dropped)}')
        if sys.argv[2:3] == ['--save']:
            with open(sys.argv[3], 'w') as out:
                out.writelines(json.dumps(a, separators=(',', ':')) + '\n' for a in attempts)
            if dirty:
                with open(sys.argv[3].replace('.jsonl', '') + '-flagged.jsonl', 'w') as out:
                    out.writelines(json.dumps(a, separators=(',', ':')) + '\n' for a in dirty)
    decide(attempts)


if __name__ == '__main__':
    main()
