#!/usr/bin/env python3
"""The stage shares of M43 package N's 32-worker attribution (#1898), and the go rule per term.

    shares.py records.jsonl.gz > shares.md

The records are `research/1843-l-adoption/tables.py extract`'s, one line an attempt. A sample is
an attempt that completed and that its job's mode did not flag. A share has two readings, both
declared before the read (the note's §1.3): **inside** is the median over staged attempts of
stage ÷ that attempt's own call; **against the call** is the stage's median seconds ÷ the median
unstaged call of the same cell. A term meets a threshold only when both readings do.
"""
import collections
import gzip
import json
import statistics
import sys

STAGES = ['criteria_ns', 'pairs_ns', 'selection_ns', 'extraction_ns', 'update_ns', 'other_ns',
          'remainder_ns', 'pairs_team_ns', 'elimination_setup_ns', 'elimination_settle_ns']
# term: (stages summed, threshold as a share, serial by nature)
TERMS = {
    'criteria': (['criteria_ns'], 0.10, 'no'),
    'pairs': (['pairs_ns'], 0.10, 'the pushes'),
    'selection': (['selection_ns'], 0.10, 'no'),
    'setup': (['elimination_setup_ns'], 0.10, 'no'),
    'settle': (['elimination_settle_ns'], 0.10, 'no'),
    'extraction + update + other': (['extraction_ns', 'update_ns', 'other_ns'], 0.10, '`rank`'),
    'setup + settle (entry 1)': (['elimination_setup_ns', 'elimination_settle_ns'], 0.12, 'no'),
    'pairs + criteria (entry 2)': (['pairs_ns', 'criteria_ns'], 0.10, 'the pushes'),
}
ROWS = ['gf31/mq-dense-20-s20', 'm31/mq-dense-20-s20']


def med(values):
    return statistics.median(values)


def readings(staged, wall, stages):
    """(inside, against the call, seconds) of the sum of `stages`."""
    seconds = [sum(r['remainder_stages'][s] for s in stages) for r in staged]
    inside = med([x / r['clock_ns'] for x, r in zip(seconds, staged)])
    against = med(seconds) / med([r['clock_ns'] for r in wall]) if wall else None
    return inside, against, med(seconds) / 1e9


def pct(x):
    return '–' if x is None else f'{100 * x:.1f}%'


def main():
    records = [json.loads(line) for line in gzip.open(sys.argv[1], 'rt')]
    cells = collections.defaultdict(list)
    for r in records:
        if r['complete'] and not r['flagged']:
            cells[(r['instance'], r['workers'], r['arm'])].append(r)
    run = collections.Counter((r['instance'], r['workers'], r['arm']) for r in records)
    workers = sorted({w for _, w, _ in cells})

    print('## 1. Cells\n')
    print('| Row | Workers | Arm | Kept / run | Call (s), median | min–max | Team clock (s) | Digests |')
    print("|---|--:|---|--:|--:|---|--:|---|")
    for (row, w, arm), rs in sorted(cells.items()):
        calls = [r['clock_ns'] / 1e9 for r in rs]
        team = [r['remainder_stages']['pairs_team_ns'] / 1e9 for r in rs if 'remainder_stages' in r]
        print(f"| `{row}` | {w} | {arm} | {len(rs)} / {run[(row, w, arm)]} | {med(calls):.3f} | "
              f"{min(calls):.3f}–{max(calls):.3f} | "
              f"{f'{med(team):.3f}' if team else '–'} | {', '.join(sorted({r['digest'][:12] for r in rs}))} |")

    print('\n## 2. The split\n')
    print('Each stage as seconds, as a share inside the staged attempt, and against the unstaged call.')
    for w in workers:
        print(f'\n### {w} worker{"s" if w > 1 else ""}\n')
        print('| Stage | ' + ' | '.join(f'`{row}`' for row in ROWS) + ' |')
        print('|---|' + '---|' * len(ROWS))
        for s in STAGES:
            line = []
            for row in ROWS:
                staged, wall = cells.get((row, w, 'stages'), []), cells.get((row, w, 'wall'), [])
                if not staged:
                    line.append('–')
                    continue
                inside, against, seconds = readings(staged, wall, [s])
                line.append(f'{seconds:.3f} s, {pct(inside)}, {pct(against)}')
            print(f"| `{s[:-3]}` | " + ' | '.join(line) + ' |')
        for label, key in (('Symbolic preprocessing', 'symbolic_ns'), ('Elimination', 'elimination_ns')):
            line = []
            for row in ROWS:
                staged = cells.get((row, w, 'stages'), [])
                line.append(f"{med([r['stages'][key] for r in staged]) / 1e9:.3f} s, "
                            f"{pct(med([r['stages'][key] / r['clock_ns'] for r in staged]))}" if staged else '–')
            print(f'| {label} | ' + ' | '.join(line) + ' |')
        for label, arm in (('Staged call, s', 'stages'), ('Unstaged call, s', 'wall')):
            line = [f"{med([r['clock_ns'] for r in cells[(row, w, arm)]]) / 1e9:.3f}"
                    if cells.get((row, w, arm)) else '–' for row in ROWS]
            print(f'| {label} | ' + ' | '.join(line) + ' |')

    if 32 in workers:
        print('\n## 3. The go rule at 32 workers\n')
        print('| Term | Threshold | ' + ' | '.join(f'`{row}`: inside, against the call' for row in ROWS)
              + ' | By nature? | Meets it on both rows, both readings |')
        print('|---|--:|' + '---|' * len(ROWS) + '---|---|')
        for term, (stages, threshold, nature) in TERMS.items():
            line, ok = [], True
            for row in ROWS:
                inside, against, _ = readings(cells[(row, 32, 'stages')], cells[(row, 32, 'wall')], stages)
                ok = ok and inside >= threshold and against is not None and against >= threshold
                line.append(f'{pct(inside)}, {pct(against)}')
            print(f"| {term} | {100 * threshold:.0f}% | " + ' | '.join(line) + f" | {nature} | {'**yes**' if ok else 'no'} |")
        print('\nPer attempt, the share inside the staged attempt (min–max over the kept attempts):\n')
        print('| Term | ' + ' | '.join(f'`{row}`' for row in ROWS) + ' |')
        print('|---|' + '---|' * len(ROWS))
        for term, (stages, _, _) in TERMS.items():
            line = []
            for row in ROWS:
                shares = [sum(r['remainder_stages'][s] for s in stages) / r['clock_ns']
                          for r in cells[(row, 32, 'stages')]]
                line.append(f'{pct(min(shares))}–{pct(max(shares))}')
            print(f'| {term} | ' + ' | '.join(line) + ' |')

    print('\n## 4. Digests\n')
    digests = collections.defaultdict(set)
    for rs in cells.values():
        for r in rs:
            digests[r['instance']].add(r['digest'])
    for row, ds in sorted(digests.items()):
        print(f"- `{row}`: {', '.join(sorted(ds))}")


if __name__ == '__main__':
    main()
