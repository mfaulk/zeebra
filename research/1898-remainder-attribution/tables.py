#!/usr/bin/env python3
"""`tables.md` from #1898's attempts: `python3 tables.py > tables.md` in this directory.

A share is a stage's clock over the same attempt's `call_ns`; a cell is the median of its
attempts' shares, and its seconds the median of their clocks. `--stages` attempts attribute time;
the unstaged call is the `wall` arms' median beside them. The last table extrapolates MQ-20 from
8 workers to 32 and states how.
"""
import argparse
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / 'tools' / 'research_records').is_dir())
sys.path.insert(0, str(ROOT / 'tools'))
from research_records import iter_jsonl  # noqa: E402

# (column, where it is read, key)
TERMS = [
    ('selection', 'remainder_stages', 'selection_ns'),
    ('pairs', 'remainder_stages', 'pairs_ns'),
    ('criteria', 'remainder_stages', 'criteria_ns'),
    ('extraction', 'remainder_stages', 'extraction_ns'),
    ('update', 'remainder_stages', 'update_ns'),
    ('other', 'remainder_stages', 'other_ns'),
    ('remainder', 'remainder_stages', 'remainder_ns'),
    ('on a team', 'remainder_stages', 'pairs_team_ns'),
    ('setup', 'remainder_stages', 'elimination_setup_ns'),
    ('settle', 'remainder_stages', 'elimination_settle_ns'),
    ('symbolic', 'stages', 'symbolic_ns'),
    ('elimination', 'stages', 'elimination_ns'),
    ('interreduction', 'stages', 'interreduction_ns'),
]
ROW_ORDER = ['mq-dense-16-s16@gf31', 'mq-dense-18-s18@gf31', 'mq-dense-20-s20@gf31',
             'mq-dense-16-s16@m31', 'mq-dense-18-s18@m31', 'mq-dense-20-s20@m31']
# The 32-worker call on MQ-20 with the pair loop serial, from the bench host's pinned read at
# `6f22e1e7` (`docs/research/1787-small-field-gap.md` §8: the `--lane16` column at GF(31), the
# default at 2^31 - 1). That read's 8-worker calls, 19.8 s and 28.3 s, are this one's.
BENCH_CALL_32 = {'gf31': 10.2, 'm31': 12.6}


def occupancy(attempts):
    return median(a['reply']['call_cpu_ns'] / (a['call_ns'] * a['workers']) for a in attempts)


def load(paths):
    cells, revisions = defaultdict(list), set()
    for path in paths:
        for line in iter_jsonl(path):
            if line.get('header'):
                revisions.add(line['zeebra_revision'])
            else:
                cells[line['row'], line['workers'], line['arm']].append(line)
    return cells, sorted(revisions)


def table(cells, arm, seconds):
    names = [name for name, _, _ in TERMS]
    print('| Row | Workers | n | Call s | ' + ' | '.join(names) + ' |')
    print('|---|--:|--:|--:|' + '--:|' * len(names))
    for row in ROW_ORDER:
        for workers in sorted({w for r, w, a in cells if r == row and a == arm}):
            attempts = cells[row, workers, arm]
            out = []
            for _, group, key in TERMS:
                clocks = [a['reply'][group][key] for a in attempts]
                if seconds:
                    out.append(f'{median(clocks) / 1e9:.3f}')
                else:
                    shares = [c / a['call_ns'] for c, a in zip(clocks, attempts)]
                    out.append(f'{100 * median(shares):.1f}%')
            call = median(a['call_ns'] for a in attempts) / 1e9
            print(f'| `{row}` | {workers} | {len(attempts)} | {call:.2f} | ' + ' | '.join(out)
                  + ' |')
    print()


def walls(cells):
    print('| Row | Workers | Unstaged s | with `--pairs-team` | team ÷ serial | `--stages` ÷ '
          'unstaged | the same with the team | CPU ÷ (wall × workers) | Load before, range |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for row in ROW_ORDER:
        for workers in sorted({w for r, w, a in cells if r == row}):
            def med(arm):
                attempts = cells.get((row, workers, arm))
                return median(a['call_ns'] for a in attempts) / 1e9 if attempts else None
            wall, team = med('wall'), med('wall-team')
            staged, staged_team = med('staged'), med('staged-team')
            loads = [a['load_before'] for arm in ('wall', 'wall-team', 'staged', 'staged-team')
                     for a in cells.get((row, workers, arm), [])]

            def cell(value, digits=2):
                return '—' if value is None else f'{value:.{digits}f}'
            print(f'| `{row}` | {workers} | {cell(wall)} | {cell(team)} | '
                  f'{cell(team / wall if team and wall else None, 3)} | '
                  f'{cell(staged / wall if staged and wall else None, 3)} | '
                  f'{cell(staged_team / team if staged_team and team else None, 3)} | '
                  f'{cell(occupancy(cells[row, workers, "wall"]) if wall else None)} | '
                  f'{min(loads):.0f}–{max(loads):.0f} |')
    print()


def stage_seconds(cells, row, arm):
    attempts = cells.get((row, 8, arm))
    if not attempts:
        return None
    return {name: median(a['reply'][group][key] for a in attempts) / 1e9
            for name, group, key in TERMS}


def extrapolate(cells):
    """MQ-20 at 32 workers: each calling-thread stage at its 8-worker seconds, over the call."""
    for field, call in BENCH_CALL_32.items():
        row = f'mq-dense-20-s20@{field}'
        off, on = stage_seconds(cells, row, 'staged'), stage_seconds(cells, row, 'staged-team')
        if off is None or on is None:
            continue
        # What the team saves is read off the unstaged calls: the per-query clock of `--stages`
        # is inside `criteria` and would overstate it. The team's step is one wall that falls
        # with workers: between a quarter of its 8-worker wall and all of it. The rest of the
        # pair loop is the calling thread's.
        saved = (median(a['call_ns'] for a in cells[row, 8, 'wall'])
                 - median(a['call_ns'] for a in cells[row, 8, 'wall-team'])) / 1e9
        step = on['on a team']
        loop = on['pairs'] + on['criteria'] - step
        slow = call - saved
        fast = slow - step * 3 / 4
        print(f'### `{row}`: {call:.1f} s at 32 workers with the pair loop serial; the team saves '
              f'{saved:.2f} s of the unstaged 8-worker call; {fast:.2f}–{slow:.2f} s projected '
              f'with the team\n')
        print('| Stage | Serial: s at 8 | share of the 32-worker call | With the team: s at 8 | '
              'share of the projected call |')
        print('|---|--:|--:|--:|--:|')

        def line(label, serial, low, high=None):
            high = low if high is None else high
            # `low` of None: the stage holds part of the team's step, bounded in other rows.
            before = '— | —' if serial is None else f'{serial:.3f} | {100 * serial / call:.1f}%'
            if low is None:
                # Part of this stage is the team's step, whose wall the pair loop's rows bound.
                print(f'| {label} | {before} | {high:.3f} | in the pair loop\'s rows |')
                return
            if low == high:
                seconds = f'{high:.3f}'
            else:
                seconds = f'{low:.3f}–{high:.3f}'
            print(f'| {label} | {before} | {seconds} | '
                  f'{100 * low / slow:.1f}–{100 * high / fast:.1f}% |')
        for name in ('criteria', 'pairs'):
            line(f'`{name}`', off[name], None, on[name])
        for name in ('selection', 'extraction', 'update', 'other'):
            line(f'`{name}`', off[name], on[name])
        line('`setup` (inside elimination)', off['setup'], on['setup'])
        line('`settle` (inside elimination)', off['settle'], on['settle'])
        line('`setup` + `settle`', off['setup'] + off['settle'], on['setup'] + on['settle'])
        line('the pair loop on the calling thread', off['pairs'] + off['criteria'], loop)
        line('the pair loop\'s team step', None, step / 4, step)
        line('the pair loop, both', off['pairs'] + off['criteria'], loop + step / 4, loop + step)
        line('`remainder`', off['remainder'], on['remainder'] - step + step / 4, on['remainder'])
        print()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('records', nargs='*', type=Path)
    args = parser.parse_args()
    cells, revisions = load(args.records or sorted(HERE.glob('*.jsonl.gz')))
    print('# #1898: the remainder by stage (generated by `tables.py`)\n')
    print('**Measured at:** Zeebra ' + ', '.join(f'`{r}`' for r in revisions)
          + '; the build, the machine and the pinning are in `README.md`.\n')
    print('Development figures. `setup` and `settle` are inside `elimination`; `on a team` is '
          'inside `pairs + criteria`.\n')
    for arm, title in (('staged', 'the pair loop serial'),
                       ('staged-team', 'with `--pairs-team`')):
        print(f'## Shares of the call, {title}\n')
        table(cells, arm, seconds=False)
        print(f'## Seconds, {title}\n')
        table(cells, arm, seconds=True)
    print('## The unstaged call\n')
    walls(cells)
    print('## MQ-20 at 32 workers, extrapolated\n')
    print('A stage of the calling thread keeps its 8-worker seconds. The call with the pair loop '
          'serial is the bench host\'s pinned read at `6f22e1e7` '
          '(`docs/research/1787-small-field-gap.md` §8). With the team it is that call less what '
          'the team saved of the unstaged 8-worker call here, with the team\'s step between a '
          'quarter of its 8-worker wall and all of it; a share\'s range is over that. Stage '
          'seconds are `--stages` clocks, and `criteria` carries that flag\'s per-query clock.\n')
    extrapolate(cells)


if __name__ == '__main__':
    main()
