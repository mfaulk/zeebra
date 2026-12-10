"""#1800: median and minimum of each stage per arm and row, from `bench.sh`'s records.

    python3 summary.py runs-t1.tsv.gz runs-t4.tsv.gz > tables.md

`outside` is the command's `process` lap less the engine clock (`[zeebra] basis`); `outside,
process wall` is `/usr/bin/time`'s wall less the same clock, and is the only outside figure for the
`main` arm, which has no `cli` lines.
"""
import gzip
import sys
from collections import defaultdict
from statistics import median

STAGES = ['read', 'parse input', 'call/parse', 'engine', 'call/text',
          'call/quotient-dimension (for the invariant)', 'call/unstaged', 'render', 'write',
          'release', 'process', 'outside', 'wall(time)', 'outside, process wall', 'cpu(user+sys)']
ROWS = ['k9', 'chandrasekhar-h-12', 'mq12']
ARMS = ['main', 'before', 'after']


def table(path):
    runs = defaultdict(dict)
    with gzip.open(path, 'rt') as handle:
        for line in handle:
            parts = line.rstrip('\n').split('\t')
            if len(parts) != 5:
                raise SystemExit(f'{path}: {line.strip()}')
            arm, row, rep, stage, ms = parts
            runs[(arm, row, rep)][stage] = float(ms)
    for run in runs.values():
        if 'process' in run:
            run['outside'] = run['process'] - run['engine']
        run['outside, process wall'] = run['wall(time)'] - run['engine']
    arms = [a for a in ARMS if any(arm == a for arm, _, _ in runs)]
    reps = len({rep for _, _, rep in runs})
    print(f'# {path}: {reps} repetitions, milliseconds, median (minimum)\n')
    for row in ROWS:
        print(f'## {row}\n')
        print('| stage | ' + ' | '.join(arms) + ' |')
        print('|---|' + '--:|' * len(arms))
        for stage in STAGES:
            cells = []
            for arm in arms:
                values = [run[stage] for (a, r, _), run in runs.items()
                          if a == arm and r == row and stage in run]
                cells.append(f'{median(values):.1f} ({min(values):.1f})' if values else '')
            print(f'| {stage} | ' + ' | '.join(cells) + ' |')
        print()


for path in sys.argv[1:]:
    table(path)
