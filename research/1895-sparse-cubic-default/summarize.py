"""Medians of reads.tsv per row, worker count and arm, and the new / cleared ratio.

usage: python3 summarize.py reads.tsv
"""
import statistics
import sys

cells = {}
for line in open(sys.argv[1]):
    row, workers, arm, _rep, route, status, seconds = line.rstrip('\n').split('\t')[:7]
    cells.setdefault((row, int(workers)), {}).setdefault(arm, []).append((route, status, float(seconds)))
for (row, workers), arms in sorted(cells.items()):
    out = [row, str(workers)]
    medians = {}
    for arm in ('new', 'cleared'):
        reads = arms.get(arm, [])
        done = [s for _, status, s in reads if status == 'complete']
        if reads and len(done) == len(reads):
            medians[arm] = statistics.median(done)
            out.append(f'{arm} {medians[arm]:.3f} s ({reads[0][0]}, n={len(done)})')
        else:
            out.append(f'{arm} stopped ({reads[0][0] if reads else "-"})')
    if len(medians) == 2:
        out.append(f'new/cleared {medians["new"] / medians["cleared"]:.3f}')
    print('\t'.join(out))
