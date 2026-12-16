"""#1858's cells: one per (row, workers), with the row's dispatch features and the medians of
conventional F4 forced (`f4`) and of the signature route (`adaptive`, every row's default route;
its size fallback included). Shared by `fit.py` and `summarize.py`.

Sources, each record tagged with a `set`:
- `research/1858-sparse-bilinear/runs.jsonl.gz`, #1866's laptop reads (sets `fit`, `heldout`);
- `research/1878-frontier-routes/bilinear.jsonl.gz`, #1999's bench-host reads of the sparse
  rows (set `1999`);
- this directory's `runs.jsonl.gz` (sets `band-fit`, `band-heldout`).
"""
import gzip
import json
import math
import statistics
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = (
    (HERE.parent / '1858-sparse-bilinear' / 'runs.jsonl.gz', None),
    (HERE.parent / '1878-frontier-routes' / 'bilinear.jsonl.gz', '1999'),
    (HERE / 'runs.jsonl.gz', None),
)


class Cell:
    def __init__(self, source, kind, row, workers, features, f4, route, stopped):
        self.source, self.set, self.row, self.workers = source, kind, row, workers
        self.variables = features['variables']
        self.generators = features['generators']
        self.terms = features['terms']
        self.share = Q(features['top_variables'], self.generators * self.variables)
        self.ratio = Q(self.generators, self.variables)
        self.f4, self.route = f4, route
        # The signature route stopped on most attempts (the wall budget): its median is infinite
        # and a cell left on it has unbounded regret. So does a moved cell whose F4 stopped.
        self.stopped = stopped

    @property
    def best(self):
        return min(self.f4, self.route)

    def regret(self, moved):
        return (self.f4 if moved else self.route) / self.best


def load(sources=SOURCES):
    cells = []
    for path, tag in sources:
        if not Path(path).exists():
            continue
        features, times, kinds = {}, defaultdict(list), {}
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            row = r.get('row', '')
            if not row.startswith('bilinear-') or '-d' not in row:
                continue
            if tag == '1999' and r.get('family') != 'sparse':
                continue
            kinds[row] = tag or r.get('set')
            if r['kind'] == 'features':
                features[row] = r
            elif r['kind'] == 'attempt':
                # A stopped attempt (the wall budget) counts as slower than any completed one.
                times[(row, r['workers'], r['arm'])].append(
                    r['wall_s'] if r['status'] == 'complete' else math.inf)
        for row, w in sorted({(row, w) for row, w, _ in times}):
            if row not in features or not times[(row, w, 'f4')] or not times[(row, w, 'adaptive')]:
                continue
            f4 = statistics.median(times[(row, w, 'f4')])
            route = statistics.median(times[(row, w, 'adaptive')])
            if math.isinf(f4) and math.isinf(route):
                # Both arms stopped on most attempts: no engine is known to be faster.
                unread.append((kinds[row], row, w))
                continue
            cells.append(Cell(Path(path).parent.name, kinds[row], row, w, features[row], f4,
                              route, math.isinf(route)))
    return cells


# (set, row, workers) whose two arms both stopped on every attempt; filled by `load`.
unread = []
