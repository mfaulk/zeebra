#!/usr/bin/env python3
"""Score exact online dispatch folds (#1945). See docs/research/online-dispatch.md.

Pass the frozen plan JSON followed by one or more JSONL[.gz] attempt files.
elapsed_s is the outer clock including probes, races, restart and cleanup.
"""
import argparse
from collections import defaultdict
import json
import math
from pathlib import Path
from statistics import fmean, geometric_mean, median
import sys

from research_records import iter_jsonl

WORKERS = (1, 8, 16, 32)
ARMS = ('f4', 'sig', 'dispatcher', 'policy')
FAMILIES = {'dense-mq', 'planted-mq', 'katsura', 'eco', 'cyclic', 'noon', 'chandrasekhar-h',
            'bilinear-dense', 'bilinear-sparse', 'minrank-ks', 'minrank-sm', 'minrank-minors',
            'minrank-gamba', 'feistel-mimc', 'air-chain', 'poseidon2-koalabear',
            'poseidon2-goldilocks', 'poseidon2-m31'}
STOPS = {'timeout', 'memory-stop'}


class Finding(Exception):
    """The records cannot support a comparison."""


def summarize(samples):
    """Each sample is (row, workers, PAR2 time, PAR10 time, stop, oracle time or None)."""
    ratios = defaultdict(list)
    for row, workers, cost, _, _, oracle in samples:
        if oracle is not None:
            ratios[row, workers].append(cost / oracle)
    return regret(ratios) | dict(stops=sum(s[4] for s in samples),
                                  par2=fmean(s[2] for s in samples), par10=fmean(s[3] for s in samples))


def regret(ratios):
    cells = [median(values) for values in ratios.values()]
    return dict(paired=len(cells),
                gm=geometric_mean(cells) if cells else None, worst=max(cells, default=None),
                over=[sum(r > t for r in cells) for t in (1.10, 2, 10)])


def score(plan, attempts):
    rows, reps = plan['rows'], plan['repetitions']
    wall, memory = plan['budget_s'], plan['memory_bytes']
    if (not rows or not set(rows.values()) <= FAMILIES or type(reps) is not int or reps < 1
            or not math.isfinite(wall) or wall <= 0 or type(memory) is not int or memory <= 0):
        raise ValueError('invalid roster or limits')
    cells = defaultdict(dict)
    digests = {}
    training = {}
    for r in attempts:
        name, w, rep, arm = r['row'], r['workers'], r['rep'], r['arm']
        key = name, w, rep
        if (name not in rows or type(w) is not int or w not in WORKERS or type(rep) is not int or not 0 <= rep < reps
                or arm not in ARMS or arm in cells[key]):
            raise Finding(f'duplicate or unscheduled: {key} {arm}')
        if arm == 'policy':
            trained = r['training_families']
            family = rows[name]
            if (not isinstance(trained, list) or family in trained or not set(trained) <= FAMILIES
                    or training.setdefault(family, set(trained)) != set(trained)):
                raise Finding(f'invalid training split: {key}')
        if r['guarantee'] != 'exact' or r['equality_passed'] is not True:
            raise Finding(f'ineligible: {key} {arm}')
        if (r['budget_s'] != wall or r['memory_bytes'] != memory
                or type(r['peak_workers']) is not int or not 0 < r['peak_workers'] <= w
                or type(r['peak_bytes']) is not int or r['peak_bytes'] < 0
                or (r['peak_bytes'] > memory and r['status'] != 'memory-stop')):
            raise Finding(f'budget mismatch: {key} {arm}')
        elapsed = r['elapsed_s']
        if not math.isfinite(elapsed) or elapsed <= 0:
            raise ValueError('expected a positive elapsed_s')
        if r['status'] == 'complete':
            digest = r['basis_sha256']
            if (elapsed > wall or not isinstance(digest, str) or len(digest) != 64
                    or set(digest) - set('0123456789abcdef') or digests.setdefault(name, digest) != digest):
                raise Finding(f'invalid completion: {key} {arm}')
            cells[key][arm] = elapsed
        elif r['status'] in STOPS:
            cells[key][arm] = None
        else:
            raise Finding(f"unscorable outcome: {key} {arm} {r['status']}")

    folds = defaultdict(lambda: defaultdict(list))
    short = set(rows.values())
    for name, family in rows.items():
        for w in WORKERS:
            for rep in range(reps):
                group = cells[name, w, rep]
                missing = set(ARMS) - group.keys()
                if missing:
                    raise Finding(f'missing: {name} {w} {rep} {sorted(missing)}')
                forced = [group[a] for a in ('f4', 'sig')]
                if any(t is None or t >= 0.3 for t in forced):
                    short.discard(family)
                oracle = min((t for t in forced if t is not None), default=None)
                for arm, t in dict(group, oracle=oracle).items():
                    folds[family][arm].append((name, w, t or 2 * wall, t or 10 * wall, t is None, oracle))
    return {family: None if family in short else {a: summarize(samples[a]) for a in (*ARMS, 'oracle')}
            for family, samples in sorted(folds.items())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan', type=Path)
    parser.add_argument('records', nargs='+', type=Path)
    args = parser.parse_args()
    try:
        result = score(json.loads(args.plan.read_bytes()),
                       (r for path in args.records for r in iter_jsonl(path)))
    except Finding as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, EOFError, ValueError, TypeError, KeyError, AttributeError) as error:
        print(error, file=sys.stderr)
        return 2
    print('family arm paired_cells stops PAR2_s PAR10_s GM worst >1.10 >2 >10')
    for family, arms in result.items():
        if arms is None:
            print(family, 'below 0.3 s')
            continue
        for arm, s in arms.items():
            metrics = [s[k] for k in ('par2', 'par10', 'gm', 'worst')]
            print(family, arm, s['paired'], s['stops'],
                  *('NA' if v is None else f'{v:.6g}' for v in metrics), *s['over'])
    return 0


if __name__ == '__main__':
    sys.exit(main())
