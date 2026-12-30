#!/usr/bin/env python3
"""#2626's tables: the A/B against Z0, and kernel cycles a product from the two profiles.

    tables.py extract JOB_DIR... --out records.jsonl.gz     # #2460's extraction, one line an attempt
    tables.py ab records.jsonl.gz                          # cand / Z0, paired per repetition
    tables.py prof PROF_JOB_DIR                            # kernel cycles a product, prof-z0 and prof-cand

Products are #1970's counts for the route that ships (`docs/research/1970-product-attribution.md`
§3): 143.7e9 on planted MQ-20 at 2^31 - 1. The kernel class is #1970's `CLASSES`.
"""
import collections
import importlib.util
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_stats as bs  # noqa: E402


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    module = importlib.util.module_from_spec(spec)
    sys.argv, argv = [path], sys.argv
    spec.loader.exec_module(module)
    sys.argv = argv
    return module


PRODUCTS = {'m31/mq-dense-20-s20': 143.7e9}


def ab(path):
    T = load('tables_2460', 'research/2460-integration/tables.py')
    records = T.load(path)
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    flagged = collections.Counter()
    digests = collections.defaultdict(set)
    for r in records:
        key = (r['instance'], r['workers'])
        if r.get('flagged') or r.get('status') != 'ok':
            flagged[key] += 1
            continue
        cells[key][r['arm']][r['pair']] = r['clock_ns']
        digests[key].add(r.get('digest'))
    print('| Row | Workers | Pairs | Z0 median s | cand median s | cand / Z0 (95% CI) | flagged | digests |')
    print('|---|--:|--:|--:|--:|---|--:|--:|')
    for (row, w), arms in sorted(cells.items()):
        z, c = arms.get('z0', {}), arms.get('cand', {})
        ratios = bs.paired_ratios(c, z)
        if not ratios:
            continue
        iv = bs.paired_ratio(ratios, seed=f'2626 {row} {w}')
        print(f'| {row} | {w} | {len(ratios)} | {statistics.median(z.values()) / 1e9:.3f} | '
              f'{statistics.median(c.values()) / 1e9:.3f} | {iv.median:.3f} ({iv.lo:.3f}–{iv.hi:.3f}) | '
              f'{flagged[(row, w)]} | {len(digests[(row, w)])} `{sorted(map(str, digests[(row, w)]))[0][:12]}` |')


def prof(job_dir):
    A = load('tables_1970', 'research/1970-product-attribution/tables.py')
    work = pathlib.Path('/buildcache/bench-jobs/work-2626/profile')
    print('| Arm | Workers | cycles:u | kernel share | kernel cycles / product | top symbol (share) |')
    print('|---|--:|--:|--:|--:|---|')
    for arm in ('prof-z0', 'prof-cand', 'prof8-z0', 'prof8-cand'):
        for data in sorted((work / arm).glob('*.perf.data')):
            slug, workers = data.name.removesuffix('.perf.data').rsplit('-', 1)
            row = slug.replace('__', '/')
            p = A.profile(data)
            if not p or not p['symbols']:
                continue
            share = A.class_shares(p)['kernel']
            top = max(p['symbols'], key=lambda s: s['share'])
            per = p['cycles'] * share / 100 / PRODUCTS[row]
            print(f'| {arm} | {workers} | {p["cycles"]:.3e} | {share:.1f}% | {per:.3f} | `{top['sym'][:60]}` ({top['share']:.1f}%) |')


def main():
    if sys.argv[1] == 'extract':
        T = load('tables_2460', 'research/2460-integration/tables.py')
        sys.argv = ['tables.py'] + sys.argv[1:]
        T.main()
    elif sys.argv[1] == 'ab':
        ab(sys.argv[2])
    elif sys.argv[1] == 'prof':
        prof(sys.argv[2])


if __name__ == '__main__':
    main()
