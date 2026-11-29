#!/usr/bin/env python3
"""#1273: score a read against plan §9.1, as declared on #1273 before it ran.

    decide.py forced|rule attempts.jsonl[.gz] [more.jsonl ...]

Per row, worker count and pair, on library-call time: the upper 95% bound of the per-repetition
on ÷ off ratio is at most 1.05 on a control or held-out row, every arm and worker count gives one
basis digest, both arms complete, and median peak RSS on ÷ off is at most 1.15. Contaminated
attempts are dropped. Several files pool (the predeclared extension), repetitions keyed by job.

Peak RSS is bimodal within one arm on processes of 6-9 MiB, so (#1273, changed mid-read and
flagged there) a row over 1.15 fails only if its ratio also exceeds the off arm's own max ÷ min.
Such a row prints `RSS-LETTER` with that spread, pass or fail.

`forced` pairs `lane` ÷ `adaptive` and `f4lane` ÷ `f4`. A `lane` ÷ `adaptive` row counts toward
the signature decision when Adaptive took the signature route and toward conventional F4's
otherwise. `rule` pairs `rule` ÷ `off`, and on the positive rows also checks that the rule keeps
90% of the forced lane's saving: D <= L + 0.10 (F - L) on the `sig-*` medians.
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import bench_stats  # noqa: E402
from read import READS, WORKERS, key  # noqa: E402

BOUND, RSS_BOUND = 1.05, 1.15


def load(paths):
    cells, digests = defaultdict(dict), defaultdict(set)
    for path in paths:
        opener = gzip.open if str(path).endswith('.gz') else open
        with opener(path, 'rt') as lines:
            for r in map(json.loads, lines):
                if r['contaminated']:
                    continue
                cells[r['id'], r['workers'], r['arm']][r['job'], r['rep']] = r
                if r['status'] == 'complete':
                    digests[r['id']].add(r['basis_sha256'])
    return cells, digests


def main(name, paths):
    read = READS[name]
    cells, digests = load(paths)
    failed = defaultdict(list)
    for row, field, role in read['rows']:
        rid = key(row, field)
        for off, on in read['pairs']:
            for w in WORKERS:
                a, b = cells.get((rid, w, on), {}), cells.get((rid, w, off), {})
                if not a and not b:
                    continue
                done = all(r['status'] == 'complete' for r in [*a.values(), *b.values()])
                routes = sorted({str(r.get('route')) for r in b.values()})
                signature = off != 'f4' and all('Shipping' not in r for r in routes)
                decision = 'rule' if name == 'rule' else 'signature' if signature else 'conventional'
                label = f'{rid:32s} {w:2d}w {on}/{off:8s} [{role}, {decision}]'
                if not done or not set(a) & set(b):
                    failed[decision].append(f'{rid}@{w}w')
                    print(f'FAIL {label} statuses={sorted({r["status"] for r in [*a.values(), *b.values()]})} '
                          f'pairs={len(set(a) & set(b))}')
                    continue
                ci = bench_stats.paired_ratio(
                    bench_stats.paired_ratios({k: r['call_ns'] for k, r in a.items()},
                                              {k: r['call_ns'] for k, r in b.items()}),
                    seed=f'1273 {rid} {w} {on}')
                rss = (statistics.median(r['peak_rss_bytes'] for r in a.values())
                       / statistics.median(r['peak_rss_bytes'] for r in b.values()))
                spread = (max(r['peak_rss_bytes'] for r in b.values())
                          / min(r['peak_rss_bytes'] for r in b.values()))
                letter = f' RSS-LETTER off-spread={spread:.3f}' if rss > RSS_BOUND else ''
                ok = (len(digests[rid]) == 1 and rss <= max(RSS_BOUND, spread)
                      and (role == 'positive' or ci.hi <= BOUND))
                straddles = role != 'positive' and ci.lo <= BOUND < ci.hi
                if not ok:
                    failed[decision].append(f'{rid}@{w}w')
                off_s = statistics.median(r['call_ns'] for r in b.values()) / 1e9
                print(f'{"PASS" if ok else "FAIL"} {label} off={off_s:.4f}s ratio={ci.median:.3f} '
                      f'({ci.lo:.3f}-{ci.hi:.3f}) n={ci.n} rss={rss:.3f} digests={len(digests[rid])} '
                      f'route={",".join(routes) if off != "f4" else "-"}{" STRADDLES" if straddles else ""}'
                      f'{letter}')
        if name == 'rule' and role == 'positive':
            F, D, L = (statistics.median(r['call_ns'] for r in cells[rid, 1, arm].values()) / 1e9
                       for arm in ('sig-off', 'sig-rule', 'sig-forced'))
            kept = D <= L + 0.10 * (F - L)
            if not kept:
                failed['rule'].append(f'{rid} retention')
            print(f'{"PASS" if kept else "FAIL"} {rid:32s}  1w sig retention F={F:.3f}s D={D:.3f}s L={L:.3f}s '
                  f'need D<={L + 0.10 * (F - L):.3f}s')
    for decision in (('rule',) if name == 'rule' else ('signature', 'conventional')):
        print(f'{decision}: {"PASS" if not failed[decision] else "FAIL " + " ".join(failed[decision])}')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2:])
