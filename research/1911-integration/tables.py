#!/usr/bin/env python3
"""Records and tables of M43's integration read (#1911).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz    one line per attempt
    tables.py tables records.jsonl.gz > tables.md

Extraction is package A's (`research/1908-z0/tables.py`): a Zeebra arm's clock is `call_ns`, a
comparand's is its own clock from the directory its attempt kept. A sample is an attempt that
completed and that the job's mode did not flag. A ratio is the median of the per-repetition
ratios inside one job with `tools/bench_stats.py`'s paired bootstrap; a pair is one repetition of
one job. Peak memory is the attempt cgroup's.
"""
import argparse
import collections
import importlib.util
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import bench_stats as bs  # noqa: E402

_spec = importlib.util.spec_from_file_location('z0_tables', HERE.parent / '1908-z0' / 'tables.py')
z0 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(z0)

GIB = 2 ** 30
F, Z, G, M = 'zeebra-f', 'zeebra-z0', 'grobx-gb', 'msolve-gb'
FS, ZS = 'zeebra-f-stages', 'zeebra-z0-stages'
GF, GZ = 'zeebra-guard-f', 'zeebra-guard-z0'
COUNTS = (1, 8, 16, 32)
PANEL = ['m31/mq-dense-20-s20', 'gf31/mq-dense-20-s20', 'babybear/mq-full-14-s0', 'goldilocks/mq-full-13-s0',
         'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15', 'babybear/bilinear-4x12-s1', 'goldilocks/poseidon2-rf2-rp3-s0']
TERMS = ('remainder_ns', 'selection_ns', 'pairs_ns', 'criteria_ns', 'extraction_ns', 'update_ns')


def key(r):
    return f"{r['job']}:{r['rep']}"


def pick(rs, field='clock_ns'):
    return {key(r): z0.value(r, field) for r in rs if z0.value(r, field)}


def ratio(cand, base, seed, digits=3):
    """(pairs, 'median [lo, hi]', median) of cand ÷ base, paired by job and repetition."""
    ratios = bs.paired_ratios(cand, base)
    if not ratios:
        return 0, '–', None
    ci = bs.paired_ratio(ratios, seed=seed)
    text = f'{ci.median:.{digits}f}'
    if len(ratios) > 1:
        text += f' [{ci.lo:.{digits}f}, {ci.hi:.{digits}f}]'
    return len(ratios), text, ci.median


def med(rs, field='clock_ns', scale=1e9, digits=2):
    got = [z0.value(r, field) for r in rs or () if z0.value(r, field) is not None]
    return f'{statistics.median(got) / scale:.{digits}f}' if got else '–'


def jobs_table(records):
    print('## 0. Jobs\n')
    print('| Job | Label | Mode | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |')
    print('|---|---|---|--:|--:|--:|--:|---|')
    by_job = collections.defaultdict(list)
    for r in records:
        by_job[r['job']].append(r)
    total = 0
    for job, rs in by_job.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 6e10
        total += wall
        loads = [r['rest_load'] for r in rs if r.get('rest_load') is not None]
        span = f'{min(loads):.1f}–{max(loads):.1f}' if loads else '–'
        print(f"| `{job}` | {rs[0]['label']} | {rs[0]['mode']} | {len(rs)} | {sum(r['complete'] for r in rs)} | "
              f"{sum(r['flagged'] for r in rs)} | {wall:.1f} | {span} |")
    print(f'\nChild wall in all: {total / 60:.2f} hours.\n')
    bad = [r for r in records if r['flagged'] or not r['complete']]
    for r in bad:
        print(f"- `{r['job']}` {r['instance']} {r['arm']} at {r['workers']}, repetition {r['rep']}: "
              f"{r['status']}{', flagged ' + str(r.get('reasons')) if r['flagged'] else ''}")
    if bad:
        print()


def cells_table(records, kept):
    print('## 1. Cells\n')
    print('Median library call in seconds over the kept attempts (kept / run); peak is the largest attempt\'s, GiB.\n')
    print('| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB |')
    print('|---|---|--:|--:|--:|--:|--:|')
    run = collections.Counter((r['instance'], r['arm'], r['workers']) for r in records)
    for instance, arm in sorted({(r['instance'], r['arm']) for r in records}):
        cells, peaks = [], []
        for w in COUNTS:
            k = kept.get((instance, arm, w), [])
            n = run.get((instance, arm, w), 0)
            cells.append(f"{med(k, digits=3 if w == 1 or 'guard' in arm else 2)} ({len(k)}/{n})" if n else '–')
            peaks += [r['peak_bytes'] or r.get('peak_rss_bytes') or 0 for r in k]
        print(f"| `{instance}` | {arm} | {' | '.join(cells)} | {max(peaks) / GIB:.2f} |" if peaks and max(peaks)
              else f"| `{instance}` | {arm} | {' | '.join(cells)} | – |")
    print()


def s32_table(kept):
    print('## 2. S32: 32 workers over 8, paired by repetition\n')
    print('| Row | zeebra-f (pairs) | zeebra-z0 (pairs) | grobx (pairs) | msolve (pairs) |')
    print('|---|---|---|---|---|')
    for instance in PANEL:
        cols = []
        for arm in (F, Z, G, M):
            n, text, _ = ratio(pick(kept.get((instance, arm, 32), [])), pick(kept.get((instance, arm, 8), [])),
                               f'{instance} {arm} s32')
            cols.append(f'{text} ({n})' if n else 'not read')
        print(f"| `{instance}` | {' | '.join(cols)} |")
    print()


def w_table(kept):
    print('## 3. W at equal counts: Zeebra over the comparand, paired inside a job\n')
    print('| Row | Comparand | zeebra-f at 8 (pairs) | zeebra-f at 32 (pairs) | zeebra-z0 at 32 (pairs) | '
          'Fastest ÷ fastest, medians (zeebra-f at, comparand at) |')
    print('|---|---|---|---|---|---|')
    rows = PANEL + sorted({i for i, _, _ in kept} - set(PANEL))
    for instance in rows:
        for comparand in (G, M):
            if not any(kept.get((instance, comparand, w)) for w in COUNTS):
                continue
            cols = []
            for arm, w in ((F, 8), (F, 32), (Z, 32)):
                n, text, _ = ratio(pick(kept.get((instance, arm, w), [])), pick(kept.get((instance, comparand, w), [])),
                                   f'{instance} {arm} {comparand} {w}')
                cols.append(f'{text} ({n})' if n else '–')
            best = {}
            for arm in (F, comparand):
                got = [(statistics.median(r['clock_ns'] for r in kept[(instance, arm, w)]), w)
                       for w in COUNTS if kept.get((instance, arm, w))]
                best[arm] = min(got) if got else None
            fastest = (f"{best[F][0] / best[comparand][0]:.2f} ({best[F][1]}, {best[comparand][1]})"
                       if best[F] and best[comparand] else '–')
            print(f"| `{instance}` | {comparand.split('-')[0]} | {' | '.join(cols)} | {fastest} |")
    print()


def against_z0(kept, final, base, title, rows=None):
    print(title)
    print('| Row | Workers | Pairs | Call: median [95% interval] | min–max | Peak: median ratio | '
          'Peak: largest attempt ÷ Z0\'s cell | Peak final, Z0 (GiB) |')
    print('|---|--:|--:|---|---|--:|--:|---|')
    out = []
    for (instance, arm, w) in sorted(kept, key=lambda k: (k[0], k[2])):
        if arm != final or not kept.get((instance, base, w)) or (rows and instance not in rows):
            continue
        k, b = kept[(instance, arm, w)], kept[(instance, base, w)]
        ratios = bs.paired_ratios(pick(k), pick(b))
        n, text, median = ratio(pick(k), pick(b), f'{instance} {w} {arm} {base}')
        peaks = bs.paired_ratios(pick(k, 'peak_bytes'), pick(b, 'peak_bytes'))
        pk, pb = [r['peak_bytes'] for r in k if r.get('peak_bytes')], [r['peak_bytes'] for r in b if r.get('peak_bytes')]
        largest = f'{max(pk) / statistics.median(pb):.3f}' if pk and pb else '–'
        both = f'{statistics.median(pk) / GIB:.2f}, {statistics.median(pb) / GIB:.2f}' if pk and pb else '–'
        print(f"| `{instance}` | {w} | {n} | {text} | {min(ratios):.3f}–{max(ratios):.3f} | "
              f"{f'{statistics.median(peaks):.3f}' if peaks else '–'} | {largest} | {both} |")
        out.append((instance, w, median, statistics.median(peaks) if peaks else None))
    print()
    return out


def remainder_table(kept):
    print('## 5. The remainder at 32 workers (staged arms)\n')
    print('| Row | Arm | Kept | Call | Elimination | Remainder | Selection | Pairs | Criteria | Extraction | Update |')
    print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    rows = sorted({i for i, a, _ in kept if a in (FS, ZS)})
    for instance in rows:
        for arm in (ZS, FS):
            k = kept.get((instance, arm, 32), [])
            terms = ' | '.join(med(k, f'remainder_stages.{t}') for t in TERMS)
            print(f"| `{instance}` | {arm} | {len(k)} | {med(k)} | {med(k, 'remainder_stages.elimination_ns')} | {terms} |")
    print('\n| Row | Pairs | Remainder, final ÷ Z0: median [95% interval] | Call, staged, final ÷ Z0 |')
    print('|---|--:|---|---|')
    for instance in rows:
        f, b = kept.get((instance, FS, 32), []), kept.get((instance, ZS, 32), [])
        n, text, _ = ratio(pick(f, 'remainder_stages.remainder_ns'), pick(b, 'remainder_stages.remainder_ns'),
                           f'{instance} remainder')
        _, call, _ = ratio(pick(f), pick(b), f'{instance} staged call')
        print(f'| `{instance}` | {n} | {text} | {call} |')
    print()


def digests(records):
    print('## 8. Digests\n')
    rows = collections.defaultdict(lambda: collections.defaultdict(set))
    for r in records:
        if r['complete'] and r.get('digest'):
            rows[r['instance']][r['digest']].add(r['arm'])
    one = sum(len(v) == 1 for v in rows.values())
    print(f'{len(rows)} rows returned a digest; {one} returned one digest from every arm, count and repetition '
          '(msolve reports none).\n')
    print('| Row | Digest | Arms |')
    print('|---|---|---|')
    for instance, by in sorted(rows.items()):
        for digest, arms in sorted(by.items()):
            print(f"| `{instance}` | `{digest[:16]}` | {', '.join(sorted(arms))} |")
    print()


def tables(a):
    records = z0.load(a.records)
    for r in records:  # a guard job sets no cgroup limit: the solver's own peak stands in
        r['peak_bytes'] = r.get('peak_bytes') or r.get('solver_peak_rss_bytes')
    kept = z0.samples(records)
    print('# M43 I: integration tables (#1911)\n')
    print('Written by `tables.py tables` from `records.jsonl.gz`; the note is '
          '[`docs/research/m43-i-integration.md`](../../docs/research/m43-i-integration.md). `zeebra-f` is the '
          'final tree and `zeebra-z0` is Z0 `9b61b171`, both `--release`; grobx 0.202.1 `0ac297af`, msolve 0.11.0. '
          'The commit of the final tree is in the README beside this file.\n')
    jobs_table(records)
    cells_table(records, kept)
    s32_table(kept)
    w_table(kept)
    against_z0(kept, F, Z, '## 4. The final tree over Z0, paired by repetition\n')
    remainder_table(kept)
    cells = against_z0(kept, GF, GZ, "## 6. Guards: M40's rows, final ÷ Z0\n")
    for w in (1, 8):
        got = [(m, i) for i, count, m, _ in cells if count == w and m is not None]
        if got:
            over = [f'`{i}` {m:.3f}' for m, i in got if m > 1.02]
            print(f"- {w} worker{'s' if w > 1 else ''}: {len(got)} rows, {min(got)[0]:.3f}–{max(got)[0]:.3f}, "
                  f"median {statistics.median(m for m, _ in got):.3f}; over 1.02: {', '.join(over) or 'none'}.")
    print()
    print("## 7. L's memory cell: planted MQ-20 at GF(31), 8 workers\n")
    row = 'gf31/mq-dense-20-s20'
    for arm in (Z, F):
        peaks = sorted(r['peak_bytes'] for r in kept.get((row, arm, 8), []) if r.get('peak_bytes'))
        print(f"- {arm}: {len(peaks)} attempts, MiB: {', '.join(f'{p / 2**20:.0f}' for p in peaks)}"
              f"{f'; median {statistics.median(peaks) / 2**20:.0f}' if peaks else ''}")
    print()
    digests(records)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    (z0.extract if a.command == 'extract' else tables)(a)


if __name__ == '__main__':
    main()
