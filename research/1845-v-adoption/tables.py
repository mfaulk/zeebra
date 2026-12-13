#!/usr/bin/env python3
"""Tables of M43's adoption read of package V (#1845, #1778).

    tables.py records.jsonl.gz [JOB:REP=JOB:REP ...] > tables.md

`JOB:REP=JOB:REP` pairs the first job's repetition with the second's in the table across worker
counts (§3), for a repetition whose cells ended up in two jobs; such a pair is counted apart.

The records are `research/1805-r-adoption/adoption_tables.py extract`'s, one line per attempt.
Every arm is Z0's binary under other flags, so a ratio is one binary, two cells, paired by
repetition inside one job (`tools/bench_stats.py`). A sample is an attempt whose reply is
`complete` and that the job's mode did not flag. The clock is `fglm_ns`, the conversion call;
the stage clocks are the reply's `fglm` block. Peak memory is the solver's peak RSS.
"""
import collections
import gzip
import json
import pathlib
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats as bs  # noqa: E402

GIB = 2 ** 30
STAGES = dict(conversion='conversion_ns', operators='fglm.operator_construction_ns',
              dependence='fglm.dependence_ns', sequence='fglm.scalar_sequence_ns',
              certificate='fglm.scalar_certificate_ns', peak='solver_peak_rss_bytes', call='clock_ns')


def value(record, key):
    for part in key.split('.'):
        record = (record or {}).get(part)
    return record


def seconds(rs, key, digits=2):
    values = [value(r, key) for r in rs if value(r, key)]
    return f'{statistics.median(values) / 1e9:.{digits}f}' if values else '–'


def by_rep(rs, key, alias=None):
    reps = {f"{r['job']}:{r['rep']}": value(r, key) for r in rs if value(r, key)}
    return {(alias or {}).get(k, k): v for k, v in reps.items()}


def ratio(cand, base, key, seed, alias=None):
    """(pairs, 'median [lo, hi]', 'min–max') of cand ÷ base on `key`, paired by repetition."""
    ratios = bs.paired_ratios(by_rep(cand, key, alias), by_rep(base, key, alias))
    if not ratios:
        return 0, '–', '–'
    ci = bs.paired_ratio(ratios, seed=seed)
    text = f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]' if len(ratios) > 1 else f'{ci.median:.3f}'
    return len(ratios), text, f'{min(ratios):.3f}–{max(ratios):.3f}'


def main():
    records = [json.loads(line) for line in gzip.open(sys.argv[1], 'rt')]
    alias = dict(item.split('=') for item in sys.argv[2:])
    cells, by_job = collections.defaultdict(list), collections.defaultdict(list)
    for r in records:
        cells[(r['instance'], r['workers'], r['arm'])].append(r)
        by_job[r['job']].append(r)
    kept = {k: [r for r in rs if r['complete'] and not r['flagged']] for k, rs in cells.items()}

    commits = sorted({r['commit'] for r in records})
    print('# #1845: M43 package V, the tables of the pinned read\n')
    print(f"**Measured at:** Zeebra `{'`, `'.join(commits)}` (Z0, tag `measured/1908-z0`), `--release`, "
          "package A's frozen `m34_matrix`; the bench host, CCDs 1–4 reserved, 2026-12-13, dev mode, pinned "
          f"beside other sessions. Written by `tables.py records.jsonl.gz {' '.join(sys.argv[2:])}`. The finding "
          'is [`docs/research/m43-v-adoption.md`](../../docs/research/m43-v-adoption.md).\n')
    print('## 0. Jobs\n')
    print('| Job | Label | Mode | CPUs | Attempts | Complete | Flagged | Child wall (min) | Load on the other CPUs |')
    print('|---|---|---|---|--:|--:|--:|--:|---|')
    total = 0
    for job, rs in by_job.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 6e10
        total += wall
        loads = [r['rest_load'] for r in rs if r.get('rest_load') is not None]
        print(f"| `{job}` | {rs[0]['label']} | {rs[0]['mode']} | {rs[0]['lane']} | {len(rs)} | "
              f"{sum(r['complete'] for r in rs)} | {sum(r['flagged'] for r in rs)} | {wall:.1f} | "
              f"{f'{min(loads):.0f}–{max(loads):.0f}' if loads else '–'} |")
    print(f'\nChild wall in all: {total / 60:.2f} hours.\n')

    print('## 1. Cells\n')
    print('Medians of the kept attempts, in seconds; the peak is the largest attempt.\n')
    print('| Row | Workers | Arm | Kept / run | Conversion | Operators | Dependence stage | of which sequence | '
          'certificate | Call | Peak GiB | Peak ÷ operators | Route | Outcomes | Lex digest |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        k = kept[(instance, workers, arm)]
        peak = [r['solver_peak_rss_bytes'] for r in rs if r.get('solver_peak_rss_bytes')]
        over = [r['solver_peak_rss_bytes'] / r['fglm']['operator_bytes'] for r in k
                if value(r, 'fglm.operator_bytes') and r.get('solver_peak_rss_bytes')]
        outcomes = collections.Counter((r['status'] or 'none') + (f" (exit {r['exit']})" if r.get('exit') else '')
                                       + (' flagged' if r['flagged'] else '') for r in rs)
        routes = sorted({str(value(r, 'fglm.route')) for r in k}) or ['–']
        print(f"| `{instance}` | {workers} | {arm} | {len(k)} / {len(rs)} | "
              + ' | '.join(seconds(k, STAGES[s]) for s in
                           ('conversion', 'operators', 'dependence', 'sequence', 'certificate', 'call'))
              + f" | {f'{max(peak) / GIB:.2f}' if peak else '–'} | "
              f"{f'{max(over):.2f}' if over else '–'} | {', '.join(routes)} | "
              f"{', '.join(f'{o} ×{n}' for o, n in sorted(outcomes.items()))} | "
              f"{', '.join(sorted({(r.get('digest') or '–')[:12] for r in k})) or '–'} |")

    print('\n## 2. Against Z0, paired by repetition inside a job\n')
    print('| Row | Workers | Arm ÷ `z0` | Pairs | Conversion: median [95% interval] | min–max | '
          'Peak: median ratio | Peak: largest ÷ largest |')
    print('|---|--:|---|--:|---|---|--:|--:|')
    for (instance, workers, arm), k in sorted(kept.items()):
        base = kept.get((instance, workers, 'z0'))
        if arm == 'z0' or not base or not k:
            continue
        n, text, span = ratio(k, base, 'conversion_ns', f'{instance} {workers} {arm} z0')
        if not n:
            continue
        peaks = bs.paired_ratios(by_rep(k, 'solver_peak_rss_bytes'), by_rep(base, 'solver_peak_rss_bytes'))
        largest = max(r['solver_peak_rss_bytes'] for r in k) / max(r['solver_peak_rss_bytes'] for r in base)
        print(f"| `{instance}` | {workers} | {arm} | {n} | {text} | {span} | "
              f"{f'{statistics.median(peaks):.3f}' if peaks else '–'} | {largest:.3f} |")

    print('\n## 3. Across worker counts, one arm, paired by repetition inside a job\n')
    print('| Row | Arm | Workers | Clock | Pairs | of which across two jobs | Median [95% interval] | min–max |')
    print('|---|---|---|---|--:|--:|---|---|')
    for (instance, workers, arm), k in sorted(kept.items()):
        for low in (8, 16):
            base = kept.get((instance, low, arm))
            if workers != 2 * low or not base or not k:
                continue
            for name in ('conversion', 'sequence', 'certificate', 'dependence'):
                seed = f'{instance} {arm} {workers} {low} {name}'
                n, text, span = ratio(k, base, STAGES[name], seed, alias)
                inside = ratio(k, base, STAGES[name], seed)[0]
                if n:
                    print(f"| `{instance}` | {arm} | {workers} ÷ {low} | {name} | {n} | {n - inside} | {text} | {span} |")

    print('\n## 4. Between arms of one cell, paired by repetition inside a job\n')
    print('| Row | Workers | Arms | Clock | Pairs | Median [95% interval] | min–max |')
    print('|---|--:|---|---|--:|---|---|')
    wanted = [('team8', 'walk'), ('team16', 'team8'), ('team32', 'team16'), ('ww32', 'z0'), ('ww32', 'flip')]
    for (instance, workers, arm), k in sorted(kept.items()):
        for cand, baseline in wanted:
            base = kept.get((instance, workers, baseline))
            if arm != cand or not base or not k:
                continue
            for name in ('dependence', 'conversion', 'sequence', 'certificate'):
                n, text, span = ratio(k, base, STAGES[name], f'{instance} {workers} {cand} {baseline} {name}')
                if n:
                    print(f"| `{instance}` | {workers} | {cand} ÷ {baseline} | {name} | {n} | {text} | {span} |")

    print('\n## 5. Digests\n')
    rows = collections.defaultdict(set)
    for r in records:
        if r['complete']:
            rows[r['instance']].add(r['digest'])
    one = sum(len(v) == 1 for v in rows.values())
    print(f'{len(rows)} rows completed an attempt; {one} returned one lex digest from every arm and count.')
    for instance, digests in sorted(rows.items()):
        print(f"- `{instance}`: {', '.join(sorted(d[:12] if d else 'none' for d in digests))}")


if __name__ == '__main__':
    main()
