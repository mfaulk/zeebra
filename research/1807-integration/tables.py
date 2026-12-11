#!/usr/bin/env python3
"""Records and tables of M42's integration read (#1807).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz [--m41 ../1732-z0/records.jsonl.gz] > tables.md

The record shape and the clocks are `../1804-z0/tables.py`'s: `total_ns` of the point pipeline for
`T-PT1`, the library call for `T-GB`, the conversion clock beside the call for `T-GB-conv`. A
sample is an attempt that completed and that its job's mode did not flag. A ratio is the median of
the per-repetition ratios inside one job with `tools/bench_stats.py`'s paired 95% interval and the
number of pairs; a cell read once is printed with `¹`.
"""
import argparse
import collections
import importlib.util
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('z0_tables', HERE.parent / '1804-z0' / 'tables.py')
z0t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(z0t)

COUNTS = (1, 8, 16, 32)
FINAL, Z0P, GROBX = 'zeebra-point', 'z0-point', 'grobx-point'
# The pipeline package A froze on the row, or on its family's development rows of that width
# (m42-a-z0.md §3.1): grobx's exact lex pipeline at 8 workers, or Zeebra's own route at Z0 at 32.
OWN = ('mq-dense-18-s18', 'mq-dense-16-s16')
CONFIRMATION = ('pt-poseidon2-rf2-rp2-s1', 'pt-poseidon2-rf2-rp3-s3', 'mq-dense-16-s16',
                'mq-dense-20-s1020', 'goldilocks/mq-dense-18-s18')
P_AT_Z0 = {'goldilocks/pt-poseidon2-rf2-rp2-s0': 1.06, 'goldilocks/pt-poseidon2-rf2-rp2-s2': 1.03,
           'koalabear/pt-poseidon2-rf2-rp3-s0': 1.73, 'koalabear/pt-poseidon2-rf2-rp3-s2': 1.77,
           'm31/mq-dense-18-s18': 1.00, 'w59/mq-dense-18-s18': 1.00, 'gf31/mq-dense-18-s18': 1.63}


def cell_arm(cells, instance, arm, w):
    """The Zeebra point arm's one-worker cells are their own manifest arm (`-w1`)."""
    return cells.get((instance, arm, w)) or cells.get((instance, arm + '-w1', w))


def fastest(cells, instance, arm):
    best = [(z0t.median(cell_arm(cells, instance, arm, w)), w) for w in COUNTS
            if cell_arm(cells, instance, arm, w)]
    return min(best) if best else None


def ratio(num, den, seed):
    pair = z0t.paired(num or [], den or [], seed)
    if not pair:
        return '–', None
    ci, n = pair
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}] ({n})', ci.median


def baseline_of(instance):
    own = any(instance.endswith(name) for name in OWN) and not instance.startswith('gf31/')
    return (Z0P, 32, 'Zeebra at Z0, 32 (gain)') if own else (GROBX, 8, 'grobx at 8')


def split_of(instance):
    return 'confirmation' if any(key in instance for key in CONFIRMATION) else 'development'


def point_tables(records, out):
    cells = z0t.samples(records, 'T-PT1')
    instances = z0t.instances(records, 'T-PT1')
    out.append('## 1. `T-PT1`: time to one verified point\n')
    out.append('Median seconds of `total_ns` over the clean attempts that returned a verified point '
               '(samples); a cell with none shows what its attempts did.\n')
    out.append('| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB | D |')
    out.append('|---|---|--:|--:|--:|--:|--:|--:|')
    for instance in instances:
        for arm in (FINAL, Z0P, GROBX):
            row, peak, dimension, any_ran = [], [], None, False
            for w in COUNTS:
                cell = cell_arm(cells, instance, arm, w)
                names = (arm, arm + '-w1')
                ran = [r for r in records if r['kind'] == 'T-PT1' and r['instance'] == instance
                       and r['arm'] in names and r['workers'] == w]
                any_ran = any_ran or bool(ran)
                if cell:
                    row.append(f'{z0t.show(cell, digits=2)} ({len(cell)})')
                elif ran:
                    row.append(', '.join(sorted({(r['status'] or r['stop'] or 'no-answer')
                                                 + (' (flagged)' if r['flagged'] else '') for r in ran})))
                else:
                    row.append('–')
                peak += cell or []
                dimension = dimension or next((r['quotient_dimension'] for r in cell or ran
                                               if r.get('quotient_dimension')), None)
            if any_ran:
                out.append(f'| `{instance}` | {arm} | ' + ' | '.join(row)
                           + f' | {z0t.gib(peak)} | {dimension or "–"} |')
    out.append('\n### P against the frozen baseline\n')
    out.append('The final tree at its fastest count over the frozen pipeline, both read in this job. '
               '`P` is median over median; the paired figure is the median of the per-repetition '
               'ratios at those counts. `Final ÷ Z0` is the final tree over the Z0 binary at 32 '
               'workers, paired.\n')
    out.append('| Row | Split | Frozen baseline | s | Final at | s | P | Paired final ÷ baseline (n) | '
               'P at Z0 | Final ÷ Z0 at 32 (n) | Final ÷ grobx at 8 (n) |')
    out.append('|---|---|---|--:|--:|--:|--:|---|--:|---|---|')
    for instance in instances:
        arm, count, label = baseline_of(instance)
        base, own = cells.get((instance, arm, count)), fastest(cells, instance, FINAL)
        if not base or not own:
            continue
        mine = cell_arm(cells, instance, FINAL, own[1])
        text, _ = ratio(mine, base, f'{instance} P')
        against_z0, _ = ratio(cells.get((instance, FINAL, 32)), cells.get((instance, Z0P, 32)),
                              f'{instance} z0')
        against_grobx, _ = ratio(mine, cells.get((instance, GROBX, 8)), f'{instance} grobx')
        at_z0 = P_AT_Z0.get(instance)
        out.append(f'| `{instance}` | {split_of(instance)} | {label} | {z0t.median(base):.2f} | {own[1]} | '
                   f'{own[0]:.2f} | {own[0] / z0t.median(base):.2f} | {text} | '
                   f'{f"{at_z0:.2f}" if at_z0 else "not read"} | {against_z0} | {against_grobx} |')
    out.append('\n### Stages at each arm\'s fastest count\n')
    names = ('basis', 'conversion', 'operators', 'sequence', 'dependence', 'extraction', 'check')
    out.append('| Row | Arm | at | ' + ' | '.join(names) + ' |')
    out.append('|---|---|--:|' + '--:|' * len(names))
    for instance in instances:
        for arm in (FINAL, Z0P, GROBX):
            best = fastest(cells, instance, arm)
            if not best:
                continue
            row = []
            for key in names:
                values = [r['stages'].get(key + '_ns', r['stages'].get(key))
                          for r in cell_arm(cells, instance, arm, best[1]) if r.get('stages')]
                values = [v for v in values if v is not None]
                row.append(f'{statistics.median(values) / 1e9:.2f}' if values else '–')
            out.append(f'| `{instance}` | {arm} | {best[1]} | ' + ' | '.join(row) + ' |')
    rest = [r for r in records if r['kind'] == 'T-PT1' and not r['complete']]
    if rest:
        out.append('\n### Attempts that returned no verified point\n')
        out.append('| Row | Arm | Workers | Outcome | Reason | Seconds | Flagged |')
        out.append('|---|---|--:|---|---|--:|---|')
        for r in rest:
            seconds = (r.get('clock_ns') or r.get('process_wall_ns') or 0) / 1e9
            out.append(f"| `{r['instance']}` | {r['arm']} | {r['workers']} | {r['status']} | "
                       f"{r.get('reason') or r.get('stop') or '–'} | {seconds:.1f} | {r['flagged']} |")


def pair_tables(records, out, kind, title, clock, guards):
    chosen = [r for r in records if r['kind'] == kind and ('guard' in (r['label'] or '')) == guards]
    if not chosen:
        return
    cells = z0t.samples(chosen, kind, clock)
    out.append(f'\n## {title}\n')
    out.append('| Row | Workers | Z0 (s) | Final (s) | Final ÷ Z0 (n) | Peak GiB, Z0 / final | Digest | '
               'Route, team at the final tree |')
    out.append('|---|--:|--:|--:|---|---|---|---|')
    worst = collections.defaultdict(list)
    for instance in z0t.instances(chosen, kind):
        for w in COUNTS:
            old, new = cells.get((instance, 'zeebra-z0', w)), cells.get((instance, 'zeebra-final', w))
            ran = [r for r in chosen if r['instance'] == instance and r['workers'] == w]
            if not ran:
                continue
            if not old or not new:
                seen = sorted({f"{r['arm']}: {r['status'] or r['stop'] or 'no-answer'}"
                               + (' (flagged)' if r['flagged'] else '') for r in ran})
                out.append(f'| `{instance}` | {w} | {z0t.show(old, clock, 2)} | {z0t.show(new, clock, 2)} | '
                           f'– | – | – | {"; ".join(seen)} |')
                continue
            pairs = [dict(r, clock_ns=r[clock]) for r in new], [dict(r, clock_ns=r[clock]) for r in old]
            text, value = ratio(*pairs, f'{instance} {w} {clock}')
            if value is None:
                value = z0t.median(new, clock) / z0t.median(old, clock)
                text = f'{value:.3f}¹'
            worst[instance.split('/')[0], w].append((value, instance))
            digests = {r.get('digest') for r in old + new}
            routes = sorted({f"{r.get('route')}, {r.get('team')}"
                             + (f", {r['fglm'].get('route')} conversion" if r.get('fglm') else '')
                             for r in new})
            out.append(f'| `{instance}` | {w} | {z0t.show(old, clock, 2)} | {z0t.show(new, clock, 2)} | {text} | '
                       f'{z0t.gib(old)} / {z0t.gib(new)} | {"equal" if len(digests) == 1 else "DIFFERENT"} | '
                       f'{"; ".join(routes)} |')
    if guards:
        out.append('\nFinal ÷ Z0 by field and count, over the rows\' medians:\n')
        out.append('| Field | Workers | Rows | Smallest | Median | Largest | Row of the largest |')
        out.append('|---|--:|--:|--:|--:|--:|---|')
        for (field, w), values in sorted(worst.items()):
            values.sort()
            out.append(f'| {field} | {w} | {len(values)} | {values[0][0]:.3f} | '
                       f'{statistics.median(v for v, _ in values):.3f} | {values[-1][0]:.3f} | `{values[-1][1]}` |')


def w_tables(records, out, m41):
    """Each tree's panel median over package A's comparand medians of 2026-12-08 (M41)."""
    chosen = [r for r in records if r['kind'] == 'T-GB' and 'guard' not in (r['label'] or '')]
    cells = z0t.samples(chosen, 'T-GB')
    out.append('\n### W at one worker, at 8, and fastest against fastest\n')
    out.append('This session\'s Zeebra median ÷ the comparand\'s median of 2026-12-08 '
               '(`research/1732-z0/`): a cross-session ratio, Z0 / final tree.\n')
    out.append('| Row | Comparand | 1 | 8 | Fastest ÷ fastest | Zeebra at | Comparand at |')
    out.append('|---|---|---|---|---|---|--:|')
    for instance in z0t.instances(chosen, 'T-GB'):
        for library in ('grobx', 'msolve'):
            theirs = {w: m41[(instance, library, w)] for w in COUNTS if (instance, library, w) in m41}
            if not theirs:
                continue
            best = min((s, w) for w, s in theirs.items())
            row = []
            for w in (1, 8):
                both = [cells.get((instance, arm, w)) for arm in ('zeebra-z0', 'zeebra-final')]
                row.append(' / '.join(f'{z0t.median(c) / theirs[w]:.2f}' + ('¹' if len(c) < 2 else '')
                                      if c and w in theirs else '–' for c in both))
            own = [z0t.fastest(cells, instance, arm) for arm in ('zeebra-z0', 'zeebra-final')]
            out.append(f'| `{instance}` | {library} | ' + ' | '.join(row) + ' | '
                       + ' / '.join(f'{o[0] / best[0]:.2f}' if o else '–' for o in own) + ' | '
                       + ' / '.join(str(o[1]) if o else '–' for o in own) + f' | {best[1]} |')
    out.append('\n32 ÷ 8 workers, Z0 / final tree:\n')
    out.append('| Row | 32 ÷ 8 |')
    out.append('|---|---|')
    for instance in z0t.instances(chosen, 'T-GB'):
        both = []
        for arm in ('zeebra-z0', 'zeebra-final'):
            a, b = cells.get((instance, arm, 32)), cells.get((instance, arm, 8))
            both.append(f'{z0t.median(a) / z0t.median(b):.2f}' if a and b else '–')
        out.append(f'| `{instance}` | ' + ' / '.join(both) + ' |')


def tables(a):
    records = z0t.load(a.records)
    out = ['# M42 integration read: tables (#1807)\n',
           'Generated by `tables.py tables` from `records.jsonl.gz`; do not edit. '
           f'{len(records)} attempts, {sum(r["flagged"] for r in records)} flagged, '
           f'{sum(r["quiet"] for r in records)} quiet by publication mode\'s rules. Jobs and modes: '
           + ', '.join(f'`{label}` {mode}' for label, mode in
                       sorted({(r['label'], r['mode']) for r in records})) + '.\n']
    point_tables(records, out)
    pair_tables(records, out, 'T-GB', '2. `T-GB`: M41\'s panel, the final tree beside Z0', 'clock_ns', False)
    if a.m41:
        w_tables(records, out, z0t.m41_cells(a.m41))
    pair_tables(records, out, 'T-GB-conv', '3. `T-GB-conv`: conversion clock, the final tree beside Z0',
                'conversion_ns', False)
    pair_tables(records, out, 'T-GB-conv', '3a. `T-GB-conv`: the whole call', 'clock_ns', False)
    pair_tables(records, out, 'T-GB', '4. Guards: M40\'s rows, the final tree beside Z0', 'clock_ns', True)
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.add_argument('--m41', help="package A's records of M41, for the comparand medians")
    a = p.parse_args()
    z0t.extract(a) if a.command == 'extract' else tables(a)


if __name__ == '__main__':
    main()
