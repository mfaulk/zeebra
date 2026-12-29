#!/usr/bin/env python3
"""M46 I, the integration read (#2460): records, ledger and tables of the read's jobs.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...            # child wall spent, in seconds
    tables.py flagged records.jsonl.gz     # guard cells holding a flagged attempt, as ROW:WORKERS,...
    tables.py tables records.jsonl.gz > tables.md
    tables.py comparands JOB_ID... --out comparands.jsonl.gz    # extract, then print the table
    tables.py scored records.jsonl.gz      # the scored cells: every pair's range, peaks, attempts

Everything but `flagged` is #2277's `tables.py` with this read's arms: `final` pairs with `z0`,
`cand` (main with #2517) with `base`, and `final` with each comparand, per repetition inside one
job, on the engine's `call_ns` and the solver's peak resident size. The gates are plan section
4's. A cell read by more than one job pools its pairs; a pair is always inside one job. An arm is `<group>-<arm>`; #1916's pinned manifest names its arms `z0` and `new`, which are
read as `air-z0` and `air-final`.
"""
import contextlib
import importlib.util
import io
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('tables_2277', HERE.parent / '2277-combined' / 'tables.py')
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
T.HERE = HERE
T.PAIRS = [('final', 'z0'), ('cand', 'base'), ('final', 'msolve'), ('final', 'grobx')]
T.TITLES = dict(guard="Guards: M40's 24 rows",
                wide='Bilinear 4×12, held out', air='AIR chain heights 1–4, basis',
                airc='AIR chain heights 1–4, basis, beside the comparands',
                b8='Bilinear 8×8 at BabyBear', g8='Bilinear 8×8 at Goldilocks',
                probe='#2339: main with #2517 (`cand`) against main (`base`), the point task')
PREFIXES = ('m46-i-', 'm46-c-scored-', 'm46-w-')
load_2277 = T.load


def load(path):
    records = load_2277(path)
    for r in records:
        if not r['arm']:  # no hyphen in the manifest's arm name: #1916's pinned manifest
            r['group'], r['arm'] = 'air', {'new': 'final'}.get(r['group'], r['group'])
        if r['group'] in ('guard1', 'guard8', 'guard32'):  # a re-read's cells pool with `guards`'
            r['group'] = 'guard'
        for prefix in PREFIXES:
            r['short'] = r['short'].removeprefix(prefix)
    return records


T.load = load
pair_2277 = T.pair


def pair(cells, num, den, label):
    # #2277's block also pairs every arm it does not know against `z0` and `cand`; here those
    # are the denominators of PAIRS read upside down.
    if (num, den) not in T.PAIRS:
        return None, None
    return pair_2277(cells, num, den, label)


T.pair = pair


def comparands(jobs, out):
    """`air-comparands`: the final tree beside grobx and msolve, with #2279's extraction and clocks
    (Zeebra's `call_ns`, grobx's and msolve's `engine_solve_ns`), paired by repetition."""
    spec = importlib.util.spec_from_file_location('tables_2279', HERE.parent / '2279-panel' / 'tables.py')
    P = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(P)
    P.engine = lambda arm: {'airc-final': P.Z}.get(arm, arm.removeprefix('airc-'))
    P.extract(jobs, out)
    cells = P.cells_of(P.load(out))
    print('| Row | Workers | Final (s) | Comparand | Comparand (s) | Samples | Final ÷ comparand [95%] (pairs) | '
          'Largest peak, final / comparand (GiB) | One digest (grobx) or basis size (msolve) |')
    print('|---|--:|--:|---|--:|--:|--:|--:|---|')
    for (inst, w), arms in sorted(cells.items()):
        for name in (P.G, P.MS):
            if name not in arms:
                continue
            ci = P.interval(P.pairs(arms[P.Z], arms[name]), f'{inst} {w} final {name}')
            peak_z = max((r['solver_peak_rss_bytes'] or 0) for r in arms[P.Z]) / P.GIB
            peak_c = max((r.get('peak_rss_bytes') or 0) for r in arms[name]) / P.GIB
            # grobx reports the `reduced-basis-v1` digest; msolve reports the basis's size.
            key = 'basis_sha256' if name == P.G else 'basis_elements'
            digests = {r.get(key) for r in arms[P.Z] + arms[name] if P.sample(r)}
            n = sum(1 for r in arms[name] if P.sample(r))
            print(f'| `{inst}` | {w} | {P.seconds(arms[P.Z])} | {name} | {P.seconds(arms[name])} | '
                  f'{n} / {len(arms[name])} | {P.show(ci)} | {peak_z:.2f} / {peak_c:.2f} | '
                  f"{'yes' if len(digests) == 1 else 'no: ' + str(len(digests))} |")


def scored(path):
    """One line a scored cell, `final` ÷ `z0`: the pairs' range beside the interval, and the peaks."""
    records = load(path)
    print('| Cell | Workers | Job | Pairs | Z0 (s), min–max | Final (s), min–max | Final ÷ Z0 [95%] | Pairs\' range | '
          'Peak ratio, median / worst pair | Largest peak, Z0 / final (GiB) | One digest |')
    print('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for group in ('wide', 'b8', 'g8', 'air'):
        for (inst, w), cells in sorted(T.cells_of(records, group).items()):
            z = {r['rep']: r for r in cells.get('z0', [])}
            f = {r['rep']: r for r in cells.get('final', [])}
            reps = sorted(set(z) & set(f))
            if not reps:
                continue
            call, peak = T.t2242.call, T.t2242.peak
            rs = [call(f[k]) / call(z[k]) for k in reps]
            ps = [peak(f[k]) / peak(z[k]) for k in reps]
            ci = T.bs.paired_ratio(rs, seed=f'{group} {inst} {w} final z0')
            span = lambda rows: (f'{T.statistics.median(call(r) for r in rows) / 1e9:.3f}, '
                                 f'{min(call(r) for r in rows) / 1e9:.3f}–{max(call(r) for r in rows) / 1e9:.3f}')
            digests = {r.get('digest') for r in list(z.values()) + list(f.values())}
            jobs = ', '.join(sorted({f'`{r["job"]}`' for r in z.values()}))
            print(f'| `{inst}` | {w} | {jobs} | {len(reps)} | {span([z[k] for k in reps])} | {span([f[k] for k in reps])} | '
                  f'{T.t2242.fmt(ci)} | {min(rs):.3f}–{max(rs):.3f} | {T.statistics.median(ps):.3f} / {max(ps):.3f} | '
                  f'{max(peak(r) for r in z.values()) / 2**30:.2f} / {max(peak(r) for r in f.values()) / 2**30:.2f} | '
                  f"{'yes' if len(digests) == 1 and None not in digests else 'NO'} |")


def flagged(path):
    cells = sorted({f"{r['instance']}:{r['workers']}" for r in load(path)
                    if r['group'].startswith('guard') and r['flagged']})
    print(','.join(cells))
    return 0 if cells else 1


def main():
    if len(sys.argv) >= 5 and sys.argv[1] == 'comparands' and sys.argv[-2] == '--out':
        comparands(sys.argv[2:-2], sys.argv[-1])
        return
    if len(sys.argv) == 3 and sys.argv[1] == 'scored':
        scored(sys.argv[2])
        return
    if len(sys.argv) == 3 and sys.argv[1] == 'flagged':
        sys.exit(flagged(sys.argv[2]))
    if len(sys.argv) >= 2 and sys.argv[1] == 'tables':
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            T.main()
        text = out.getvalue()
        text = text.replace('# M45 S, the combined read: tables (#2277)', '# M46 I, the integration read: tables (#2460)')
        text = text.replace(f' against a budget of {T.BUDGET} s', '')
        text = text.replace('`cand` is the candidate tree with no flag, `ranked` the same binary under '
                            '`--ranked-on-bilinear`, `final` the final tree with no flag, `z0` Z0.',
                            '`final` is the final tree with no flag, `z0` Z0; in the `probe` group `base` is main '
                            'before the freeze and `cand` that commit with #2517; `msolve` is msolve 0.12.0 as it '
                            'ships and `grobx` grobx 0.202.2.')
        sys.stdout.write(text)
        return
    T.main()


if __name__ == '__main__':
    main()
