#!/usr/bin/env python3
"""Records and tables of M45's standing panel (#2279).

    tables.py extract JOB_ID [JOB_ID ...] --out records.jsonl.gz    one line per attempt
    tables.py tables records.jsonl.gz > tables.md
    tables.py ledger JOB_ID [JOB_ID ...]                            child wall so far, seconds
    tables.py check records.jsonl.gz                                rc 1 when a rule of the read is broken

One clock an engine, as M43 read W: Zeebra's `call_ns`, grobx's `solve_ns` and msolve's F4
`overall(elapsed)` (10 ms resolution), the last two as `comparand_arm` reports them in
`engine_solve_ns`. A sample is an attempt that completed and that publication mode did not flag.
A ratio is the median of the per-repetition ratios inside one job with `tools/bench_stats.py`'s
paired bootstrap; a pair is one repetition of one job. The M43 column is computed the same way
from that read's committed records (`research/1911-integration`, `research/1908-z0`).
"""
import argparse
import collections
import gzip
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_stats as bs  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
GIB = 1 << 30
Z, G, MS, MF, ZP, GL = 'zeebra', 'grobx', 'msolve', 'msolve-f4', 'zeebra-point', 'grobx-lex'
COMPARANDS = (G, MS, MF)
COUNTS = (1, 8, 32)
AIR = [f'babybear/poseidon2-air-chain-{h}' for h in (1, 2, 3, 4)]
ROWS = {
    'm31/mq-dense-20-s20': ('planted MQ-20, 2³¹ − 1', 'planted MQ'),
    'gf31/mq-dense-20-s20': ('planted MQ-20, GF(31)', 'planted MQ'),
    'gf31/mq-dense-20-s1020': ('planted MQ-20, GF(31), held-out seed', 'planted MQ'),
    'babybear/mq-full-14-s0': ('MQ-14, BabyBear', 'dense MQ'),
    'goldilocks/mq-full-13-s0': ('MQ-13, Goldilocks', 'dense MQ'),
    'gamba/gamba-minrank_d_3_p_2_q_8_r_2-15': ('MinRank d=3 q=8, GF(32003)', 'MinRank and bilinear'),
    'babybear/bilinear-4x12-s1': ('bilinear 4×12, BabyBear', 'MinRank and bilinear'),
    'goldilocks/poseidon2-rf2-rp3-s0': ('Poseidon2 R_P = 3, Goldilocks', 'Poseidon2'),
    **{row: (f'AIR chain height {h}, BabyBear', 'AIR chain') for h, row in enumerate(AIR, 1)},
}
FAMILIES = ['planted MQ', 'dense MQ', 'MinRank and bilinear', 'Poseidon2', 'AIR chain']
ZEEBRA_KEYS = ('status', 'route', 'team', 'basis_sha256', 'basis_elements', 'call_ns', 'call_cpu_ns',
               'stop_class', 'error', 'point', 'point_route', 'point_outcome', 'point_returned_by',
               'point_verified', 'point_check_ns', 'post_call_ns')
ARM_KEYS = ('outcome', 'limit', 'detail', 'engine_solve_ns', 'engine_clock', 'solve_returned', 'basis_sha256',
            'basis_elements', 'peak_rss_bytes', 'version', 'tier')
LEX_KEYS = ('solve_ns', 'parse_ns', 'stopped', 'version', 'threads', 'basis_sha256')


def engine(arm):
    return GL if arm.startswith(GL) else arm


def extract(jobs, out):
    rows = []
    for job in jobs:
        base = JOBS_ROOT / job
        manifest = json.loads((base / 'manifest.json').read_text())
        entries = [json.loads(line) for line in (base / 'journal' / 'journal.jsonl').open()]
        verdicts = {e['exit_digest']: e['status'] for e in entries if e['kind'] == 'verdict'}
        for e in entries:
            if e['kind'] != 'exit':
                continue
            meta = e['metadata']
            lines = gzip.open(base / 'journal' / 'blobs' / f"{e['stdout']}.gz").read().decode().splitlines()
            try:
                reply = json.loads(lines[-1]) if lines else {}
            except ValueError:
                reply = {}
            contamination = meta.get('contamination') or {}
            verdict = contamination.get('verdict') or {}
            arm = engine(e['cell']['arm'])
            keys = ZEEBRA_KEYS if arm in (Z, ZP) else LEX_KEYS if arm == GL else ARM_KEYS
            row = dict(
                job=job, label=manifest['context']['job'], mode=manifest['mode'], attempt=meta['attempt_id'],
                **e['cell'], engine=arm, exit=meta['exit'], verdict=verdicts.get(e['digest']),
                flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons', []),
                binary_sha256=meta['binary_sha256'], process_wall_ns=meta['process_wall_ns'],
                solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
                cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                rest_load=(contamination.get('metrics') or {}).get('rest_load'),
                median_khz=(meta.get('freq') or {}).get('median_khz'))
            row.update({k: reply.get(k) for k in keys})
            row['outcome'], row['clock_ns'] = outcome_of(row)
            rows.append(row)
    with gzip.open(out, 'wt') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')
    print(f'{len(rows)} attempts, {sum(map(sample, rows))} samples, {sum(r["flagged"] for r in rows)} flagged, '
          f'{sum(r["process_wall_ns"] for r in rows) / 3.6e12:.3f} h of child wall', file=sys.stderr)


def outcome_of(r):
    """(outcome class of #2163, the engine's clock or None)."""
    if r['engine'] in (Z, ZP):
        if r['exit'] == 0 and r['status'] == 'complete':
            return 'completed', r['call_ns']
        stop = (r['stop_class'] or r['status'] or r['verdict'] or 'error').lower()
        return ('timeout' if 'time' in stop else 'memory' if 'memory' in stop or 'rss' in stop else 'error'), None
    if r['engine'] == GL:
        if r['exit'] == 0 and r['solve_ns'] is not None and not r['stopped']:
            return 'completed', r['solve_ns']
        return ('timeout' if r['verdict'] == 'timeout' or r['stopped'] else 'error'), None
    if r['outcome'] is None:
        return ('timeout' if r['verdict'] == 'timeout' else 'error'), None
    return r['outcome'], r['engine_solve_ns'] if r['outcome'] == 'completed' else None


def sample(r):
    return r['outcome'] == 'completed' and not r['flagged'] and bool(r['clock_ns'])


def load(path):
    return [json.loads(line) for line in gzip.open(path, 'rt')]


def cells_of(records):
    """(instance, workers) -> engine -> every attempt."""
    cells = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in records:
        cells[r['instance'], r['workers']][r['engine']].append(r)
    return cells


def pairs(a, b):
    """Per-repetition a ÷ b over the repetitions of one job in which both are samples."""
    pa = {(r['job'], r['rep']): r['clock_ns'] for r in a if sample(r)}
    pb = {(r['job'], r['rep']): r['clock_ns'] for r in b if sample(r)}
    return bs.paired_ratios(pa, pb)


def interval(ratios, seed):
    if not ratios:
        return None
    ci = bs.paired_ratio(ratios, seed=seed)
    return ci.median, ci.lo, ci.hi, len(ratios)


def show(ci, digits=3):
    if ci is None:
        return '–'
    med, lo, hi, n = ci
    return f'{med:.{digits}f} [{lo:.{digits}f}, {hi:.{digits}f}] ({n})' if n > 1 else f'{med:.{digits}f} (1)'


def seconds(rs, digits=None):
    got = [r['clock_ns'] for r in rs if sample(r)]
    if not got:
        return None
    m = statistics.median(got) / 1e9
    return f'{m:.{digits if digits is not None else (3 if m < 10 else 1)}f}'


def classes(rs):
    count = collections.Counter(('flagged ' if r['flagged'] else '') + r['outcome']
                                + (f" ({r['limit']})" if r.get('limit') else '') for r in rs)
    return ', '.join(f'{k} ×{n}' for k, n in sorted(count.items()))


def standing(ci):
    """win, loss or level for Zeebra; one pair is descriptive and takes the side of its point."""
    med, lo, hi, n = ci
    if n == 1:
        return 'win¹' if med < 1 else 'loss¹'
    return 'win' if hi < 1 else 'loss' if lo > 1 else 'level'


def cell_status(arms, comparand):
    """What the cell is when it has no ratio."""
    rs = arms.get(comparand)
    if not rs:
        return 'not read'
    kinds = {r['outcome'] for r in rs}
    if kinds == {'refused'}:
        return 'refused'
    zeebra = arms.get(Z) or []
    if not any(sample(r) for r in zeebra):
        return 'Zeebra: ' + classes(zeebra) if zeebra else 'not read'
    return 'comparand: ' + classes(rs)


def geomean(values):
    return math.exp(sum(map(math.log, values)) / len(values)) if values else None


# --- M43's panel, from its committed records ------------------------------------------------

M43_ARMS = {G: 'grobx-gb', MS: 'msolve-gb', MF: 'msolve-gb'}


def m43():
    """(instance, workers, comparand) -> (ratio, how): M43's final tree over grobx 0.202.1 and
    msolve 0.11.0. Paired inside one job of M43 I where both arms ran in it; otherwise the final
    tree's median over the comparand's median, M43 A's cell at one worker."""
    out = {}
    final = load(ROOT / 'research/1911-integration/records.jsonl.gz')
    z0 = load(ROOT / 'research/1908-z0/records.jsonl.gz')

    def ok(r):
        return r.get('complete') and not r['flagged'] and r.get('clock_ns')

    for instance in ROWS:
        for w in COUNTS:
            zs = [r for r in final if (r['instance'], r['workers'], r['arm']) == (instance, w, 'zeebra-f') and ok(r)]
            for comparand in (G, MS):
                arm = M43_ARMS[comparand]
                cs = [r for r in final if (r['instance'], r['workers'], r['arm']) == (instance, w, arm) and ok(r)]
                paired = bs.paired_ratios({(r['job'], r['rep']): r['clock_ns'] for r in zs},
                                          {(r['job'], r['rep']): r['clock_ns'] for r in cs})
                if paired:
                    out[instance, w, comparand] = (statistics.median(paired), 'paired')
                    continue
                how = 'medians, M43 I'
                if not cs:
                    cs = [r for r in z0 if (r['instance'], r['workers'], r['arm']) == (instance, w, arm) and ok(r)]
                    how = "medians, M43 A's comparand cell"
                if zs and cs:
                    out[instance, w, comparand] = (statistics.median(r['clock_ns'] for r in zs)
                                                   / statistics.median(r['clock_ns'] for r in cs), how)
    for (instance, w, comparand), v in list(out.items()):
        if comparand == MS:
            out[instance, w, MF] = v
    return out


# --- tables ----------------------------------------------------------------------------------

def jobs_table(records):
    print('## 0. Jobs and ledger\n')
    print('| Job | Label | Mode | Attempts | Samples | Flagged | Child wall (h) | Running total (h) | Load on the other CPUs |')
    print('|---|---|---|--:|--:|--:|--:|--:|---|')
    by_job = collections.defaultdict(list)
    for r in records:
        by_job[r['job']].append(r)
    total = 0
    for job, rs in by_job.items():
        wall = sum(r['process_wall_ns'] for r in rs) / 3.6e12
        total += wall
        loads = [r['rest_load'] for r in rs if r['rest_load'] is not None]
        span = f'{min(loads):.1f}–{max(loads):.1f}' if loads else '–'
        print(f"| `{job}` | {rs[0]['label'].replace('m45-l-panel-', '')} | {rs[0]['mode']} | {len(rs)} | "
              f"{sum(1 for r in rs if sample(r))} | {sum(r['flagged'] for r in rs)} | {wall:.2f} | {total:.2f} | {span} |")
    print(f'\nChild wall in all: {total:.2f} hours.\n')
    odd = [r for r in records if r['flagged'] or r['outcome'] not in ('completed', 'refused')]
    if odd:
        print('Attempts that are not samples (refusals apart):\n')
        for r in odd:
            print(f"- `{r['attempt']}` {r['arm']} on `{r['instance']}` at {r['workers']}: {r['outcome']}"
                  + (f" ({r.get('limit')})" if r.get('limit') else '')
                  + (f"; flagged: {', '.join(r['reasons'])}" if r['flagged'] else ''))
        print()


def cells_table(cells):
    print('## 1. Cells\n')
    print("Median of the engine's own clock in seconds over the samples (samples / attempts); a cell with no "
          'sample shows its outcome class. Peak is the largest attempt, GiB: the solver process for Zeebra, the '
          "comparand's own process for the others.\n")
    print('| Row | Engine | ' + ' | '.join(map(str, COUNTS)) + ' | Peak GiB |')
    print('|---|---|' + '--:|' * (len(COUNTS) + 1))
    for instance in ROWS:
        for arm in (Z,) + COMPARANDS:
            texts, peaks = [], []
            for w in COUNTS:
                rs = cells.get((instance, w), {}).get(arm)
                if not rs:
                    texts.append('–')
                    continue
                s = seconds(rs)
                texts.append(f'{s} ({sum(1 for r in rs if sample(r))}/{len(rs)})' if s else classes(rs))
                peaks += [(r['solver_peak_rss_bytes'] if arm == Z else r.get('peak_rss_bytes')) or 0 for r in rs]
            if any(t != '–' for t in texts):
                peak = f'{max(peaks) / GIB:.2f}' if peaks and max(peaks) else '–'
                print(f'| `{instance}` | {arm} | ' + ' | '.join(texts) + f' | {peak} |')
    print()


def ratios_of(cells):
    """(instance, workers, comparand) -> interval of Zeebra ÷ comparand."""
    out = {}
    for (instance, w), arms in cells.items():
        for comparand in COMPARANDS:
            ci = interval(pairs(arms.get(Z, []), arms.get(comparand, [])), f'{instance}/{w}/{comparand}')
            if ci:
                out[instance, w, comparand] = ci
    return out


def w_table(cells, ratios, before):
    print('## 2. W at equal counts: Zeebra over the comparand, paired inside a job\n')
    print('Below 1 Zeebra is faster. `[lo, hi]` is the 95% paired-bootstrap interval, `(n)` the pairs; one pair '
          'has no interval and its standing is marked `¹`. *M43* is the same cell of the previous panel (final '
          'tree `6c1e9ad3` over grobx 0.202.1 or msolve 0.11.0, which had one arm), and *change* is this ratio '
          'over that one: below 1 Zeebra stands better than it did.\n')
    print('| Row | Comparand | Workers | Zeebra ÷ comparand | Standing | M43 | Change |')
    print('|---|---|--:|--:|---|--:|--:|')
    for instance, (title, _) in ROWS.items():
        for comparand in COMPARANDS:
            for w in COUNTS:
                arms = cells.get((instance, w), {})
                if comparand not in arms:
                    continue
                ci = ratios.get((instance, w, comparand))
                old = before.get((instance, w, comparand))
                old_text = f'{old[0]:.3f}' + ('' if old[1] == 'paired' else '²') if old else '–'
                if ci:
                    change = f'{ci[0] / old[0]:.2f}' if old else '–'
                    print(f'| {title} | {comparand} | {w} | {show(ci)} | {standing(ci)} | {old_text} | {change} |')
                else:
                    print(f'| {title} | {comparand} | {w} | – | {cell_status(arms, comparand)} | {old_text} | – |')
    print('\n`²` divides medians of two jobs or two sessions (M43 I §2.6; at one worker, M43 I\'s final tree over '
          "M43 A's comparand cell).\n")
    print('### The same ratios, a row a line\n')
    print('Median paired ratio; `¹` one pair, *r* refused, *t* the comparand stopped at the wall, *z* Zeebra '
          'stopped, – not run.\n')
    print('| Row | ' + ' | '.join(f'{c} {w}' for c in COMPARANDS for w in COUNTS) + ' |')
    print('|---|' + '--:|' * (len(COMPARANDS) * len(COUNTS)))
    for instance, (title, _) in ROWS.items():
        line = []
        for comparand in COMPARANDS:
            for w in COUNTS:
                arms = cells.get((instance, w), {})
                ci = ratios.get((instance, w, comparand))
                if ci:
                    line.append(f'{ci[0]:.2f}' + ('¹' if ci[3] == 1 else ''))
                elif comparand in arms:
                    status = cell_status(arms, comparand)
                    line.append('*r*' if status == 'refused' else '*t*' if status.startswith('comparand: timeout')
                                else '*z*' if status.startswith('Zeebra:') else status)
                else:
                    line.append('–')
        print(f'| {title} | ' + ' | '.join(line) + ' |')
    print()


def tally(ratios, cells, rows, w, comparand):
    got = [ratios[r, w, comparand] for r in rows if (r, w, comparand) in ratios]
    kinds = collections.Counter(standing(ci).rstrip('¹') for ci in got)
    status = collections.Counter()
    for r in rows:
        arms = cells.get((r, w), {})
        if (r, w, comparand) not in ratios and comparand in arms:
            s = cell_status(arms, comparand)
            status['refused' if s == 'refused' else 'stopped' if s.startswith('comparand') else 'other'] += 1
    return got, kinds, status


def geomean_table(cells, ratios, before):
    print('## 3. Geometric means by family and worker count\n')
    print('The geometric mean of the cells\' median ratios, Zeebra ÷ comparand, with the cells it is over. '
          'Wins and losses need an interval wholly on one side of 1 (a single pair takes the side of its point); '
          'a refusal or a comparand stop is counted and enters no mean.\n')
    print('| Family | Comparand | Workers | Cells | Geometric mean | Wins | Level | Losses | Refused | Comparand stopped |')
    print('|---|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    groups = [(f, [r for r, (_, fam) in ROWS.items() if fam == f]) for f in FAMILIES]
    groups.append(('**workstation rows**', [r for r in ROWS if r not in AIR]))
    groups.append(('**all rows**', list(ROWS)))
    for family, rows in groups:
        for comparand in COMPARANDS:
            for w in COUNTS:
                got, kinds, status = tally(ratios, cells, rows, w, comparand)
                if not got and not status:
                    continue
                mean = geomean([ci[0] for ci in got])
                print(f"| {family} | {comparand} | {w} | {len(got)} | {f'{mean:.3f}' if mean else '–'} | "
                      f"{kinds['win']} | {kinds['level']} | {kinds['loss']} | {status['refused']} | {status['stopped']} |")
    print()
    print('### Against M43, on the cells both panels hold\n')
    print('| Comparand | Workers | Cells | Geometric mean, M45 | Geometric mean, M43 | Change |')
    print('|---|--:|--:|--:|--:|--:|')
    for comparand in COMPARANDS:
        for w in COUNTS:
            both = [(ratios[k][0], before[k][0]) for k in ratios if k[1:] == (w, comparand) and k in before]
            if both:
                new, old = geomean([a for a, _ in both]), geomean([b for _, b in both])
                print(f'| {comparand} | {w} | {len(both)} | {new:.3f} | {old:.3f} | {new / old:.2f} |')
    print('\nM43 read msolve 0.11.0 in one arm; both of 0.12.0\'s arms are set against it.\n')


def point_table(records):
    print('## 4. The AIR point: Zeebra\'s default point entry against grobx\'s lex pipeline\n')
    print("Zeebra's clock is the call that returns one point, verified against the input after the call; "
          "grobx's is `solve_ns` of its lex request, which ends at a lex basis and returns no point.\n")
    cells = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in records:
        if r['engine'] in (ZP, GL):
            cells[r['instance'], r['workers']][r['engine']].append(r)
    print('*With the check* adds the verification of the point (`point_check_ns`, outside the call) to '
          "Zeebra's side of each pair.\n")
    print('| Row | Workers | Zeebra (s) | min–max | Points | grobx lex (s) | min–max | Zeebra ÷ grobx, paired | '
          'Reading | With the check |')
    print('|---|--:|--:|---|---|--:|---|--:|---|--:|')
    for (instance, w), arms in sorted(cells.items()):
        zs, gs = arms.get(ZP, []), arms.get(GL, [])
        ci = interval(pairs(zs, gs), f'{instance}/{w}/point')
        found = sum(1 for r in zs if r['point_outcome'] == 'found' and r['point_verified'] is True)
        how = ', '.join(sorted({str(r['point_returned_by']) for r in zs}))
        reading = '–'
        if ci:
            reading = ('faster' if ci[2] < 1 else 'slower' if ci[1] > 1 else 'not separated from 1') \
                if ci[3] > 1 else ('faster¹' if ci[0] < 1 else 'slower¹')

        def span(rs):
            got = [r['clock_ns'] / 1e9 for r in rs if sample(r)]
            return f'{min(got):.3f}–{max(got):.3f}' if got else '–'
        checked = [dict(r, clock_ns=r['clock_ns'] + (r['point_check_ns'] or 0)) for r in zs if sample(r)]
        print(f"| {ROWS[instance][0]} | {w} | {seconds(zs, 3) or classes(zs)} | {span(zs)} | "
              f"{found}/{len(zs)} found and verified, by {how} | {seconds(gs, 3) or classes(gs)} | {span(gs)} | "
              f"{show(ci)} | {reading} | {show(interval(pairs(checked, gs), f'{instance}/{w}/checked'))} |")
    print()


def digests_table(cells):
    print('## 5. Agreement\n')
    print("One `reduced-basis-v1` digest a row from Zeebra and grobx; msolve reports the basis's size.\n")
    print('| Row | Digests, Zeebra and grobx | Agree | Basis elements, Zeebra | msolve | msolve-f4 |')
    print('|---|---|---|--:|--:|--:|')
    bad = 0
    for instance in ROWS:
        digests = collections.defaultdict(set)
        sizes = collections.defaultdict(set)
        for (i, _), arms in cells.items():
            if i != instance:
                continue
            for arm in (Z,) + COMPARANDS:
                for r in arms.get(arm, []):
                    if r['outcome'] != 'completed':
                        continue
                    if r.get('basis_sha256'):
                        digests[arm].add(r['basis_sha256'])
                    if r.get('basis_elements'):
                        sizes[arm].add(r['basis_elements'])
        every = digests[Z] | digests[G]
        if not every:
            continue
        agree = len(every) == 1 and (not digests[G] or digests[G] == digests[Z])
        bad += not agree
        size = lambda arm: ', '.join(map(str, sorted(sizes[arm]))) or '–'  # noqa: E731
        print(f"| `{instance}` | {', '.join(sorted(d[:12] for d in every))} | "
              f"{'yes' if agree else '**NO**'}{'' if digests[G] else ' (Zeebra only)'} | {size(Z)} | {size(MS)} | {size(MF)} |")
    print()
    return bad


def check(records):
    """The rules a figure of this read rests on."""
    out = []
    for r in records:
        where = f"{r['attempt']} {r['arm']} {r['instance']} w{r['workers']} rep {r['rep']}"
        if r['engine'] == ZP and r['outcome'] == 'completed' and not (
                r['point_outcome'] == 'found' and r['point_verified'] is True):
            out.append(f'{where}: point {r["point_outcome"]!r}, verified {r["point_verified"]!r}')
        if r['engine'] in COMPARANDS and r['outcome'] == 'error':
            out.append(f'{where}: error ({r.get("detail")})')
        if r['mode'] != 'publication':
            out.append(f'{where}: a {r["mode"]}-mode attempt')
    by = collections.defaultdict(set)
    for r in records:
        if r['engine'] in (Z, G) and r['outcome'] == 'completed' and r.get('basis_sha256'):
            by[r['instance']].add(r['basis_sha256'])
    out += [f'{i}: {len(v)} basis digests' for i, v in by.items() if len(v) > 1]
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('jobs', nargs='+')
    e.add_argument('--out', required=True)
    for name in ('tables', 'check'):
        sub.add_parser(name).add_argument('records')
    sub.add_parser('ledger').add_argument('jobs', nargs='+')
    a = p.parse_args()
    if a.command == 'extract':
        extract(a.jobs, a.out)
        return 0
    if a.command == 'ledger':
        total = 0
        for job in a.jobs:
            journal = JOBS_ROOT / job / 'journal' / 'journal.jsonl'
            if journal.is_file():
                total += sum(json.loads(line)['metadata']['process_wall_ns'] for line in journal.open()
                             if '"kind": "exit"' in line or '"kind":"exit"' in line)
        print(round(total / 1e9))
        return 0
    records = load(a.records)
    if a.command == 'check':
        found = check(records)
        print('\n'.join(found) if found else 'clean')
        return 1 if found else 0
    basis = [r for r in records if r['engine'] not in (ZP, GL)]
    cells = cells_of(basis)
    ratios, before = ratios_of(cells), m43()
    print('# M45 L: the standing panel (#2279)\n')
    print('Generated by `tables.py tables` from `records.jsonl.gz`; the note is '
          '[`docs/research/m45-l-panel.md`](../../docs/research/m45-l-panel.md).\n')
    jobs_table(records)
    cells_table(cells)
    w_table(cells, ratios, before)
    geomean_table(cells, ratios, before)
    point_table(records)
    digests_table(cells)
    return 0


if __name__ == '__main__':
    sys.exit(main())
