#!/usr/bin/env python3
"""M49 C (#2753): records and tables of the AIR count.

    tables.py extract JOB_ID... --out records.jsonl.gz
    tables.py tables > tables.md

A cell's seconds are the median of the engine's clock (`call_ns`, or grobx's `engine_solve_ns`)
over the attempts that completed unflagged. Ratios are paired within a repetition of one job,
with #2279's bootstrap interval. The stage split is `main-staged`'s; stage milliseconds *on Z0*
scale each staged median by Z0's call over the staged call in that cell (the clocks cost 4-12%,
so a staged call is never a timing). Projections are in section 6 and their models in the note.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import math
import pathlib
import re
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
HEIGHTS = (1, 2, 3, 4)
WORKERS = (1, 8, 32)
ROW = 'babybear/poseidon2-air-chain-{}'
ZEEBRA = ('z0', 'main', 'main-staged')
ZKEYS = ('status', 'route', 'team', 'basis_sha256', 'basis_elements', 'call_ns', 'call_cpu_ns', 'call_peak_rss_bytes',
         'stop_class', 'error', 'stages', 'remainder_stages', 'counters', 'max_matrix_rows', 'max_matrix_columns')
GKEYS = ('outcome', 'engine_solve_ns', 'basis_sha256', 'basis_elements', 'peak_rss_bytes', 'version')
ROUND_NUM = ('pairs', 'rows', 'columns', 'entries', 'zero', 'reductions', 'subtracted', 'given', 'kept')
ROUND_TIME = ('select', 'symbolic', 'encode', 'reduce', 'backsub', 'record', 'decode', 'update')
# The inputs' terms, from grobx's `inputs` line (`terms=`), for the dispatcher's cost a term.


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def fields(line):
    return {k: v for k, v in re.findall(r'(?<= )([a-z-]+)=(\S+)', line)}


def num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None


def parse_report(text):
    """grobx's call report: sums over its `round` lines by run, and the other phases' clocks."""
    out = dict(runs=[], phases=collections.defaultdict(float), phase_counts=collections.Counter())
    run = None
    for line in text.splitlines():
        parts = line.split(' ', 2)
        if len(parts) < 2:
            continue
        kind, f = parts[1], fields(' ' + (parts[2] if len(parts) > 2 else ''))
        if kind == 'run':
            run = dict(engine=f.get('engine'), why=f.get('why'), rounds=0, **{k: 0 for k in ROUND_NUM},
                       **{f't_{k}': 0.0 for k in ROUND_TIME})
            out['runs'].append(run)
        elif kind == 'round' and run is not None:
            run['rounds'] += 1
            for k in ROUND_NUM:
                run[k] += int(num(f.get(k)) or 0)
            for k in ROUND_TIME:
                run[f't_{k}'] += num(f.get(k)) or 0.0
        elif kind == 'ran' and run is not None:
            run['time'] = num(f.get('time'))
            run['outcome'] = f.get('outcome')
        elif kind in ('inputs', 'substitute', 'echelon', 'enter', 'tails', 'text'):
            t = num(f.get('time' if kind != 'inputs' else 'read'))
            out['phases'][kind] += t or 0.0
            out['phase_counts'][kind] += 1
            if kind == 'inputs':
                out['input_terms'] = int(num(f.get('terms')) or 0)
            if kind == 'enter':
                out.setdefault('enter_pairs', []).append(int(num(f.get('pairs')) or 0))
            if kind == 'tails':
                out.setdefault('tails_members', []).append(int(num(f.get('members')) or 0))
        elif kind == 'inter':
            out['phases']['inter'] += sum(num(f.get(k)) or 0.0 for k in ('symbolic', 'encode', 'reduce', 'decode'))
        elif kind == 'end':
            out['end_time'] = num(f.get('time'))
            out['rss_peak'] = int(num(f.get('process-rss-peak')) or 0)
            out['rss_start'] = int(num(f.get('process-rss-start')) or 0)
    out['phases'] = dict(out['phases'])
    out['phase_counts'] = dict(out['phase_counts'])
    return out


def kept_report(manifest, arm_name, cell):
    arm = next(a for a in manifest['arms'] if a['name'] == arm_name)
    template = arm['argv'][arm['argv'].index('--work-dir') + 1]
    path = pathlib.Path(template.format(instance=cell['instance'], workers=cell['workers'], rep=cell['rep']))
    log = path / 'comparand.log'
    if not log.exists():
        return None
    for line in log.open():
        if line.startswith('{"allocator"') or '"report"' in line[:200] or '"report":' in line:
            try:
                d = json.loads(line)
            except ValueError:
                continue
            if 'report' in d:
                return dict(report=parse_report(d['report']), parse_ns=d.get('parse_ns'), solve_ns=d.get('solve_ns'),
                            call_peak_rss_bytes=d.get('call_peak_rss_bytes'), stats=d.get('stats'))
    return None


def extract(jobs, out):
    rows = []
    for job in jobs:
        base = JOBS_ROOT / job
        manifest = json.loads((base / 'manifest.json').read_text())
        for e in (json.loads(line) for line in (base / 'journal' / 'journal.jsonl').open()):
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
            cell = e['cell']
            row = dict(job=job, label=manifest['context']['job'], mode=manifest['mode'], attempt=meta['attempt_id'],
                       **cell, exit=meta['exit'], flagged=bool(verdict.get('contaminated')),
                       reasons=verdict.get('reasons', []), binary_sha256=meta['binary_sha256'],
                       process_wall_ns=meta['process_wall_ns'], solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
                       rest_load=(contamination.get('metrics') or {}).get('rest_load'),
                       median_khz=(meta.get('freq') or {}).get('median_khz'))
            library = next(a['library'] for a in manifest['arms'] if a['name'] == cell['arm'])
            if library == 'zeebra':
                row.update({k: reply.get(k) for k in ZKEYS})
                ok = meta['exit'] == 0 and reply.get('status') == 'complete'
                row['clock_ns'] = reply.get('call_ns') if ok else None
            else:
                row.update({k: reply.get(k) for k in GKEYS})
                row['clock_ns'] = reply.get('engine_solve_ns') if reply.get('outcome') == 'completed' else None
                row['grobx'] = kept_report(manifest, cell['arm'], cell)
            rows.append(row)
    with gzip.open(out, 'wt') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')
    print(f'{len(rows)} attempts, {sum(r["flagged"] for r in rows)} flagged, '
          f'{sum(r["process_wall_ns"] for r in rows) / 3.6e12:.3f} h of child wall', file=sys.stderr)


# ---------------------------------------------------------------------------------------------

PT = None


def load():
    rs = []
    for name in sorted(HERE.glob('records*.jsonl.gz')):
        rs += [json.loads(line) for line in gzip.open(name, 'rt')]
    return rs


def ok(r):
    return r['clock_ns'] and not r['flagged']


def med(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else float('nan')


class Cells:
    def __init__(self, rs):
        self.by = collections.defaultdict(list)
        for r in rs:
            h = int(r['instance'].rsplit('-', 1)[1])
            self.by[(h, r['workers'], r['arm'])].append(r)

    def good(self, h, w, arm):
        return [r for r in self.by[(h, w, arm)] if ok(r)]

    def clock(self, h, w, arm):
        return med([r['clock_ns'] for r in self.good(h, w, arm)]) / 1e6

    def ratio(self, h, w, num, den):
        a = {(r['job'], r['rep']): r['clock_ns'] for r in self.good(h, w, num)}
        b = {(r['job'], r['rep']): r['clock_ns'] for r in self.good(h, w, den)}
        keys = sorted(set(a) & set(b))
        rs = [a[k] / b[k] for k in keys]
        if not rs:
            return float('nan'), (float('nan'), float('nan')), 0
        mid, lo, hi, n = PT.interval(rs, 2753)
        return mid, (lo, hi), n

    def staged(self, h, w):
        return [r for r in self.good(h, w, 'main-staged')]

    def stage(self, h, w, key):
        xs = self.staged(h, w)
        if key == 'dispatch':
            return med([x['call_ns'] - x['stages']['total_ns'] for x in xs]) / 1e6
        if key == 'call':
            return med([x['call_ns'] for x in xs]) / 1e6
        if key in xs[0]['stages']:
            return med([x['stages'][key] for x in xs]) / 1e6
        return med([x['remainder_stages'].get(key, 0) for x in xs]) / 1e6

    def on_z0(self, h, w, key):
        """A staged stage in ms, scaled to Z0's call in the same cell."""
        return self.stage(h, w, key) * self.clock(h, w, 'z0') / self.stage(h, w, 'call')

    def counters(self, h, w=1):
        return self.staged(h, w)[0]['counters']

    def grobx(self, h, w):
        return [r['grobx'] for r in self.good(h, w, 'grobx') if r.get('grobx')]


STAGES = [('setup_ns', 'Setup'), ('dispatch', "Dispatcher's scan"), ('symbolic_ns', 'Symbolic preprocessing'),
          ('pairs_ns', 'Pair update'), ('criteria_ns', 'Criteria'), ('selection_ns', 'Selection'),
          ('construction_ns', 'Matrix construction'), ('elimination_ns', 'Elimination'),
          ('extraction_ns', 'Extraction'), ('update_ns', 'Basis insert'), ('interreduction_ns', 'Interreduction'),
          ('other_ns', 'Other (output, between stages)')]
# The interreduction split reads zero on this route (the matrix interreduction does not fill it).
REFINE = [('construction_collect_ns', 'construction: collect'), ('construction_sort_ns', 'construction: sort'),
          ('construction_map_ns', 'construction: map'), ('construction_scatter_ns', 'construction: scatter')]


def ledger(rs):
    print('## 0. Ledger\n\n| Job | Id | Mode | Attempts | Complete and unflagged | Flagged | Child wall (s) |\n'
          '|---|---|---|--:|--:|--:|--:|')
    total = 0.0
    by = collections.defaultdict(list)
    for r in rs:
        by[(r['label'], r['job'], r['mode'])].append(r)
    for (label, job, mode), xs in sorted(by.items()):
        wall = sum(x['process_wall_ns'] for x in xs) / 1e9
        total += wall
        print(f"| `{label}` | `{job}` | {mode} | {len(xs)} | {sum(bool(ok(x)) for x in xs)} | "
              f"{sum(x['flagged'] for x in xs)} | {wall:.0f} |")
    print(f'| | | | | | | **{total:.0f} ({total / 3600:.2f} h)** |')
    flagged = [r for r in rs if r['flagged']]
    for r in flagged:
        print(f"- flagged: `{r['attempt']}` {r['arm']} h{r['instance'][-1]} w{r['workers']} rep {r['rep']}: "
              f"{'; '.join(map(str, r['reasons']))}")


def calls(c):
    print('\n## 1. The call\n\nMedians in ms; ratios paired within a repetition, with the bootstrap interval.\n')
    print('| Height | Workers | Z0 | main | main staged | grobx | Z0 ÷ grobx [95%] (pairs) | main ÷ Z0 | '
          'staged ÷ main | Route, team | Digests |\n|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|')
    for h in HEIGHTS:
        for w in WORKERS:
            r, (lo, hi), n = c.ratio(h, w, 'z0', 'grobx')
            m, _, _ = c.ratio(h, w, 'main', 'z0')
            s, _, _ = c.ratio(h, w, 'main-staged', 'main')
            zs = [x for a in ZEEBRA for x in c.good(h, w, a)]
            routes = sorted({f"{x['route']} {x['team']}" for x in zs})
            digs = sorted({(x['basis_sha256'] or '')[:8] for x in zs + c.good(h, w, 'grobx')})
            print(f"| {h} | {w} | {c.clock(h, w, 'z0'):.1f} | {c.clock(h, w, 'main'):.1f} | "
                  f"{c.clock(h, w, 'main-staged'):.1f} | {c.clock(h, w, 'grobx'):.1f} | "
                  f"{r:.3f} [{lo:.3f}, {hi:.3f}] ({n}) | {m:.3f} | {s:.3f} | {', '.join(routes)} | {', '.join(digs)} |")


def peaks(c):
    print('\n## 1b. Peaks (GiB, medians)\n\n| Height | Workers | Z0 call peak | grobx call peak | grobx process peak |'
          '\n|--:|--:|--:|--:|--:|')
    for h in HEIGHTS:
        for w in WORKERS:
            z = med([x['call_peak_rss_bytes'] for x in c.good(h, w, 'z0')]) / 2**30
            g = med([x['call_peak_rss_bytes'] for x in c.grobx(h, w)]) / 2**30
            gp = med([x['report'].get('rss_peak') for x in c.grobx(h, w)]) / 2**30
            print(f'| {h} | {w} | {z:.2f} | {g:.3f} | {gp:.3f} |')


def work(c):
    print('\n## 2. Work, Zeebra (`main-staged`, one worker) beside grobx\n')
    print('grobx default is the scored driver (signature run, then the hand-over to plain F4); its sums are over the '
          '`round` lines of every run. grobx plain is #2749\'s laptop report (counts are machine-independent).\n')
    keys = ['batches', 'pairs_reduced', 'zero_rows', 'elements_added', 'reducer_rows', 'total_columns',
            'initial_nonzeros', 'coefficient_products', 'max_matrix_rows', 'max_matrix_columns', 'divisor_queries',
            'divisor_scan_steps', 'monomials_enqueued', 'pair_updates', 'pairs_inserted', 'pair_candidates',
            'pair_lcms', 'pair_divisibility_tests', 'pair_prefiltered', 'gebauer_moller', 'pairs_considered',
            'inserted_terms']
    print('| Counter | ' + ' | '.join(f'h{h}' for h in HEIGHTS) + ' |\n|---|' + '--:|' * len(HEIGHTS))
    for k in keys:
        print(f'| {k} | ' + ' | '.join(f'{c.counters(h).get(k, "–"):,}' if isinstance(c.counters(h).get(k), int)
                                       else '–' for h in HEIGHTS) + ' |')
    same = all(all(c.counters(h, w).get(k) == c.counters(h, 1).get(k) for k in keys)
               for h in HEIGHTS for w in WORKERS if c.staged(h, w))
    moved = sorted({k for h in HEIGHTS for w in WORKERS if c.staged(h, w)
                    for k, v in c.counters(h, w).items() if v != c.counters(h, 1).get(k)})
    print(f'\nThe counters above are identical at 1, 8 and 32 workers: {same}. Counters that move with the '
          f"team (not work): {', '.join(f'`{k}`' for k in moved) or 'none'}.\n")
    print('| grobx | ' + ' | '.join(f'h{h}' for h in HEIGHTS) + ' |\n|---|' + '--:|' * len(HEIGHTS))
    plain = {h: plain_report(h) for h in HEIGHTS}
    gd = {h: c.grobx(h, 1)[0]['report'] for h in HEIGHTS}

    def tot(rep, k):
        return sum(r[k] for r in rep['runs'])
    for k in ('rounds', 'pairs', 'rows', 'zero', 'columns', 'entries'):
        print(f'| default: {k} | ' + ' | '.join(f'{tot(gd[h], k):,}' for h in HEIGHTS) + ' |')
    for k in ('rounds', 'pairs', 'rows', 'zero', 'columns', 'entries'):
        print(f'| plain (#2749): {k} | ' + ' | '.join(f'{tot(plain[h], k):,}' for h in HEIGHTS) + ' |')
    print('| G_min members, mean over `tails` lines (plain) | ' + ' | '.join(
        f"{statistics.mean(plain[h].get('tails_members') or [0]):.0f}" for h in HEIGHTS) + ' |')
    print('\n| Ratio | ' + ' | '.join(f'h{h}' for h in HEIGHTS) + ' |\n|---|' + '--:|' * len(HEIGHTS))
    print('| batches ÷ plain rounds | ' + ' | '.join(
        f"{c.counters(h)['batches'] / tot(plain[h], 'rounds'):.3f}" for h in HEIGHTS) + ' |')
    print('| pairs reduced ÷ plain pairs | ' + ' | '.join(
        f"{c.counters(h)['pairs_reduced'] / tot(plain[h], 'pairs'):.3f}" for h in HEIGHTS) + ' |')
    print('| columns ÷ plain columns | ' + ' | '.join(
        f"{c.counters(h)['total_columns'] / tot(plain[h], 'columns'):.3f}" for h in HEIGHTS) + ' |')
    print('| initial nonzeros ÷ plain entries | ' + ' | '.join(
        f"{c.counters(h)['initial_nonzeros'] / tot(plain[h], 'entries'):.3f}" for h in HEIGHTS) + ' |')
    print('| columns ÷ default columns | ' + ' | '.join(
        f"{c.counters(h)['total_columns'] / tot(gd[h], 'columns'):.3f}" for h in HEIGHTS) + ' |')
    print('| initial nonzeros ÷ default entries | ' + ' | '.join(
        f"{c.counters(h)['initial_nonzeros'] / tot(gd[h], 'entries'):.3f}" for h in HEIGHTS) + ' |')


def plain_report(h):
    path = ROOT / f'research/2749-air-stage-attribution/grobx/h{h}-e0.txt.gz'
    return parse_report(gzip.open(path, 'rt').read())


def split(c):
    print('\n## 3. The call by stage (`main-staged`, medians in ms)\n')
    for w in WORKERS:
        print(f'\n### {w} workers\n\n| Stage | ' + ' | '.join(f'h{h}' for h in HEIGHTS) +
              ' | Share h4 | Growth exponent h1→h4 | On Z0, h4 |\n|---|' + '--:|' * (len(HEIGHTS) + 3))
        call4 = c.stage(4, w, 'call')
        for key, name in STAGES + REFINE:
            v = [c.stage(h, w, key) for h in HEIGHTS]
            g = math.log(v[3] / v[0]) / math.log(4) if v[0] > 0 and v[3] > 0 else float('nan')
            print(f'| {name} | ' + ' | '.join(f'{x:.1f}' for x in v) +
                  f' | {100 * v[3] / call4:.1f}% | {g:.2f} | {c.on_z0(4, w, key):.1f} |')
        named = [sum(c.stage(h, w, k) for k, _ in STAGES) for h in HEIGHTS]
        print('| **Sum of the stages** | ' + ' | '.join(f'{x:.1f}' for x in named) + ' | | | |')
        print('| **Staged call** | ' + ' | '.join(f"{c.stage(h, w, 'call'):.1f}" for h in HEIGHTS) + ' | | | |')


UNITS = [
    ('Setup, ns per input term', 'setup_ns', lambda c, h: c.grobx(h, 1)[0]['report']['input_terms']),
    ("Dispatcher's scan, ns per input term", 'dispatch', lambda c, h: c.grobx(h, 1)[0]['report']['input_terms']),
    ('Symbolic, ns per column', 'symbolic_ns', lambda c, h: c.counters(h)['total_columns']),
    ('Symbolic, ns per enqueued monomial', 'symbolic_ns', lambda c, h: c.counters(h)['monomials_enqueued']),
    ('Pair update, ns per candidate', 'pairs_ns', lambda c, h: c.counters(h)['pair_candidates']),
    ('Construction, ns per initial nonzero', 'construction_ns', lambda c, h: c.counters(h)['initial_nonzeros']),
    ('Elimination, ns per coefficient product', 'elimination_ns', lambda c, h: c.counters(h)['coefficient_products']),
    ('Extraction, ns per inserted term', 'extraction_ns', lambda c, h: c.counters(h)['inserted_terms']),
    ('Basis insert, ns per inserted term', 'update_ns', lambda c, h: c.counters(h)['inserted_terms']),
    ('Interreduction, ns per element added', 'interreduction_ns', lambda c, h: c.counters(h)['elements_added']),
    ('Whole call, ns per column', 'call', lambda c, h: c.counters(h)['total_columns']),
]


def percost(c):
    print('\n## 4. Cost per unit of work (ns, staged medians over the one-worker counters)\n')
    for w in WORKERS:
        print(f'\n### {w} workers\n\n| Unit | ' + ' | '.join(f'h{h}' for h in HEIGHTS) + ' |\n|---|' + '--:|' * len(HEIGHTS))
        for name, key, den in UNITS:
            print(f'| {name} | ' + ' | '.join(f'{1e6 * c.stage(h, w, key) / den(c, h):.2f}' for h in HEIGHTS) + ' |')
        print('| Scan steps per divisor query | ' + ' | '.join(
            f"{c.counters(h)['divisor_scan_steps'] / c.counters(h)['divisor_queries']:.0f}" for h in HEIGHTS) + ' |')
        print('| grobx default, ns per column (its columns) | ' + ' | '.join(
            f"{1e6 * c.clock(h, w, 'grobx') / sum(r['columns'] for r in c.grobx(h, w)[0]['report']['runs']):.0f}"
            for h in HEIGHTS) + ' |')


def grobx_split(c):
    print('\n## 5. grobx by phase (the scored driver, medians in ms over its reports)\n')
    phases = ['inputs', 'substitute', 'echelon', 'enter', 'tails', 'inter', 'text']
    for w in WORKERS:
        print(f'\n### {w} workers\n\n| Phase | ' + ' | '.join(f'h{h}' for h in HEIGHTS) + ' |\n|---|' + '--:|' * len(HEIGHTS))
        print('| Solve (`engine_solve_ns`) | ' + ' | '.join(f"{c.clock(h, w, 'grobx'):.1f}" for h in HEIGHTS) + ' |')
        print('| Report end (`end time`) | ' + ' | '.join(
            f"{1e3 * med([g['report']['end_time'] for g in c.grobx(h, w)]):.1f}" for h in HEIGHTS) + ' |')
        for p in phases:
            print(f'| {p} | ' + ' | '.join(
                f"{1e3 * med([g['report']['phases'].get(p, 0.0) for g in c.grobx(h, w)]):.1f}" for h in HEIGHTS) + ' |')
        for run_i, label in ((0, 'signature run'), (1, 'plain run')):
            print(f'| {label}: whole run | ' + ' | '.join(
                f"{1e3 * med([(g['report']['runs'][run_i].get('time') or 0) if len(g['report']['runs']) > run_i else 0 for g in c.grobx(h, w)]):.1f}"
                for h in HEIGHTS) + ' |')
            for k in ROUND_TIME:
                print(f'| {label}: rounds\' {k} | ' + ' | '.join(
                    f"{1e3 * med([g['report']['runs'][run_i][f't_{k}'] if len(g['report']['runs']) > run_i else 0 for g in c.grobx(h, w)]):.1f}"
                    for h in HEIGHTS) + ' |')


# Zeebra's stages against grobx's phases: the stages a candidate acts on, and grobx's clocks for the
# same work (sums over the scored driver's report). grobx does no separate dispatch or minimization.
GROBX_PHASE = {
    'setup': (['setup_ns', 'dispatch'], lambda g: g['phases'].get('inputs', 0.0)),
    'symbolic': (['symbolic_ns'], lambda g: sum(r['t_symbolic'] for r in g['runs'])),
    'pairs': (['pairs_ns', 'criteria_ns', 'selection_ns'],
              lambda g: sum(r['t_update'] + r['t_select'] for r in g['runs']) + g['phases'].get('enter', 0.0)),
    'matrix': (['construction_ns', 'elimination_ns', 'extraction_ns'],
               lambda g: sum(r['t_encode'] + r['t_reduce'] + r['t_backsub'] + r['t_decode'] + r['t_record']
                             for r in g['runs'])),
    'basis': (['update_ns', 'interreduction_ns'],
              lambda g: g['phases'].get('tails', 0.0) + g['phases'].get('inter', 0.0)),
}


def gap_by_stage(c):
    print("\n## 5b. The gap by stage group (ms on Z0's call, grobx's phase clocks beside them)\n")
    print('grobx\'s *rest* is its solve less the phases named here: substitution, echelon, the signature run\'s '
          'bookkeeping, text and everything between round clocks. Zeebra\'s *rest* is `other_ns`.\n')
    for w in WORKERS:
        print(f'\n### {w} workers\n\n| Group | ' + ' | '.join(f'Zeebra h{h} | grobx h{h}' for h in HEIGHTS)
              + ' |\n|---|' + '--:|' * (2 * len(HEIGHTS)))
        rest_z, rest_g = [], []
        for group, (keys, gfun) in GROBX_PHASE.items():
            cells = []
            for h in HEIGHTS:
                zv = sum(c.on_z0(h, w, k) for k in keys)
                gv = 1e3 * med([gfun(g['report']) for g in c.grobx(h, w)])
                cells.append(f'{zv:.0f} | {gv:.0f}')
            print(f'| {group} | ' + ' | '.join(cells) + ' |')
        cells = []
        for h in HEIGHTS:
            zn = sum(c.on_z0(h, w, k) for keys, _ in GROBX_PHASE.values() for k in keys)
            gn = 1e3 * med([sum(f(g['report']) for _, f in GROBX_PHASE.values()) for g in c.grobx(h, w)])
            cells.append(f"{c.clock(h, w, 'z0') - zn:.0f} | {c.clock(h, w, 'grobx') - gn:.0f}")
        print('| rest | ' + ' | '.join(cells) + ' |')
        print('| **call** | ' + ' | '.join(f"{c.clock(h, w, 'z0'):.0f} | {c.clock(h, w, 'grobx'):.0f}" for h in HEIGHTS)
              + ' |')


def width(h):
    """Variables of the chain at height h."""
    return 16 + 298 * h


def gmin(h):
    """grobx plain's G_min, the mean of its `tails` lines' members (#2749's reports)."""
    return statistics.mean(plain_report(h).get('tails_members') or [0])


def input_terms(c, h):
    return c.grobx(h, 1)[0]['report']['input_terms']


def fit2(y, x1, x2):
    """Least squares y = a x1 + b x2 with a, b >= 0 (a coefficient that fits negative is dropped)."""
    s11, s22 = sum(a * a for a in x1), sum(b * b for b in x2)
    s12 = sum(a * b for a, b in zip(x1, x2))
    y1, y2 = sum(a * b for a, b in zip(x1, y)), sum(a * b for a, b in zip(x2, y))
    det = s11 * s22 - s12 * s12
    a, b = (y1 * s22 - y2 * s12) / det, (y2 * s11 - y1 * s12) / det
    if a < 0:
        a, b = 0.0, y2 / s22
    elif b < 0:
        a, b = y1 / s11, 0.0
    worst = max(abs(a * p + b * q - v) / v for p, q, v in zip(x1, x2, y) if v)
    return (a, b), worst


def _fit(stage, x1, x2):
    def f(c, w):
        key = (stage, w, id(c))
        if key not in _FIT_CACHE:
            ys = [c.on_z0(h, w, stage) for h in HEIGHTS]
            _FIT_CACHE[key] = fit2(ys, [x1(c, h) for h in HEIGHTS], [x2(c, h) for h in HEIGHTS])
        return _FIT_CACHE[key]
    return f


_FIT_CACHE = {}
# stage (ms on Z0) = a * x1 + b * x2 over heights 1-4, a worker count at a time.
FITS = {
    'pairs': _fit('pairs_ns', lambda c, h: c.counters(h)['pair_updates'], lambda c, h: c.counters(h)['pair_candidates']),
    'symbolic': _fit('symbolic_ns', lambda c, h: c.counters(h)['total_columns'],
                     lambda c, h: c.counters(h)['divisor_scan_steps']),
    'dispatch': _fit('dispatch', lambda c, h: input_terms(c, h), lambda c, h: input_terms(c, h) * width(h)),
    'construction': _fit('construction_ns', lambda c, h: c.counters(h)['initial_nonzeros'],
                         lambda c, h: c.counters(h)['total_columns'] * width(h)),
    'extraction': _fit('extraction_ns', lambda c, h: c.counters(h)['inserted_terms'],
                       lambda c, h: c.counters(h)['inserted_terms'] * width(h)),
}
FIT_UNITS = {'pairs': ('update', 'candidate'), 'symbolic': ('column', 'scan step'),
             'dispatch': ('input term', 'term × variable'), 'construction': ('nonzero', 'column × variable'),
             'extraction': ('inserted term', 'term × variable')}


def fits_table(c):
    print('\n## 5c. Two-term fits over heights 1–4 (ns a unit, on Z0)\n\nEach stage as a cost a unit that grows '
          'with the height plus one that grows with its square; *worst* is the largest relative residual.\n')
    print('| Stage | Workers | ns / first unit | ns / second unit | worst |\n|---|--:|--:|--:|--:|')
    for name, f in FITS.items():
        for w in WORKERS:
            (a, b), worst = f(c, w)
            u1, u2 = FIT_UNITS[name]
            print(f'| {name} | {w} | {1e6 * a:.3f} per {u1} | {1e6 * b:.4f} per {u2} | {100 * worst:.1f}% |')


# #2749 section 4: `minimize_grobner_basis` is two thirds of the interreduction at height 4 (a laptop profile).
MINIMIZE_SHARE = 2 / 3
FIT_OK = 0.10  # a two-term fit is used when its worst relative residual is at most this
MODEL_USED = {}


def candidates(c):
    """name -> (h, w) -> (projected, ceiling) ms saved on Z0's call. Models in the note, section 5."""
    def z(h, w, *keys):
        return sum(c.on_z0(h, w, k) for k in keys)

    def cnt(h, k):
        return c.counters(h)[k]

    def held(h, w, key, den):
        """What holding the stage's cost a unit at height 1's would save at height h."""
        return max(0.0, z(h, w, key) - z(1, w, key) * den(h) / den(1))

    terms = {h: input_terms(c, h) for h in HEIGHTS}
    plain_entries = {h: sum(r['entries'] for r in plain_report(h)['runs']) for h in HEIGHTS}
    out = collections.OrderedDict()
    # Each model is (projected, ceiling): the ceiling is every stage the candidate acts on removed.
    # Where a candidate removes one term of a two-term fit (5c) and that fit holds to FIT_OK at every
    # worker count, the projection removes that term; otherwise it holds the stage's cost a unit at
    # its height-1 figure, which saves nothing at height 1 (the low side).
    def choose(name, fit, h, w, stage, den, after):
        (ka, kb), _ = FITS[fit](c, w)
        worst = max(FITS[fit](c, ww)[1] for ww in WORKERS)  # one model at every worker count
        use_fit = worst <= FIT_OK
        MODEL_USED[(name, w)] = f'fit ({100 * worst:.0f}%)' if use_fit else f'held (fit {100 * worst:.0f}%)'
        return max(0.0, z(h, w, stage) - after(h, ka, kb)) if use_fit else held(h, w, stage, den)

    # #2750 rank 1 (#1936 and #1938 folded in): a G_min list with a support index for the pair update,
    # criterion B as a mask scan, flat pair records. Fit: a cost an update plus a cost a candidate,
    # the candidates falling to the older leads that share a variable (`pair_lcms`). Held: the stage at
    # height 1's cost an update, so it grows linearly as grobx's does.
    n1 = '#2750 r1: pairs over G_min'
    out[n1] = lambda h, w: (
        choose(n1, 'pairs', h, w, 'pairs_ns', lambda g: cnt(g, 'pair_updates'),
               lambda g, ka, kb: ka * cnt(g, 'pair_updates') + kb * cnt(g, 'pair_lcms')),
        z(h, w, 'pairs_ns', 'criteria_ns', 'selection_ns'))
    # The same G_min list serving the reducer search. Fit: a cost a column plus a cost a scan step,
    # the steps falling to half of G_min a query (grobx's `tails` members). Held: a cost a column.
    n2 = '#2750 r1: reducer search over G_min'
    out[n2] = lambda h, w: (
        choose(n2, 'symbolic', h, w, 'symbolic_ns', lambda g: cnt(g, 'total_columns'),
               lambda g, ka, kb: ka * cnt(g, 'total_columns') + kb * cnt(g, 'divisor_queries') * gmin(g) / 2),
        z(h, w, 'symbolic_ns'))
    # #2769: minimization. The stage's split reads zero on this route (the matrix interreduction does
    # not fill the report), so minimization is taken as #2749's share of the stage at height 4,
    # two thirds, at every height. Projected: its n^2 lead tests fall to n x survivors.
    out['#2769: minimization'] = lambda h, w: (
        MINIMIZE_SHARE * z(h, w, 'interreduction_ns') * (1 - c.staged(h, 1)[0]['basis_elements'] / cnt(h, 'pair_updates')),
        MINIMIZE_SHARE * z(h, w, 'interreduction_ns'))
    # #2750 rank 2: the batch on sparse keys through extraction. Fits: construction as a cost a
    # nonzero plus a cost a column and variable, extraction as a cost an inserted term plus a cost a
    # term and variable; the width terms go. Held: a cost a nonzero, a cost an inserted term.
    n4, n4c, n4e = '#2750 r2: columns on sparse keys', 'r2 construction', 'r2 extraction'
    out[n4] = lambda h, w: (
        choose(n4c, 'construction', h, w, 'construction_ns', lambda g: cnt(g, 'initial_nonzeros'),
               lambda g, ka, kb: ka * cnt(g, 'initial_nonzeros'))
        + choose(n4e, 'extraction', h, w, 'extraction_ns', lambda g: cnt(g, 'inserted_terms'),
                 lambda g, ka, kb: ka * cnt(g, 'inserted_terms')),
        z(h, w, 'construction_ns', 'extraction_ns'))
    # #2750 rank 3: grobx's reducer rule and tails. Projected: construction and elimination scaled
    # by grobx plain's entries over Zeebra's initial nonzeros; the ceiling adds extraction.
    out['#2750 r3: fewest terms and tails'] = lambda h, w: (
        z(h, w, 'construction_ns', 'elimination_ns') * (1 - plain_entries[h] / cnt(h, 'initial_nonzeros')),
        z(h, w, 'construction_ns', 'elimination_ns', 'extraction_ns') * (1 - plain_entries[h] / cnt(h, 'initial_nonzeros')))
    # The dispatcher's scan over the import's sparse form (not a grobx structure). Fit: a cost a term
    # plus a cost a term and variable; the width term goes. Held: a cost a term.
    n6 = "dispatcher's scan on sparse input"
    out[n6] = lambda h, w: (
        choose(n6, 'dispatch', h, w, 'dispatch', lambda g: terms[g], lambda g, ka, kb: ka * terms[g]),
        z(h, w, 'dispatch'))
    # #1936 alone: masks and one lcm an update, the candidates unchanged. Projected: the pair stage's
    # cost a candidate at height 1's.
    out['#1936 alone: cheaper pair tests'] = lambda h, w: (
        held(h, w, 'pairs_ns', lambda g: cnt(g, 'pair_candidates')), z(h, w, 'pairs_ns'))
    # #1938 alone: slim pair records. Projected: selection at height 1's cost a reduced pair.
    out['#1938 alone: slim pairs'] = lambda h, w: (
        held(h, w, 'selection_ns', lambda g: cnt(g, 'pairs_reduced')), z(h, w, 'selection_ns'))
    return out


# The ranked set: candidates that act on disjoint stages (#1936 and #1938 are inside r1's pair row;
# r3 changes the rows, so it is ranked but kept out of the set). Builds group the rows one build
# makes: #2750 rank 1's G_min list serves both the pair update and the reducer search.
RANKED_SET = ['#2750 r1: pairs over G_min', '#2750 r1: reducer search over G_min', '#2769: minimization',
              '#2750 r2: columns on sparse keys', "dispatcher's scan on sparse input"]
BUILDS = {'#2750 rank 1 (G_min: pairs and reducer search)': RANKED_SET[:2], '#2769 minimization': [RANKED_SET[2]],
          '#2750 rank 2 (sparse columns)': [RANKED_SET[3]], "the dispatcher's scan": [RANKED_SET[4]]}


def ranked_builds(c):
    print("\n## 7. Builds ranked, and what the first k of them reach (projected)\n\nRanked by the projected "
          'saving at height 4 with 8 workers. *Gate* is plan §3 C\'s: 1.15× or more on the call at 8 workers '
          'at some height from 2 to 4, no height slower. Cumulative rows add the builds in rank order.\n')
    cands = candidates(c)

    def saved(names, h, w):
        return sum(cands[n](h, w)[0] for n in names)
    order = sorted(BUILDS, key=lambda b: -saved(BUILDS[b], 4, 8))
    print('| Build | ' + ' | '.join(f'{w}w h{h}' for w in (8, 32) for h in HEIGHTS) + ' | Gate |\n|---|'
          + '--:|' * (2 * len(HEIGHTS)) + '---|')
    for b in order:
        sp = {(w, h): c.clock(h, w, 'z0') / (c.clock(h, w, 'z0') - saved(BUILDS[b], h, w)) for w in (8, 32) for h in HEIGHTS}
        gate = any(sp[(8, h)] >= 1.15 for h in (2, 3, 4)) and all(sp[(8, h)] >= 1.0 for h in HEIGHTS)
        print(f'| {b} | ' + ' | '.join(f'{sp[(w, h)]:.3f}' for w in (8, 32) for h in HEIGHTS)
              + f" | {'clears' if gate else 'does not clear'} |")
    print('\n| First k builds: Zeebra ÷ grobx after | ' + ' | '.join(f'{w}w h{h}' for w in (8, 32) for h in HEIGHTS)
          + ' |\n|---|' + '--:|' * (2 * len(HEIGHTS)))
    print('| now (Z0) | ' + ' | '.join(f"{c.clock(h, w, 'z0') / c.clock(h, w, 'grobx'):.2f}"
                                      for w in (8, 32) for h in HEIGHTS) + ' |')
    names = []
    for k, b in enumerate(order, 1):
        names += BUILDS[b]
        print(f'| k = {k} (+ {b}) | ' + ' | '.join(
            f"{(c.clock(h, w, 'z0') - saved(names, h, w)) / c.clock(h, w, 'grobx'):.2f}"
            for w in (8, 32) for h in HEIGHTS) + ' |')


def projections(c):
    print("\n## 6. Projections on Z0's call\n\nms saved, projected / ceiling; the speed-up and the share of "
          'the gap to grobx are the projection\'s.\n')
    cands = candidates(c)
    for w in (8, 32):
        zc = [c.clock(h, w, 'z0') for h in HEIGHTS]
        gc = [c.clock(h, w, 'grobx') for h in HEIGHTS]
        print(f'\n### {w} workers\n\n| Candidate | ' + ' | '.join(f'saved h{h}' for h in HEIGHTS) + ' | ' +
              ' | '.join(f'speed-up h{h}' for h in HEIGHTS) + ' | ' + ' | '.join(f'gap closed h{h}' for h in HEIGHTS)
              + ' |\n|---|' + '--:|' * (3 * len(HEIGHTS)))
        for name, f in cands.items():
            sv = [f(h, w) for h in HEIGHTS]
            print(f'| {name} | ' + ' | '.join(f'{a:.0f} / {b:.0f}' for a, b in sv) + ' | ' +
                  ' | '.join(f'{z / (z - a):.3f}' for (a, _), z in zip(sv, zc)) + ' | ' +
                  ' | '.join(f'{100 * a / (z - g):.0f}%' for (a, _), z, g in zip(sv, zc, gc)) + ' |')
        for label, pick in (('projected', 0), ('ceiling', 1)):
            saved = [sum(cands[n](h, w)[pick] for n in RANKED_SET) for h in HEIGHTS]
            print(f'| **ranked set, {label}** | ' + ' | '.join(f'{s:.0f}' for s in saved) + ' | ' +
                  ' | '.join(f'{z / (z - s):.3f}' for s, z in zip(saved, zc)) + ' | ' +
                  ' | '.join(f'{100 * s / (z - g):.0f}%' for s, z, g in zip(saved, zc, gc)) + ' |')
            print(f'| ranked set, {label}: Zeebra ÷ grobx after | ' + ' | '.join(
                f'{(z - s) / g:.2f}' for s, z, g in zip(saved, zc, gc)) + ' |' + ' |' * (2 * len(HEIGHTS)))
        print('| Model used (projected) | ' + '; '.join(f'{n}: {m}' for (n, ww), m in sorted(MODEL_USED.items())
                                                     if ww == w) + ' |' + ' |' * (3 * len(HEIGHTS) - 1))
        print('| **Z0 ÷ grobx now** | ' + ' | '.join(f'{z / g:.2f}' for z, g in zip(zc, gc)) + ' |'
              + ' |' * (2 * len(HEIGHTS)))
        print('| Speed-up for the 2× line | ' + ' | '.join(f'{max(1.0, z / (2 * g)):.3f}' for z, g in zip(zc, gc))
              + ' |' + ' |' * (2 * len(HEIGHTS)))


def tables():
    global PT
    PT = _load('tables_2279', ROOT / 'research/2279-panel/tables.py')
    rs = load()
    c = Cells(rs)
    print('# #2753 tables\n\nGenerated by `tables.py tables` from `records*.jsonl.gz`.\n')
    ledger(rs)
    calls(c)
    peaks(c)
    work(c)
    split(c)
    percost(c)
    grobx_split(c)
    gap_by_stage(c)
    fits_table(c)
    projections(c)
    ranked_builds(c)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('jobs', nargs='+')
    e.add_argument('--out', type=pathlib.Path, required=True)
    sub.add_parser('tables')
    a = p.parse_args()
    if a.cmd == 'extract':
        extract(a.jobs, a.out)
    else:
        tables()


if __name__ == '__main__':
    main()
