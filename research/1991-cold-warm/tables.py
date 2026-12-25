#!/usr/bin/env python3
"""Records and tables of #1991: cold solves against a learned trace and its applies.

    tables.py pack JOURNAL --out records.jsonl.gz --commit C --binary-sha256 H --machine TEXT
    tables.py tables records.jsonl.gz
    tables.py estimate records.jsonl.gz --plan bench [--factor F]
    tables.py --self-test

A record is one child of `run.py` (its docstring names the arms): its cell, its wall on the
runner's clock, `wait4`'s peak RSS, the load at its start, and the driver's line for each instance
(the answer, the wall from the generators to the answer, and the stages inside it). `pack` keeps a
point as the first 16 hex digits of the SHA-256 of its coordinates.

How the tables read them:

- **Agreement before any ratio.** A seed's reference answer is its first `cold` child's. Every
  instance of every arm must give that answer, or the shape's tables are withheld.
- **A total** is a batch's wall on the runner's clock: for `cold`, the sum over the processes of
  seeds 0 to N - 1 of one repetition; for the others, the one process. The figure is the median
  over repetitions, and a ratio the median of the per-repetition ratios, with the range beside it
  when there is more than one.
- **Per instance** figures are the driver's in-process walls at the largest N, a seed's figure
  the median over repetitions. `apply / cold` is taken seed by seed.
- **Break-even.** With L the wall of `warm` at N = 1, a the slope of `warm` between N = 1 and the
  largest N, and c the median `cold` process, a warm batch is ahead from the smallest N with
  L + (N - 1) a < N c. Against `cold-one` the same with that arm's own intercept and slope.
- **`estimate`** prices a plan of `run.py` from these records: a `cold` child at the median cold
  process, a `warm` batch at L + (N - 1) a, the controls at their own measured rates, each cell at
  the nearest measured worker count at or below its own, times `--factor` for another machine.
- **A divergence** is an apply that fell back. Its cost is its basis clock (the abandoned replay
  and the full run) less the median basis clock of an apply that did not.
"""
import argparse
import collections
import gzip
import hashlib
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
from research_records import iter_jsonl  # noqa: E402

BAR = 0.5
BAR_N = 100
STAGES = ('basis_ms', 'operators_ms', 'sequence_ms', 'dependence_ms', 'extraction_ms',
          'verify_ms')
MIB = 1 << 20


def answer(instance):
    return instance['outcome'], instance.get('point_sha256')


def slim(instance):
    """An instance line with its point replaced by a digest."""
    out = {k: v for k, v in instance.items() if k != 'point'}
    if instance.get('point') is not None:
        text = ' '.join(instance['point'])
        out['point_sha256'] = hashlib.sha256(text.encode()).hexdigest()[:16]
    return out


def pack(args):
    children = [json.loads(line) for line in pathlib.Path(args.journal).read_text().splitlines()
                if line]
    failed = [c for c in children if c['exit'] != 0]
    if failed:
        raise SystemExit(f'{len(failed)} failed children in the journal')
    header = dict(kind='header', issue=1991, commit=args.commit,
                  binary_sha256=args.binary_sha256, machine=args.machine,
                  profile='release', children=len(children))
    last = {}
    for at, c in enumerate(children):
        last[cell_key(c)] = at
    with gzip.GzipFile(args.out, 'wb', mtime=0) as stream:
        stream.write((json.dumps(header, sort_keys=True) + '\n').encode())
        for at, c in enumerate(children):
            # A cell run again because a build ran beside it: the earlier line is kept, marked.
            if last[cell_key(c)] != at:
                c['discarded'] = True
            if 'instances' in c:
                c['instances'] = [slim(i) for i in c['instances']]
            stream.write((json.dumps(c, sort_keys=True) + '\n').encode())
    print(f'{len(children)} children', file=sys.stderr)


def cell_key(record):
    return tuple(record[k] for k in ('shape', 'workers', 'arm', 'n', 'rep', 'index'))


def median(values):
    return statistics.median(values)


def quantile(values, q):
    """The q-quantile by linear interpolation."""
    ordered = sorted(values)
    at = q * (len(ordered) - 1)
    low = math.floor(at)
    high = min(low + 1, len(ordered) - 1)
    return ordered[low] + (ordered[high] - ordered[low]) * (at - low)


def spread(values):
    """Median with the range, or the one value."""
    if len(values) == 1:
        return f'{values[0]:.3f}'
    return f'{median(values):.3f} ({min(values):.3f}–{max(values):.3f})'


def seconds(values):
    if len(values) == 1:
        return f'{values[0]:.2f}'
    return f'{median(values):.2f} ({min(values):.2f}–{max(values):.2f})'


class Cell:
    """The children of one shape at one worker count."""

    def __init__(self, children):
        self.by = collections.defaultdict(list)
        for c in children:
            self.by[c['arm']].append(c)
        self.sizes = sorted({c['n'] for c in self.by['warm']})
        self.largest = max(c['n'] for c in self.by['cold']) if self.by['cold'] else 0

    def reps(self, arm, n=None):
        return sorted({c['rep'] for c in self.by[arm] if n is None or c['n'] == n})

    def total(self, arm, n, rep):
        """A batch's wall in seconds, or `None` when the repetition does not hold it whole."""
        if arm == 'cold':
            walls = [c['wall_s'] for c in self.by['cold'] if c['rep'] == rep and c['index'] < n]
            return sum(walls) if len(walls) == n else None
        walls = [c['wall_s'] for c in self.by[arm] if c['rep'] == rep and c['n'] == n]
        return walls[0] if walls else None

    def totals(self, arm, n):
        found = [self.total(arm, n, rep) for rep in self.reps(arm)]
        return [t for t in found if t is not None]

    def ratios(self, top, bottom, n):
        """Per-repetition ratios of two arms' totals at N, over the repetitions both hold."""
        out = []
        for rep in self.reps(top):
            a, b = self.total(top, n, rep), self.total(bottom, n, rep)
            if a is not None and b is not None:
                out.append(a / b)
        return out

    def instances(self, arm, role, n=None):
        """`seed -> [instance lines over repetitions]` of one arm and role."""
        out = collections.defaultdict(list)
        for c in self.by[arm]:
            if n is not None and c['n'] != n:
                continue
            for i in c.get('instances', ()):
                if i['role'] == role:
                    out[i['seed']].append(i)
        return out

    def per_seed(self, arm, role, field, n=None):
        """`seed -> median over repetitions` of one field."""
        return {seed: median([i[field] for i in lines])
                for seed, lines in self.instances(arm, role, n).items()}


def agreement(children):
    """`(comparisons, mismatches)` of every instance against its seed's first cold answer."""
    reference = {}
    for c in children:
        if c['arm'] == 'cold':
            for i in c.get('instances', ()):
                reference.setdefault(i['seed'], answer(i))
    compared, wrong = 0, []
    for c in children:
        for i in c.get('instances', ()):
            compared += 1
            if reference.get(i['seed']) != answer(i):
                wrong.append((c['arm'], c['workers'], c['n'], c['rep'], i['seed']))
    return compared, wrong, reference


def break_even(learn, slope, cold_first, cold_slope):
    """The smallest N with `learn + (N-1) slope < cold_first + (N-1) cold_slope`, or `None`."""
    if learn < cold_first:
        return 1
    if slope >= cold_slope:
        return None
    return math.floor((learn - cold_first) / (cold_slope - slope)) + 2


def shape_tables(shape, children, out):
    row = children[0]['row']
    compared, wrong, reference = agreement(children)
    points = sum(1 for kind, _ in reference.values() if kind == 'point')
    empty = sum(1 for kind, _ in reference.values() if kind == 'no-base-field-point')
    other = len(reference) - points - empty
    out.append(f'## {shape}: `{row}`\n')
    out.append(f'- Seeds 0 to {len(reference) - 1}: {points} with a base-field point, {empty} '
               f'with none' + (f', {other} inconsistent' if other else '') + '.')
    out.append(f'- Agreement: {compared - len(wrong):,} of {compared:,} instance answers equal '
               f"their seed's cold answer.")
    if wrong:
        out.append(f'- **Withheld**: {len(wrong)} answers differ, the first at {wrong[0]}.\n')
        return
    for sizes in sorted({n for c in children for n in [c['n']] if c['arm'] == 'warm'}):
        seeds = [s for s in reference if s < sizes]
        none = sum(1 for s in seeds if reference[s][0] != 'point')
        out.append(f'- The batch of {sizes}: {len(seeds) - none} with a point, {none} without.')
    traces = [c for c in children if c['arm'] == 'trace-bytes']
    if traces:
        t = traces[0]['process']
        out.append(f"- The trace: {t['retained_bytes']:,} heap bytes retained after the learning "
                   f"run ({t['clone_bytes']:,} as a copy), {t['rounds']} rounds of which "
                   f"{t['barren_rounds']} barren, {t['zero_rows']:,} of {t['rows']:,} rows zero.")
    out.append('')
    for workers in sorted({c['workers'] for c in children}):
        cell = Cell([c for c in children if c['workers'] == workers])
        if cell.by['warm'] and cell.by['cold']:
            worker_tables(cell, workers, out)


def worker_tables(cell, workers, out):
    out.append(f'### {workers} worker{"s" if workers > 1 else ""}\n')
    out.append('Totals, seconds of wall, median over repetitions (range).\n')
    out.append('| N | reps | cold | cold, one process | warm | warm ÷ cold | warm ÷ cold-one | '
               'cold-one ÷ cold | warm, ms an instance |')
    out.append('|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for n in cell.sizes:
        cold, one, warm = (cell.totals(arm, n) for arm in ('cold', 'cold-one', 'warm'))
        if not (cold and one and warm):
            continue
        reps = '/'.join(str(len(x)) for x in (cold, one, warm))
        out.append(f'| {n} | {reps} | {seconds(cold)} | {seconds(one)} | {seconds(warm)} | '
                   f"{spread(cell.ratios('warm', 'cold', n))} | "
                   f"{spread(cell.ratios('warm', 'cold-one', n))} | "
                   f"{spread(cell.ratios('cold-one', 'cold', n))} | "
                   f'{1e3 * median(warm) / n:.1f} |')
    out.append('')

    top = max(n for n in cell.sizes if cell.totals('warm', n) and cell.totals('cold', n))
    at_bar = cell.ratios('warm', 'cold', top)
    verdict = 'meets' if median(at_bar) <= BAR else 'misses'
    if top >= BAR_N:
        out.append(f'- **warm({top}) ÷ cold({top}) = {spread(at_bar)}**, which {verdict} the bar '
                   f'of {BAR} at N = {BAR_N}.')
    else:
        out.append(f'- **warm({top}) ÷ cold({top}) = {spread(at_bar)}**. N = {BAR_N} was not '
                   f'run in this cell; the bar of {BAR} is read against the extrapolation below.')

    # Break-even from the arms' own intercepts and slopes.
    learn = median(cell.totals('warm', 1))
    slope = (median(cell.totals('warm', top)) - learn) / (top - 1)
    cold = median([median([c['wall_s'] for c in cell.by['cold'] if c['index'] == seed])
                   for seed in sorted({c['index'] for c in cell.by['cold']})])
    one_first = median(cell.totals('cold-one', 1))
    one_slope = (median(cell.totals('cold-one', top)) - one_first) / (top - 1)
    for name, first, rate in (('cold', cold, cold), ('cold-one', one_first, one_slope)):
        n = break_even(learn, slope, first, rate)
        limit = f'{slope / rate:.3f}'
        out.append(f'- Break-even against {name}: '
                   + (f'N = {n}' if n else 'never') +
                   f' (learning process {learn:.3f} s, {1e3 * slope:.1f} ms a further warm '
                   f'instance, {1e3 * rate:.1f} ms a further {name} instance; the ratio tends to '
                   f'{limit}).')
    if top < BAR_N:
        model = (learn + (BAR_N - 1) * slope) / (BAR_N * cold)
        out.append(f'- Extrapolated, not measured: warm({BAR_N}) ÷ cold({BAR_N}) = {model:.3f} '
                   f'from that intercept and those slopes, which '
                   f"{'meets' if model <= BAR else 'misses'} the bar.")
    out.append('')

    # Per instance, in-process.
    cold_total = cell.per_seed('cold', 'cold', 'total_ms')
    cold_basis = cell.per_seed('cold', 'cold', 'basis_ms')
    apply_lines = cell.instances('warm', 'apply', top)
    clean = {seed: [i for i in lines if i['fallback'] is None]
             for seed, lines in apply_lines.items()}
    clean = {seed: lines for seed, lines in clean.items() if lines and seed in cold_total}
    learn_lines = [i for lines in cell.instances('warm', 'learn').values() for i in lines]
    out.append(f'Per instance at N = {top}, milliseconds in process, median over seeds of the '
               'median over repetitions.\n')
    out.append('| Solve | instances | total | basis | operators | sequence | dependence | '
               'extraction | verify |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|--:|')

    def stage_row(name, by_seed):
        cells = []
        for field in ('total_ms',) + STAGES:
            per_seed = [median([i[field] for i in lines]) for lines in by_seed.values()]
            cells.append(f'{median(per_seed):.1f}')
        out.append(f'| {name} | {len(by_seed)} | ' + ' | '.join(cells) + ' |')

    stage_row('cold', cell.instances('cold', 'cold'))
    stage_row('learning run', cell.instances('warm', 'learn'))
    if clean:
        stage_row('apply', clean)
    out.append('')
    seed0 = sorted(cold_total)[0]
    learn_total = median([i['total_ms'] for i in learn_lines])
    learn_basis = median([i['basis_ms'] for i in learn_lines])
    out.append(f'- The learning run: {learn_total:.1f} ms against {cold_total[seed0]:.1f} ms for a '
               f'cold solve of the same seed, {learn_total / cold_total[seed0]:.3f}× '
               f'(+{learn_total - cold_total[seed0]:.1f} ms); its basis stage '
               f'{learn_basis:.1f} ms against {cold_basis[seed0]:.1f} ms, '
               f'{learn_basis / cold_basis[seed0]:.3f}×.')
    if clean:
        whole = [median([i['total_ms'] for i in lines]) / cold_total[seed]
                 for seed, lines in clean.items()]
        basis = [median([i['basis_ms'] for i in lines]) / cold_basis[seed]
                 for seed, lines in clean.items()]
        for name, ratios in (('apply ÷ cold, the whole solve', whole),
                             ('apply ÷ cold, the basis alone (check included)', basis)):
            out.append(f'- {name}: median {median(ratios):.3f}, p10–p90 '
                       f'{quantile(ratios, 0.1):.3f}–{quantile(ratios, 0.9):.3f}, range '
                       f'{min(ratios):.3f}–{max(ratios):.3f}, over {len(ratios)} seeds.')
        cold_rest = median([cold_total[s] - cold_basis[s] for s in clean])
        out.append(f'- Of a cold solve, {median([cold_basis[s] / cold_total[s] for s in clean]):.1%} '
                   f'is the basis; the rest ({cold_rest:.1f} ms) is conversion and search, which '
                   'a trace does not touch.')

    # The check's share, from the attributed control.
    attributed = [i for lines in cell.instances('warm-attributed', 'apply').values()
                  for i in lines if i.get('check_ms') is not None]
    if attributed:
        of_basis = [i['check_ms'] / i['basis_ms'] for i in attributed]
        of_total = [i['check_ms'] / i['total_ms'] for i in attributed]
        products = [i['check_products'] / (i['check_products'] + i['forward_products']
                                           + i['backward_products']) for i in attributed]
        out.append(f"- The output check ({len(attributed)} applies, run again under its own "
                   f'clock): median {median([i["check_ms"] for i in attributed]):.1f} ms, '
                   f'{median(of_basis):.1%} of the apply\'s basis clock '
                   f'({min(of_basis):.1%}–{max(of_basis):.1%}) and {median(of_total):.1%} of the '
                   f'whole warm instance; {median(products):.1%} of its coefficient products.')

    # Divergences.
    applies = [i for lines in cell.instances('warm', 'apply').values() for i in lines]
    fell = [i for i in applies if i['fallback'] is not None]
    out.append(f'- Divergences: {len(fell)} of {len(applies)} applies fell back.')
    if fell and clean:
        usual = median([median([i['basis_ms'] for i in lines]) for lines in clean.values()])
        for i in fell:
            out.append(f"  - seed {i['seed']}: `{i['fallback']}`, basis clock "
                       f"{i['basis_ms']:.1f} ms against {usual:.1f} ms for an apply that held "
                       f"(+{i['basis_ms'] - usual:.1f} ms).")

    # Memory.
    rss = []
    for arm in ('cold', 'cold-one', 'warm'):
        peaks = [c['peak_rss_bytes'] for c in cell.by[arm]
                 if arm == 'cold' or c['n'] == top]
        if peaks:
            rss.append(f'{arm} {max(peaks) / MIB:,.0f} MiB')
    out.append(f'- Peak RSS, the largest process at N = {top}: ' + ', '.join(rss) + '.')

    # Controls.
    for n in sorted({c['n'] for c in cell.by['cold-adaptive']}):
        mine, one, warm = (cell.totals(arm, n) for arm in ('cold-adaptive', 'cold-one', 'warm'))
        if mine and one and warm:
            out.append(f'- Control, the default engine cold in one process, N = {n}: '
                       f'{seconds(mine)} s, {median(mine) / median(one):.3f}× conventional F4 '
                       f'in one process. **warm({n}) ÷ that = '
                       f'{median(warm) / median(mine):.3f}.**')
    for n in sorted({c['n'] for c in cell.by['warm-exact']}):
        mine, warm = cell.totals('warm-exact', n), cell.totals('warm', n)
        if mine and warm:
            out.append(f'- Control, warm under the exact certificate, N = {n}: {seconds(mine)} s '
                       f'against {seconds(warm)} s under the randomized check, '
                       f'{median(mine) / median(warm):.1f}×.')
    loads = [c['load1'] for arm in cell.by for c in cell.by[arm]]
    builds = sum(1 for arm in cell.by for c in cell.by[arm] if c['rustc'] or c['rustc_after'])
    children = sum(len(v) for v in cell.by.values())
    out.append(f'- Load at a child\'s start, one minute: {min(loads):.1f} to {max(loads):.1f}, '
               f'median {median(loads):.1f}; a `rustc` was running at the start or end of '
               f'{builds} of {children} children.')
    out.append('')


def rates(cell):
    """What one more instance costs in each arm, in seconds, from a cell's records."""
    top = max(n for n in cell.sizes if cell.totals('warm', n) and cell.totals('cold-one', n))
    learn = median(cell.totals('warm', 1))
    out = {
        'cold': median([c['wall_s'] for c in cell.by['cold']]),
        'learn': learn,
        'warm': (median(cell.totals('warm', top)) - learn) / (top - 1) if top > 1 else learn,
        'cold-one': median(cell.totals('cold-one', top)) / top,
    }
    for arm, base in (('cold-adaptive', 0.0), ('warm-exact', learn), ('warm-attributed', learn)):
        sizes = sorted({c['n'] for c in cell.by[arm]})
        if sizes:
            n = sizes[-1]
            out[arm] = (median(cell.totals(arm, n)) - base) / (n - 1 if base else n)
    return out


def price(cell_rates, arm, n):
    """Seconds one child of `arm` over a batch of `n` takes at these rates, or `None`."""
    r = cell_rates
    if arm == 'cold':
        return r['cold']
    if arm == 'trace-bytes':
        return r['learn']
    if arm == 'cold-one':
        return n * r['cold-one']
    if arm == 'warm':
        return r['learn'] + (n - 1) * r['warm']
    if arm not in r:
        return None
    if arm == 'cold-adaptive':
        return n * r[arm]
    return r['learn'] + (n - 1) * r[arm]


def estimate(path, plan, factor):
    sys.path.insert(0, str(HERE))
    import run
    children = [r for r in iter_jsonl(path) if r['kind'] == 'child' and not r.get('discarded')]
    measured = {}
    for shape in {c['shape'] for c in children}:
        for workers in {c['workers'] for c in children if c['shape'] == shape}:
            cell = Cell([c for c in children if (c['shape'], c['workers']) == (shape, workers)])
            if cell.by['warm'] and cell.by['cold']:
                measured[shape, workers] = rates(cell)
    totals, unpriced = collections.Counter(), collections.Counter()
    for shape, workers, arm, n, _, _ in run.cells(plan):
        near = [w for (s, w) in measured if s == shape and w <= workers]
        cost = price(measured[shape, max(near)], arm, n) if near else None
        if cost is None:
            unpriced[shape, workers, arm] += 1
        else:
            totals[shape, workers] += cost
    out = [f'| Cell | laptop seconds | × {factor:g}, hours |', '|---|--:|--:|']
    for (shape, workers), cost in totals.items():
        plural = 's' if workers > 1 else ''
        out.append(f'| {shape}, {workers} worker{plural} | {cost:,.0f} | '
                   f'{cost * factor / 3600:.1f} |')
    whole = sum(totals.values())
    out.append(f'| all | {whole:,.0f} | {whole * factor / 3600:.1f} |')
    for (shape, workers, arm), count in unpriced.items():
        out.append(f'\nNot priced: {count} `{arm}` children of {shape} at {workers} workers.')
    return '\n'.join(out) + '\n'


def tables(path):
    records = list(iter_jsonl(path))
    header = next(r for r in records if r['kind'] == 'header')
    every = [r for r in records if r['kind'] == 'child']
    children = [r for r in every if not r.get('discarded')]
    out = ['# #1991: cold against warm to a verified point, laptop stage\n',
           f"Generated by `tables.py tables` from `{pathlib.Path(path).name}` "
           f"({len(children):,} children, and {len(every) - len(children)} discarded because a "
           f"`rustc` ran beside them and run again). Zeebra `{header['commit']}`, `--release`. "
           f"{header['machine']} **Development figures, unpinned, laptop.**\n"]
    for shape in sorted({c['shape'] for c in children}):
        shape_tables(shape, [c for c in children if c['shape'] == shape], out)
    return '\n'.join(out).rstrip('\n') + '\n'


def self_test():
    # A learning run of 1.5 cold solves and applies at half: ahead from the third instance.
    assert break_even(1.5, 0.5, 1.0, 1.0) == 3
    assert 1.5 + 2 * 0.5 < 3 * 1.0 and not 1.5 + 0.5 < 2 * 1.0
    assert break_even(0.9, 2.0, 1.0, 1.0) == 1
    assert break_even(1.5, 1.0, 1.0, 1.0) is None
    assert break_even(2.0, 0.5, 1.0, 1.0) == 4 and 2.0 + 3 * 0.5 < 4 and not 2.0 + 2 * 0.5 < 3
    assert quantile([1, 2, 3, 4, 5], 0.5) == 3 and quantile([0, 10], 0.1) == 1
    assert spread([2.0]) == '2.000' and spread([1, 2, 4]) == '2.000 (1.000–4.000)'
    assert slim(dict(seed=1, point=['3', '4'], outcome='point')) == dict(
        seed=1, outcome='point',
        point_sha256=hashlib.sha256(b'3 4').hexdigest()[:16])
    assert slim(dict(seed=1, point=None, outcome='no-base-field-point')) == dict(
        seed=1, outcome='no-base-field-point')

    def instance(seed, role, total, basis, fallback=False, check=None):
        line = dict(seed=seed, role=role, total_ms=total, basis_ms=basis, operators_ms=1.0,
                    sequence_ms=1.0, dependence_ms=1.0, extraction_ms=0.5, verify_ms=0.1,
                    outcome='point' if seed % 2 else 'no-base-field-point')
        if seed % 2:
            line['point_sha256'] = f'{seed:016x}'
        if role == 'apply':
            line.update(fallback='Pivot { round: 1 }' if fallback else None, rounds=3,
                        forward_products=60, backward_products=20, check_products=20,
                        check_ms=check)
        return line

    def child(arm, n, rep, wall, instances, index=0, workers=1, process=None):
        return dict(kind='child', shape='toy', row='toy-row', workers=workers, arm=arm, n=n,
                    rep=rep, index=index, wall_s=wall, exit=0, peak_rss_bytes=64 * MIB,
                    load1=2.0, rustc=False, rustc_after=False, instances=instances,
                    process=process or {})

    def study(diverge=False, wrong=False):
        children = [child('trace-bytes', 1, 0, 0.1, [], process=dict(
            retained_bytes=1000, clone_bytes=900, rounds=5, barren_rounds=2, rows=40,
            zero_rows=30))]
        for rep in range(2):
            for seed in range(10):
                children.append(child('cold', 10, rep, 0.100,
                                      [instance(seed, 'cold', 96.0, 80.0)], index=seed))
            for n in (1, 10):
                children.append(child('cold-one', n, rep, 0.004 + 0.095 * n,
                                      [instance(s, 'cold', 95.0, 79.0) for s in range(n)]))
                lines = [instance(0, 'learn', 136.0, 120.0)]
                for s in range(1, n):
                    fell = diverge and s == 4 and rep == 0
                    lines.append(instance(s, 'apply', 100.0 if fell else 36.0,
                                          84.0 if fell else 20.0, fallback=fell))
                if wrong and n == 10:
                    lines[3]['outcome'] = 'no-base-field-point'
                    lines[3].pop('point_sha256')
                children.append(child('warm', n, rep, 0.140 + 0.036 * (n - 1), lines))
        children.append(child('warm-attributed', 10, 0, 0.6, [instance(0, 'learn', 136.0, 120.0)] + [
            instance(s, 'apply', 36.0, 20.0, check=5.0) for s in range(1, 10)]))
        children.append(child('warm-exact', 10, 0, 0.928, []))
        children.append(child('cold-adaptive', 10, 0, 1.908, []))
        return children

    compared, wrong, reference = agreement(study())
    assert not wrong and len(reference) == 10 and compared == 2 * (10 + 11 + 11) + 10
    cell = Cell(study())
    assert cell.sizes == [1, 10] and cell.largest == 10
    assert abs(cell.total('cold', 10, 0) - 1.0) < 1e-9 and cell.total('cold', 11, 0) is None
    assert abs(cell.total('warm', 10, 1) - 0.464) < 1e-9
    assert [round(r, 3) for r in cell.ratios('warm', 'cold', 10)] == [0.464, 0.464]
    out = []
    shape_tables('toy', study(), out)
    text = '\n'.join(out)
    assert '5 with a base-field point, 5 with none' in text, text
    assert 'The batch of 10: 5 with a point, 5 without.' in text
    assert '| 10 | 2/2/2 | 1.00 (1.00–1.00) | 0.95 (0.95–0.95) | 0.46 (0.46–0.46) |' in text, text
    assert '**warm(10) ÷ cold(10) = 0.464 (0.464–0.464)**. N = 100 was not run' in text
    # (0.140 + 99 x 0.036) / (100 x 0.100)
    assert 'warm(100) ÷ cold(100) = 0.370 from that intercept' in text and 'meets the bar' in text
    # 0.140 + (N-1) 0.036 < 0.100 N from N = 2.
    assert 'Break-even against cold: N = 2 ' in text, text
    assert 'the ratio tends to 0.360' in text
    assert 'Divergences: 0 of 18 applies fell back.' in text
    assert 'apply ÷ cold, the whole solve: median 0.375' in text, text
    assert 'apply ÷ cold, the basis alone (check included): median 0.250' in text
    assert '25.0% of the apply\'s basis clock' in text and '20.0% of its coefficient' in text
    assert '136.0 ms against 96.0 ms' in text and '1.500×' in text
    assert ('warm under the exact certificate, N = 10: 0.93 s against 0.46 (0.46–0.46) s under '
            'the randomized check, 2.0×.') in text, text
    # 1.908 s for the default engine against 0.954 s conventional in one process and 0.464 s warm.
    assert ('the default engine cold in one process, N = 10: 1.91 s, 2.000× conventional F4 in '
            'one process. **warm(10) ÷ that = 0.243.**') in text, text
    assert '1,000 heap bytes' in text and '30 of 40 rows zero' in text

    out = []
    shape_tables('toy', study(diverge=True), out)
    text = '\n'.join(out)
    assert 'Divergences: 1 of 18 applies fell back.' in text, text
    assert 'seed 4: `Pivot { round: 1 }`, basis clock 84.0 ms against 20.0 ms' in text, text
    assert '(+64.0 ms)' in text

    r = rates(Cell(study()))
    assert abs(r['cold'] - 0.1) < 1e-9 and abs(r['learn'] - 0.14) < 1e-9
    assert abs(r['warm'] - 0.036) < 1e-9 and abs(r['cold-one'] - 0.0954) < 1e-9
    assert abs(r['cold-adaptive'] - 0.1908) < 1e-9
    assert abs(price(r, 'warm', 100) - (0.14 + 99 * 0.036)) < 1e-9
    assert price(r, 'cold', 100) == r['cold'] and price(r, 'trace-bytes', 1) == r['learn']
    assert abs(price(r, 'warm-exact', 10) - 0.928) < 1e-9
    assert price({k: v for k, v in r.items() if k != 'warm-exact'}, 'warm-exact', 10) is None

    out = []
    shape_tables('toy', study(wrong=True), out)
    text = '\n'.join(out)
    assert '**Withheld**: 2 answers differ' in text and '| N |' not in text, text
    print('tables.py self-test: ok')


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--self-test', action='store_true')
    sub = parser.add_subparsers(dest='command')
    p = sub.add_parser('pack')
    p.add_argument('journal')
    p.add_argument('--out', required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--binary-sha256', required=True)
    p.add_argument('--machine', required=True)
    p = sub.add_parser('tables')
    p.add_argument('records')
    p = sub.add_parser('estimate')
    p.add_argument('records')
    p.add_argument('--plan', required=True)
    p.add_argument('--factor', type=float, default=1.0)
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.command == 'pack':
        pack(args)
    elif args.command == 'tables':
        sys.stdout.write(tables(args.records))
    elif args.command == 'estimate':
        sys.stdout.write(estimate(args.records, args.plan, args.factor))
    else:
        parser.print_usage(sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
