#!/usr/bin/env python3
"""Tables for M38's Z0 read and 31-bit stage attribution against grobx (#1568).

    table.py extract JOB_DIR... records.jsonl.gz    one line per attempt, from the jobs' journals
    table.py tables records.jsonl.gz [JOB...]       the tables in tables.md, from those sessions

A session is one bench-job job. `tables` reads the sessions named (default: every session that
is not void under the 20% rule, or all of them when every one is void) and pairs repetitions
inside a session.

A sample is an attempt that completed and was not flagged contaminated. A time is the in-process
call: `call_ns` for Zeebra, `solve_ns` for grobx. A row's ratio is the median of per-repetition
ratios with a paired bootstrap where both arms hold the same clean repetitions, and a ratio of
medians with each side resampled otherwise (`research/m36-scoreboard/scoreboard.py`'s rule). A
stage's figure is the median over a row's samples; a share is taken inside one attempt.
"""
import collections
import gzip
import json
import math
import pathlib
import random
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
        'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
FAMILY = {'gen-chandrasekhar-h': 'Chandrasekhar-H', 'katsura': 'Katsura', 'eco': 'Eco',
          'mq-full': 'MQ', 'noon': 'Noon'}
REGIME = {'Chandrasekhar-H': 'R1', 'Katsura': 'R2', 'Eco': 'R2', 'MQ': 'R3', 'Noon': 'R4'}
PLAN_ROWS = ('eco-12', 'eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-11-s0')
STAGES = ('bookkeeping', 'symbolic', 'elimination', 'interreduction')
ROUND_CLOCKS = ('select', 'symbolic', 'encode', 'reduce', 'backsub', 'record', 'decode', 'update')
INTER_CLOCKS = ('symbolic', 'encode', 'reduce', 'decode')
# grobx's report clocks on Zeebra's stages, as `m33-grobx-attribution.md` §2 mapped them.
GROBX_STAGE = {'bookkeeping': ('select', 'update', 'record'), 'symbolic': ('symbolic', 'encode'),
               'elimination': ('reduce', 'backsub', 'decode')}
GATE_STAGES = ('bookkeeping', 'symbolic', 'elimination', 'kernel', 'outside', 'interreduction',
               'other')
LABEL = {'kernel': 'elimination: the kernels', 'outside': 'elimination: outside the kernels'}
# Noon is reported and not counted toward a rule: the plan's §2 leaves it to #1416.
SCORED = ('Chandrasekhar-H', 'Katsura', 'Eco', 'MQ')
SEED = 'm38-z0'


def family(row):
    return next(v for k, v in FAMILY.items() if row.startswith(k))


def report_lines(text):
    """grobx's report: `(kind, {key: value})` per line, numbers parsed."""
    for line in text.splitlines():
        parts = line.split()
        if len(parts) < 2:
            continue
        fields = {}
        for p in parts[2:]:
            k, sep, v = p.partition('=')
            if sep:
                try:
                    fields[k] = int(v)
                except ValueError:
                    try:
                        fields[k] = float(v)
                    except ValueError:
                        fields[k] = v
        yield parts[1], fields


def grobx_summary(text):
    """Per engine run the round totals (clocks in ns, charges, matrix entries), the final
    interreduction, the basis text and the call's end, from one report."""
    runs, inter, end, text_ns = [], None, None, 0
    for kind, f in report_lines(text):
        if kind == 'run':
            runs.append(dict(engine=f.get('engine'), reduce=f.get('reduce'), rounds=0, zero=0,
                             reductions=0, subtracted=0, entries=0, setup_ns=0,
                             **{f'{c}_ns': 0 for c in ROUND_CLOCKS}))
        elif kind in ('inputs', 'substitute', 'echelon', 'enter') and runs:
            runs[-1]['setup_ns'] += round(f.get('time', f.get('read', 0)) * 1e9)
            runs[-1]['subtracted'] += f.get('subtracted', 0)
        elif kind == 'round' and runs:
            r = runs[-1]
            r['rounds'] += 1
            for k in ('reductions', 'zero', 'subtracted', 'entries'):
                r[k] += f.get(k, 0)
            for c in ROUND_CLOCKS:
                r[f'{c}_ns'] += round(f.get(c, 0) * 1e9)
        elif kind == 'ran' and runs:
            runs[-1].update(outcome=f.get('outcome'), run_ns=round(f.get('time', 0) * 1e9))
        elif kind == 'inter':
            inter = dict(rows=f['rows'], columns=f['columns'], entries=f['entries'],
                         subtracted=f['subtracted'], elements=f['elements'],
                         **{f'{c}_ns': round(f.get(c, 0) * 1e9) for c in INTER_CLOCKS})
        elif kind == 'text':
            text_ns += round(f.get('time', 0) * 1e9)
        elif kind == 'end':
            end = round(f.get('time', 0) * 1e9)
    return dict(runs=runs, inter=inter, text_ns=text_ns, end_ns=end)


def extract(jobs, out):
    with gzip.open(out, 'wt') as sink:
        for job in jobs:
            extract_job(job.rstrip('/'), sink)


def extract_job(job, sink):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    name = pathlib.Path(job).name
    flagged, void = {}, None
    for r in rows:
        if r['kind'] == 'stop':
            verdict = r['values'].get('contamination', {})
            flagged.update(verdict.get('flagged', {}))
            void = verdict.get('void', void)
    verdict = {r['exit_digest']: (r['details']['attempt_id'], r['status'])
               for r in rows if r['kind'] == 'verdict'}
    for e in (r for r in rows if r['kind'] == 'exit'):
        c = e['cell']
        attempt, status = verdict.get(e['digest'], (None, None))
        field, row = c['instance'].split('/')
        record = dict(job=name, session_void=void, field=field, row=row, arm=c['arm'],
                      rep=c['rep'], attempt=attempt, harness=status, flagged=attempt in flagged,
                      flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                             for reason in flagged.get(attempt, [])],
                      khz=(e['metadata'].get('perf') or {}).get('effective_khz'))
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            rec = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError):
            rec = {}
        if c['arm'] == 'grobx-exact':
            done = rec.get('basis_reduced_v1') is not None and not rec.get('stopped')
            record.update(ns=rec.get('solve_ns'), digest=rec.get('basis_reduced_v1'),
                          complete=done, version=rec.get('version'),
                          exact_reduction=rec.get('exact_reduction'), stats=rec.get('stats'),
                          grobx=grobx_summary(rec['report']) if rec.get('report') else None)
        else:
            record.update(ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                          complete=rec.get('status') == 'complete', route=rec.get('route'),
                          **{k: rec.get(k) for k in ('counters', 'lane_census', 'batches',
                                                     'lane_batches', 'scan_batches')})
        record['call_peak_rss_bytes'] = rec.get('call_peak_rss_bytes')
        sink.write(json.dumps(record, sort_keys=True) + '\n')


class Records:
    def __init__(self, records):
        self.all = records
        self.ok = collections.defaultdict(list)
        self.dropped = collections.Counter()
        for r in self.all:
            if r['flagged']:
                self.dropped['contaminated'] += 1
            elif not r['complete'] or r['ns'] is None:
                self.dropped['incomplete'] += 1
            else:
                self.ok[(r['field'], r['row'], r['arm'])].append(r)

    def of(self, field, row, arm):
        return self.ok.get((field, row, arm), [])

    def seconds(self, field, row, arm):
        v = [r['ns'] / 1e9 for r in self.of(field, row, arm)]
        return statistics.median(v) if v else None


def by_rep(recs):
    return {(r['job'], r['rep']): r['ns'] / 1e9 for r in recs}


def row_ratio(R, field, row, num, den):
    a, b = by_rep(R.of(field, row, num)), by_rep(R.of(field, row, den))
    if not (a and b):
        return None, None
    seed = f'{SEED}/{row}@{field}/{num}/{den}'
    common = sorted(set(a) & set(b))
    if len(common) >= 3 and len(common) == len(a) == len(b):
        ratios = [a[k] / b[k] for k in common]
        ci = bench_stats.paired_ratio(bench_stats.paired_ratios(a, b), seed=seed)
        return ci, lambda rng: statistics.median(rng.choices(ratios, k=len(ratios)))
    av, bv = list(a.values()), list(b.values())
    ci = bench_stats.independent_ratio(av, bv, seed=seed)
    return ci, lambda rng: (statistics.median(rng.choices(av, k=len(av)))
                            / statistics.median(rng.choices(bv, k=len(bv))))


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def regime_geo(R, field, rows, num, den, draws=bench_stats.DRAWS):
    """Geometric mean within each family, then across families, bootstrapped over repetitions."""
    rng = random.Random(f'{SEED}/{field}/{"+".join(rows)}')
    samplers = {}
    for row in rows:
        ci, draw = row_ratio(R, field, row, num, den)
        if ci is None:
            return None
        samplers[row] = (ci.median, draw)

    def point(resample):
        by = collections.defaultdict(list)
        for row in rows:
            fixed, draw = samplers[row]
            by[family(row)].append(draw(rng) if resample else fixed)
        return geo([geo(v) for v in by.values()])

    boot = sorted(point(True) for _ in range(draws))
    return point(False), boot[int(0.025 * len(boot))], boot[int(0.975 * len(boot)) - 1]


def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def show(x, digits=2):
    return '–' if x is None else f'{x:.{digits}f}'


def pct(x, digits=1):
    return '–' if x is None else f'{100 * x:.{digits}f}%'


def zeebra_stages(R, field, row, arm='zeebra-sig'):
    """Median seconds of each engine clock on one row, with the call and what it leaves over."""
    recs = [r for r in R.of(field, row, arm) if r.get('counters')]
    if not recs:
        return None
    out = {s: med([r['counters'][f'{s}_ns'] / 1e9 for r in recs]) for s in STAGES}
    out['hashing'] = med([r['counters']['element_hashing_ns'] / 1e9 for r in recs])
    out['call'] = med([r['ns'] / 1e9 for r in recs])
    out['other'] = med([(r['ns'] - sum(r['counters'][f'{s}_ns'] for s in STAGES)) / 1e9 for r in recs])
    out['products'] = recs[0]['counters']['coefficient_products']
    assert len({r['counters']['coefficient_products'] for r in recs}) == 1, (field, row)
    return out


def grobx_stages(R, field, row):
    """The same split of grobx's call from its report: rounds on Zeebra's stages, the final
    interreduction, the basis text, and the rest of `solve_ns`."""
    recs = [r for r in R.of(field, row, 'grobx-exact') if r.get('grobx')]
    if not recs:
        return None

    def one(r):
        g = r['grobx']
        parts = {s: sum(run[f'{c}_ns'] for run in g['runs'] for c in clocks) / 1e9
                 for s, clocks in GROBX_STAGE.items()}
        parts['interreduction'] = sum(g['inter'][f'{c}_ns'] for c in INTER_CLOCKS) / 1e9
        parts['text'] = g['text_ns'] / 1e9
        parts['call'] = r['ns'] / 1e9
        parts['other'] = parts['call'] - sum(parts[s] for s in STAGES) - parts['text']
        parts['encode'] = sum(run['encode_ns'] for run in g['runs']) / 1e9
        parts['decode'] = sum(run['decode_ns'] for run in g['runs']) / 1e9
        parts['kernel'] = sum(run['reduce_ns'] + run['backsub_ns'] for run in g['runs']) / 1e9
        parts['charges'] = sum(run['subtracted'] for run in g['runs'])
        parts['entries'] = sum(run['entries'] for run in g['runs'])
        parts['inter_charges'] = g['inter']['subtracted']
        parts['inter_reduce'] = g['inter']['reduce_ns'] / 1e9
        parts['route'] = '→'.join(run['engine'] for run in g['runs'])
        return parts

    each = [one(r) for r in recs]
    assert len({(p['charges'], p['inter_charges'], p['route']) for p in each}) == 1, (field, row)
    out = {k: med([p[k] for p in each]) for k in each[0] if k != 'route'}
    out['route'] = each[0]['route']
    return out


def census(R, row, arm):
    """Per-attempt census shares on one 2^31 - 1 row, medians."""
    recs = [r for r in R.of('m31', row, arm) if r.get('lane_census')]
    if not recs:
        return None
    counts = [{k: v for k, v in r['lane_census'].items() if not k.endswith('_ticks')} for r in recs]
    assert all(c == counts[0] for c in counts), row
    c = counts[0]
    shares = collections.defaultdict(list)
    for r in recs:
        x = r['lane_census']
        call, kernel = x['call_ticks'], x['lane_kernel_ticks']
        clocked = (x['reducer_in_ticks'] + x['lane_load_ticks'] + x['element_in_ticks']
                   + x['back_ticks'])
        rate = x['back_ticks'] / x['entries_back'] if x['entries_back'] else 0.0
        estimated = rate * (x['lane_out_entries'] + x['dense_applications'] + x['sparse_applications'])
        shares['lane_kernel'].append(kernel / call)
        shares['field_kernel'].append(x['field_kernel_ticks'] / call)
        shares['conversion'].append((clocked + estimated) / call)
        shares['conversion_outside'].append((clocked - x['lane_load_ticks']) / call)
        if arm == 'census-arms' and kernel:
            shares['dense_kernel'].append(x['dense_ticks'] / kernel)
            shares['sparse_kernel'].append(x['sparse_ticks'] / kernel)
            shares['load_kernel'].append(x['lane_load_ticks'] / kernel)
            shares['scan_kernel'].append((kernel - x['lane_load_ticks'] - x['dense_ticks']
                                          - x['sparse_ticks']) / kernel)
            shares['dense_call'].append(x['dense_ticks'] / call)
            shares['sparse_call'].append(x['sparse_ticks'] / call)
        for s in STAGES:
            shares[s].append(r['counters'][f'{s}_ns'] / r['ns'])
    out = {k: (statistics.median(v), min(v), max(v)) for k, v in shares.items()}
    out['counts'] = c
    out['n'] = len(recs)
    out['seconds'] = med([r['ns'] / 1e9 for r in recs])
    return out


def span(t, digits=1):
    if t is None:
        return '–'
    m, lo, hi = t
    return f'{100 * m:.{digits}f}% ({100 * lo:.{digits}f}–{100 * hi:.{digits}f})'


def scores(R, out):
    out += ['## 1. E31 and the E64 guard at Z0', '',
            '`zeebra-exact` (dispatcher, one worker) ÷ `grobx-exact` (0.202.1, `exact_reduction`, one '
            'thread). R is the median of per-repetition ratios with a paired bootstrap; n is clean '
            'samples, Zeebra/grobx.', '']
    verdicts = {}
    for field, score in (('m31', 'E31'), ('w59', 'E64')):
        out += [f'### {score} ({field})', '',
                '| Row | Regime | Zeebra (s) | grobx (s) | R | 95% | n | Route | Digests |',
                '|---|---|--:|--:|--:|---|---|---|---|']
        above = []
        for row in ROWS:
            ci, _ = row_ratio(R, field, row, 'zeebra-exact', 'grobx-exact')
            z, g = R.of(field, row, 'zeebra-exact'), R.of(field, row, 'grobx-exact')
            digests = {r['digest'] for arm in ('zeebra-exact', 'grobx-exact', 'zeebra-sig',
                                               'census-arms', 'census-batches')
                       for r in R.of(field, row, arm)}
            routes = '/'.join(sorted({r['route'] for r in z}))
            if ci is not None and ci.median > 1.10:
                above.append(f'{row}@{field}')
            out.append(f"| `{row}@{field}` | {REGIME[family(row)]} | "
                       f"{show(R.seconds(field, row, 'zeebra-exact'), 3)} | "
                       f"{show(R.seconds(field, row, 'grobx-exact'), 3)} | "
                       f"{show(ci.median if ci else None, 3)} | "
                       f"{'–' if ci is None else f'{ci.lo:.3f}–{ci.hi:.3f}'} | {len(z)}/{len(g)} | "
                       f"{routes} | {len(digests)} |")
        out += ['', '| Regime | Geometric mean | 95% |', '|---|--:|---|']
        misses = []
        for regime in ('R1', 'R2', 'R3', 'R4'):
            rows = [r for r in ROWS if REGIME[family(r)] == regime]
            got = regime_geo(R, field, rows, 'zeebra-exact', 'grobx-exact')
            if got is None:
                out.append(f'| {regime} | – | – |')
                continue
            est, lo, hi = got
            if est > 1.00 or hi > 1.05:
                misses.append(regime)
            out.append(f'| {regime} | {est:.3f} | {lo:.3f}–{hi:.3f} |')
        met = not above and not misses
        verdicts[score] = met
        out += ['', f"**{score}: {'met' if met else 'missed'}.** "
                + (f"Rows above 1.10: {', '.join(above) or 'none'}. " if not met else '')
                + (f"Regimes over the mean rule: {', '.join(misses) or 'none'}." if not met else ''), '']
    return verdicts


def census_tables(R, out):
    out += ['## 2. The lane census by arm at 2³¹ − 1', '',
            'From `census-arms` attempts (`--engine sig --stages --lane-census arms`), shares inside '
            'one attempt, median (range). An arm\'s time is the application plus the scan to the next '
            'nonzero column, as in #1414.', '',
            '| Row | Dense applications | Sparse applications | Products in the dense arm | '
            'Dense arm, of the kernel | Sparse arm, of the kernel | Unpivoted scan | '
            'Dense arm, of the call | Sparse arm, of the call | n |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row in ROWS:
        a = census(R, row, 'census-arms')
        if a is None:
            continue
        c = a['counts']
        applied = c['dense_products'] + c['sparse_products']
        out.append(f"| `{row}` | {c['dense_applications']:,} | {c['sparse_applications']:,} | "
                   f"{pct(c['dense_products'] / applied) if applied else '–'} | "
                   f"{span(a.get('dense_kernel'))} | {span(a.get('sparse_kernel'))} | "
                   f"{span(a.get('scan_kernel'))} | {span(a.get('dense_call'))} | "
                   f"**{span(a.get('sparse_call'))}** | {a['n']} |")
    out += ['', 'From `census-batches` attempts (the coarser clock, which is the one to read the '
            'kernel\'s and the conversions\' share of the call from):', '',
            '| Row | Batches | On field rows | Products | On field rows | Lane kernel, of the call | '
            'Field-row kernel, of the call | Conversion, of the call | n |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row in ROWS:
        b = census(R, row, 'census-batches')
        if b is None:
            continue
        c = b['counts']
        batches = c['lane_batches'] + c['field_batches']
        products = c['lane_products'] + c['field_products']
        out.append(f"| `{row}` | {batches} | {c['field_batches']} | {products:,} | "
                   f"{pct(c['field_products'] / products, 3)} | **{span(b['lane_kernel'])}** | "
                   f"{span(b['field_kernel'])} | {span(b['conversion'])} | {b['n']} |")
    out += ['', 'What the census costs: its attempts ÷ the uncounted `zeebra-sig` attempt of the same '
            'repetition, median.', '', '| Row | `census-batches` | `census-arms` |', '|---|--:|--:|']
    for row in ROWS:
        cells = []
        for arm in ('census-batches', 'census-arms'):
            a, b = by_rep(R.of('m31', row, arm)), by_rep(R.of('m31', row, 'zeebra-sig'))
            common = sorted(set(a) & set(b))
            cells.append(show(med([a[k] / b[k] for k in common]), 3))
        out.append(f'| `{row}` | {cells[0]} | {cells[1]} |')
    out.append('')


def stage_tables(R, out):
    out += ['## 3. Stage clocks on both sides', '',
            'Zeebra: `zeebra-sig` (`--engine sig --stages`, the signature engine forced, which is the '
            'route the dispatcher takes), its `SigF4Statistics` clocks. grobx: its report\'s round '
            'clocks, mapped as `m33-grobx-attribution.md` §2 did: bookkeeping = select + update + '
            'record, symbolic = symbolic + encode, elimination = reduce + backsub + decode, '
            'interreduction = its final `inter` matrix. "Other" is the call less the four stages '
            '(and, for grobx, less its basis text, which is shown apart). Median seconds; share is '
            'of that engine\'s call.', '']
    table = {}
    for field in ('m31', 'w59'):
        out += [f'### {field}', '',
                '| Row | Stage | Zeebra (s) | of its call | grobx (s) | of its call | '
                'Zeebra − grobx (s) | Zeebra ÷ grobx | Excess, of Zeebra\'s call |',
                '|---|---|--:|--:|--:|--:|--:|--:|--:|']
        for row in ROWS:
            z, g = zeebra_stages(R, field, row), grobx_stages(R, field, row)
            if z is None or g is None:
                continue
            table[(field, row)] = (z, g)
            for s in STAGES + ('other',):
                out.append(f"| `{row}` | {s} | {show(z[s], 3)} | {pct(z[s] / z['call'])} | "
                           f"{show(g[s], 3)} | {pct(g[s] / g['call'])} | {z[s] - g[s]:+.3f} | "
                           f"{show(z[s] / g[s] if g[s] > 0 else None, 2)} | "
                           f"{pct((z[s] - g[s]) / z['call'])} |")
            out.append(f"| `{row}` | basis text | – | – | {show(g['text'], 3)} | "
                       f"{pct(g['text'] / g['call'])} | {-g['text']:+.3f} | – | "
                       f"{pct(-g['text'] / z['call'])} |")
            out.append(f"| `{row}` | **call** | {show(z['call'], 3)} | | {show(g['call'], 3)} | | "
                       f"{z['call'] - g['call']:+.3f} | {show(z['call'] / g['call'], 2)} | "
                       f"{pct((z['call'] - g['call']) / z['call'])} |")
        out.append('')
    out += ['`zeebra-sig` ÷ `zeebra-exact`, paired by repetition (the forced engine against the '
            'dispatcher, which is what lets the stage clocks stand for the scored arm):', '',
            '| Row | m31 | w59 |', '|---|--:|--:|']
    for row in ROWS:
        cells = []
        for field in ('m31', 'w59'):
            ci, _ = row_ratio(R, field, row, 'zeebra-sig', 'zeebra-exact')
            cells.append(show(ci.median if ci else None, 3))
        out.append(f'| `{row}` | {cells[0]} | {cells[1]} |')
    out.append('')
    return table


def elimination_parts(R, table, out):
    """Splits elimination at 2^31 - 1 into the kernels and the rest, and adds both to `table`."""
    out += ['### 3b. Elimination in parts, at 2³¹ − 1', '',
            'Zeebra\'s kernels are the lane kernel and the field-row kernel, each `census-batches`\'s '
            'share of the call applied to `zeebra-sig`\'s call; the arms split the lane kernel by '
            '`census-arms`\'s shares of it. "Outside the kernels" is the elimination clock less the '
            'kernels: building rows, settling, promoting, and part of the lane\'s conversions. The '
            'conversion column is the census\'s three conversions clocked outside the kernel '
            '(reducer block in, new elements in, rows back), shown beside it and not as a part of '
            'it: some of that time falls outside the elimination clock. grobx\'s kernel is reduce + backsub and its part outside is decode; its '
            'encode is in symbolic under §3\'s mapping and is shown so it can be moved. grobx\'s '
            'reduce clock holds whatever setup its reduction does, so its "outside" is a floor.', '',
            '| Row | Zeebra kernels (s) | sparse arm | dense arm | field rows | Zeebra outside the '
            'kernels (s) | Lane conversions outside the kernel (s) | grobx reduce + backsub (s) | grobx decode (s) | '
            'grobx encode (s) | Kernels, Z ÷ g | Kernels, Z − g (s) | Outside, Z − g (s) |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row in ROWS:
        if ('m31', row) not in table:
            continue
        z, g = table[('m31', row)]
        b, a = census(R, row, 'census-batches'), census(R, row, 'census-arms')
        if b is None or a is None:
            continue
        lane, field = b['lane_kernel'][0] * z['call'], b['field_kernel'][0] * z['call']
        z['kernel'] = lane + field
        z['outside'] = z['elimination'] - z['kernel']
        g['outside'] = g['decode']
        sparse = a['sparse_kernel'][0] * lane if 'sparse_kernel' in a else 0.0
        dense = a['dense_kernel'][0] * lane if 'dense_kernel' in a else 0.0
        out.append(f"| `{row}` | {z['kernel']:.3f} | {sparse:.3f} | {dense:.3f} | {field:.3f} | "
                   f"{z['outside']:.3f} | {b['conversion_outside'][0] * z['call']:.3f} | {g['kernel']:.3f} | "
                   f"{g['decode']:.3f} | {g['encode']:.3f} | {z['kernel'] / g['kernel']:.2f} | "
                   f"{z['kernel'] - g['kernel']:+.3f} | {z['outside'] - g['outside']:+.3f} |")
    out.append('')


def symbolic_table(R, table, out):
    out += ['### 3c. Symbolic preprocessing per matrix entry, at 2³¹ − 1', '',
            'Zeebra\'s entries are the census\'s reducer and target entries over every batch; grobx\'s '
            'are its rounds\' `entries`, of which it takes some rows from the previous round\'s '
            'matrix instead of building them (`m38-31bit-counts.md` §4), so its figure is per entry '
            'of the matrix and not per entry built.', '',
            '| Row | Zeebra entries (M) | grobx entries (M) | Entries, Z ÷ g | Zeebra symbolic '
            'ns/entry | grobx symbolic + encode ns/entry | Z ÷ g |',
            '|---|--:|--:|--:|--:|--:|--:|']
    for row in ROWS:
        b = census(R, row, 'census-batches')
        if ('m31', row) not in table or b is None:
            continue
        z, g = table[('m31', row)]
        c = b['counts']
        ze = sum(c[k] for k in ('lane_reducer_entries', 'lane_target_entries',
                                'field_reducer_entries', 'field_target_entries'))
        zn, gn = z['symbolic'] / ze * 1e9, g['symbolic'] / g['entries'] * 1e9
        out.append(f"| `{row}` | {ze / 1e6:,.1f} | {g['entries'] / 1e6:,.1f} | {ze / g['entries']:.2f} | "
                   f"{zn:.1f} | {gn:.1f} | {zn / gn:.2f} |")
    out.append('')


def product_table(R, table, out):
    out += ['## 4. Products, charges and time per product', '',
            'grobx charges a pivot row\'s whole length, lead included (`subtracted`); a Zeebra '
            'product is one tail entry, so Zeebra\'s products plus its pivot applications are on '
            'grobx\'s footing (`m38-31bit-counts.md` §1). Applications are the census\'s, so the '
            'footing is at 2³¹ − 1 only; at 2⁶⁴ − 59 the Zeebra figures are per tail product and '
            'read about 1% high against grobx\'s. Zeebra\'s kernel time is §3b\'s; an arm\'s is its '
            '`census-arms` share of the lane kernel. grobx\'s is reduce + backsub. Counts are '
            'identical across attempts.', '',
            '| Row | Zeebra products (M) | + applications (M) | grobx charges (M) | Work, Z ÷ g | '
            'Zeebra kernels, ns/product | sparse arm | dense arm | Zeebra elimination, ns/product | '
            'grobx reduce + backsub, ns/charge | Kernels per product, Z ÷ g | '
            'grobx interreduction charges (M) | ns/charge |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for field in ('m31', 'w59'):
        for row in ROWS:
            if (field, row) not in table:
                continue
            z, g = table[(field, row)]
            a = census(R, row, 'census-arms') if field == 'm31' else None
            b = census(R, row, 'census-batches') if field == 'm31' else None
            gp = g['kernel'] / g['charges'] * 1e9
            if a and b:
                c = a['counts']
                assert c['lane_products'] + c['field_products'] == z['products'], row
                footing = z['products'] + (c['dense_applications'] + c['sparse_applications']
                                           + c['field_pivot_applications'])
                lane = b['lane_kernel'][0] * z['call']
                arm = {}
                for name in ('sparse', 'dense'):
                    work = c[f'{name}_products'] + c[f'{name}_applications']
                    arm[name] = (a[f'{name}_kernel'][0] * lane / work * 1e9
                                 if work and f'{name}_kernel' in a else None)
                kernel = z['kernel'] / footing * 1e9
                cells = (f"{footing / 1e6:,.1f} | {g['charges'] / 1e6:,.1f} | "
                         f"{footing / g['charges']:.2f} | {kernel:.2f} | {show(arm['sparse'])} | "
                         f"{show(arm['dense'])} | {z['elimination'] / footing * 1e9:.2f} | {gp:.2f} | "
                         f"{kernel / gp:.2f}")
            else:
                cells = (f"– | {g['charges'] / 1e6:,.1f} | {z['products'] / g['charges']:.2f} | – | – | "
                         f"– | {z['elimination'] / z['products'] * 1e9:.2f} | {gp:.2f} | –")
            out.append(f"| `{row}@{field}` | {z['products'] / 1e6:,.1f} | {cells} | "
                       f"{g['inter_charges'] / 1e6:,.1f} | "
                       f"{g['inter_reduce'] / g['inter_charges'] * 1e9:.2f} |")
    out.append('')


def outside_kernel(R, table, out):
    out += ['## 5. The time outside the lane kernel (the plan\'s §2c, re-taken)', '',
            'Zeebra\'s call is `zeebra-exact`\'s median; the kernel share is `census-batches`\'s lane '
            'kernel plus field-row kernel, of the call; grobx is `grobx-exact`\'s whole call. All at '
            '2³¹ − 1, one job. The last two columns are arithmetic on the row, not measurements: '
            'the sparse arm\'s share removed, and Zeebra\'s kernels set to grobx\'s reduce + backsub '
            'seconds (§3b).', '',
            '| Row | Zeebra exact (s) | Kernel, of the call | Zeebra outside the kernel (s) | '
            'grobx exact, whole call (s) | Outside ÷ grobx | Sparse arm, of the call | '
            'E31 | E31 with the sparse arm free | E31 with the kernels at grobx\'s reduce + backsub |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    result = {}
    for row in ROWS:
        b, a = census(R, row, 'census-batches'), census(R, row, 'census-arms')
        z, g = R.seconds('m31', row, 'zeebra-exact'), R.seconds('m31', row, 'grobx-exact')
        if None in (b, a, z, g):
            continue
        kernel = b['lane_kernel'][0] + b['field_kernel'][0]
        sparse = a['sparse_call'][0] if 'sparse_call' in a else 0.0
        outside = z * (1 - kernel)
        result[row] = dict(kernel=kernel, sparse=sparse, outside=outside / g, e31=z / g)
        zs, gs = table[('m31', row)]
        level = (z - (zs['kernel'] - gs['kernel']) * z / zs['call']) / g
        out.append(f"| `{row}` | {z:.3f} | {pct(kernel)} | {outside:.3f} | {g:.3f} | "
                   f"**{outside / g:.2f}** | {pct(sparse)} | {z / g:.2f} | {z * (1 - sparse) / g:.2f} | "
                   f"{level:.2f} |")
    out.append('')
    return result


def gates(R, table, outside, out):
    out += ['## 6. The plan\'s §6 rules', '', '### The split rule', '',
            'S keeps its build hours only if the sparse arm is 30% or more of the call on two '
            'families.', '', '| Family | Rows | Sparse arm, of the call | At 30% or more |',
            '|---|---|---|---|']
    families = collections.defaultdict(list)
    for row, v in outside.items():
        families[family(row)].append((row, v['sparse']))
    passing = []
    for fam, rows in families.items():
        ok = all(s >= 0.30 for _, s in rows)
        if ok and fam in SCORED:
            passing.append(fam)
        out.append(f"| {fam} | {', '.join(r for r, _ in rows)} | "
                   f"{', '.join(pct(s) for _, s in rows)} | {'yes' if ok else 'no'} |")
    out += ['', f"**Split rule: {'met' if len(passing) >= 2 else 'not met'}** "
            f"(families with every read row at 30% or more: {', '.join(passing) or 'none'}).", '',
            '### N\'s go rule, by stage', '',
            'A stage qualifies on a row when it is 10% or more of Zeebra\'s call and at least twice '
            'grobx\'s seconds for the same stage; on a family when every read row of the family '
            'qualifies. "Excess" is Zeebra − grobx seconds over Zeebra\'s call. The rule counts the '
            'four scored families; Noon is shown and not counted (the plan\'s §2 leaves it to '
            '#1416, and on Noon-10 grobx hands over to its plain route).', '',
            '| Stage | ' + ' | '.join(f'`{r}`' for r in ROWS if ('m31', r) in table)
            + ' | Families qualifying | Rule (two families) |',
            '|---|' + '--:|' * sum(('m31', r) in table for r in ROWS) + '---|---|']
    ranking = []
    for s in GATE_STAGES:
        cells, fams = [], collections.defaultdict(list)
        for row in ROWS:
            if ('m31', row) not in table:
                continue
            z, g = table[('m31', row)]
            share, ratio = z[s] / z['call'], (z[s] / g[s] if g[s] > 0 else math.inf)
            ok = share >= 0.10 and ratio >= 2.0
            fams[family(row)].append((ok, (z[s] - g[s]) / z['call']))
            cells.append(f"{'**' if ok else ''}{pct(share)}, {ratio:.1f}×, "
                         f"{pct((z[s] - g[s]) / z['call'])}{'**' if ok else ''}")
        qualifying = [f for f, v in fams.items() if all(ok for ok, _ in v)]
        counted = [f for f in qualifying if f in SCORED]
        # What the stage offers on two families: the second-largest family mean excess.
        excess = sorted(((statistics.mean(e for _, e in v), f) for f, v in fams.items()
                         if f in SCORED), reverse=True)
        ranking.append((excess[1][0] if len(excess) > 1 else 0.0, s, qualifying, counted, excess))
        out.append(f"| {LABEL.get(s, s)} | " + ' | '.join(cells)
                   + f" | {', '.join(qualifying) or 'none'} | "
                   f"{'go' if len(counted) >= 2 else 'no-go'} |")
    out += ['', 'Each cell: share of Zeebra\'s call, Zeebra ÷ grobx, excess. Bold cells qualify. '
            'Elimination is also shown in its two parts (§3b), which sum to it.', '',
            '### Ranking by seconds over grobx\'s on two families', '',
            'The figure ranked is the second-largest family excess among the four scored families '
            '(mean over the family\'s rows, as a share of Zeebra\'s call): what the stage offers on '
            'at least two families. Elimination and its two parts are one stage counted three ways.',
            '',
            '| Rank | Stage | Excess by family, of the call, largest first | Families qualifying | Rule |',
            '|--:|---|---|---|---|']
    for k, (_, s, qualifying, counted, excess) in enumerate(sorted(ranking, reverse=True), 1):
        out.append(f"| {k} | {LABEL.get(s, s)} | "
                   + ', '.join(f'{f} {pct(e)}' for e, f in excess)
                   + f" | {', '.join(qualifying) or 'none'} | "
                   f"{'go' if len(counted) >= 2 else 'no-go'} |")
    out.append('')


def sessions(everything, used, out):
    reasons = collections.Counter(f for r in everything for f in r['flags'])
    out += ['## 0. Sessions', '',
            'A session with more than 20% of its attempts flagged is void. Flags by reason, all '
            'sessions: ' + ('; '.join(f'{n} × "{k}"' for k, n in reasons.most_common()) or 'none')
            + '.', '', '| Session | Attempts | Flagged | Void | Read here |',
            '|---|--:|--:|---|---|']
    jobs = list(dict.fromkeys(r['job'] for r in everything))
    for job in jobs:
        recs = [r for r in everything if r['job'] == job]
        out.append(f"| `{job}` | {len(recs)} | {sum(r['flagged'] for r in recs)} | "
                   f"{'yes' if recs[0]['session_void'] else 'no'} | "
                   f"{'yes' if job in used else 'no'} |")
    out += ['', 'Zeebra ÷ grobx by session, over each session\'s unflagged attempts (ratio of '
            'medians), and the unflagged samples behind it, Zeebra/grobx:', '',
            '| Row | ' + ' | '.join(f'`{j}` | n' for j in jobs) + ' |',
            '|---|' + '--:|---|' * len(jobs)]
    per = {job: Records([r for r in everything if r['job'] == job]) for job in jobs}
    for field in ('m31', 'w59'):
        for row in ROWS:
            cells = []
            for job in jobs:
                z = per[job].seconds(field, row, 'zeebra-exact')
                g = per[job].seconds(field, row, 'grobx-exact')
                n = (f"{len(per[job].of(field, row, 'zeebra-exact'))}/"
                     f"{len(per[job].of(field, row, 'grobx-exact'))}")
                cells.append(f"{show(z / g if z and g else None, 3)} | {n}")
            out.append(f"| `{row}@{field}` | " + ' | '.join(cells) + ' |')
    out.append('')


def tables(path, jobs):
    everything = [json.loads(line) for line in gzip.open(path, 'rt')]
    known = list(dict.fromkeys(r['job'] for r in everything))
    if not jobs:
        sound = [j for j in known if not next(r for r in everything if r['job'] == j)['session_void']]
        jobs = sound or known
    assert set(jobs) <= set(known), (jobs, known)
    R = Records([r for r in everything if r['job'] in jobs])
    out = ['# M38 Z0 and the 31-bit stage attribution (#1568)', '',
           'Generated by `table.py tables records.jsonl.gz`; do not edit by hand.', '',
           f"Sessions read: {', '.join(f'`{j}`' for j in jobs)}. {len(R.all)} attempts; dropped: "
           + (', '.join(f'{v} {k}' for k, v in sorted(R.dropped.items())) or 'none') + '.', '']
    sessions(everything, jobs, out)
    scores(R, out)
    census_tables(R, out)
    table = stage_tables(R, out)
    elimination_parts(R, table, out)
    symbolic_table(R, table, out)
    product_table(R, table, out)
    outside = outside_kernel(R, table, out)
    gates(R, table, outside, out)
    print('\n'.join(out))


if __name__ == '__main__':
    if len(sys.argv) >= 4 and sys.argv[1] == 'extract':
        extract(sys.argv[2:-1], sys.argv[-1])
    elif len(sys.argv) >= 3 and sys.argv[1] == 'tables':
        tables(sys.argv[2], sys.argv[3:])
    else:
        sys.exit(__doc__)
