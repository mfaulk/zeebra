#!/usr/bin/env python3
"""Records and tables of the 31-bit re-attribution against grobx (#1970).

    tables.py extract JOB_DIR... --out records.jsonl.gz    one line per attempt, from bench-job journals
    tables.py tables records.jsonl.gz                      the tables in tables.md
    tables.py --self-test

A record is one attempt: where it ran (`source`: a bench-job id, or `laptop` for `run.py`), its
cell (field, row, arm, workers, repetition), whether it completed and was flagged, the in-process
call (`call_ns` for Zeebra, `solve_ns` for grobx), the basis digest, and the reply. A Zeebra
record keeps the whole `m34_matrix` reply; a grobx record keeps its identity, statistics and round
report and drops the echoed input.

A sample is a complete, unflagged attempt. A term's figure is the median over a cell's samples.
The call ratio is the median of per-repetition ratios with a paired bootstrap where both arms
hold the same repetitions, and a ratio of medians otherwise (`tools/bench_stats.py`).

Equal work is checked first: a row whose one-worker batch products are not within 1% of grobx's
subtraction charges is reported as a work difference, and its per-product figures are marked.
Then each term of Zeebra's staged call is set beside grobx's, as a share of the call and of the
gap; a term under 10% of a row's gap is recorded and not pursued.
"""
import argparse
import collections
import gzip
import json
import pathlib
import runpy
import statistics
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_stats  # noqa: E402
import bench_team  # noqa: E402
from research_records import iter_jsonl  # noqa: E402

parse_report = runpy.run_path(str(ROOT / 'tools/external/grobx-trajectory.py'))['parse_report']

FIELD_ORDER = ('m31', 'babybear', 'koalabear')
FIELD_LABEL = {'m31': '2³¹ − 1', 'babybear': 'BabyBear', 'koalabear': 'KoalaBear'}
# family prefix -> label, in the order the tables print the families.
FAMILIES = (('katsura', 'Katsura'), ('eco', 'Eco'), ('gen-chandrasekhar-h', 'Chandrasekhar-H'),
            ('mq-full', 'dense MQ'), ('mq-dense', 'planted MQ'))
KIND = {'zeebra-exact': 'exact', 'zeebra-sig': 'sig', 'zeebra-team': 'team'}
GROBX_KEEP = ('solve_ns', 'basis_reduced_v1', 'stopped', 'flaw', 'version', 'revision',
              'exact_reduction', 'threads', 'stats', 'report', 'build', 'guarantee')
# The terms of a call. Zeebra's are the signature route's clocks; grobx's are its report's round
# clocks under `m33-grobx-attribution.md` §2's mapping, which `m38-stage-attribution.md` used.
TERMS = ('bookkeeping', 'symbolic', 'setup', 'passes', 'settle', 'interreduction', 'other')
LABEL = {'bookkeeping': 'bookkeeping', 'symbolic': 'symbolic preprocessing',
         'setup': 'elimination: setup', 'passes': 'elimination: the passes',
         'settle': 'elimination: settle, with normalisation', 'interreduction': 'final interreduction',
         'other': 'other'}
GROBX_TERM = {'bookkeeping': ('select', 'update', 'record'), 'symbolic': ('symbolic', 'encode'),
              'setup': (), 'passes': ('reduce', 'backsub'), 'settle': ('decode',)}
INTER_CLOCKS = ('symbolic', 'encode', 'reduce', 'decode')
ROUND_CLOCKS = ('select', 'symbolic', 'encode', 'reduce', 'backsub', 'record', 'decode', 'update')
REMAINDER = ('selection_ns', 'pairs_ns', 'criteria_ns', 'extraction_ns', 'update_ns', 'other_ns')
WORK_TOLERANCE = 0.01
PURSUE = 0.10
SEED = '1970'


def family(row):
    return next(label for prefix, label in FAMILIES if row.startswith(prefix + '-'))


def owner(term, fam, workers):
    """The open issue that owns a term, or `none` (looked up 2026-12-24)."""
    team = workers > 1
    if term == 'passes':
        dense = fam in ('dense MQ', 'planted MQ')
        one = '#1972 (dense batches)' if dense else 'none (#1974 closed: rejected)'
        return f'{one}; #1973 (1 to 8 workers)' if team else one
    if term == 'setup':
        return '#1958' if team else 'none (#1958 puts setup on the team, above one worker)'
    if term == 'symbolic':
        return '#1960' if team else 'none (#1960 is the 8-worker stall)'
    if term == 'bookkeeping':
        return '#1959' if team else 'none (#1959 is the one-thread floor above one worker)'
    if term == 'interreduction':
        return 'none (#1949 is the small-prime lane, not 31 bits)'
    return 'none'


def kind(arm):
    return 'grobx' if arm.startswith('grobx-exact') else KIND[arm]


def record_of(source, cell, stdout, **extra):
    """One attempt's record from its cell (`instance`, `arm`, `workers`, `rep`) and its stdout."""
    try:
        reply = json.loads(stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        reply = {}
    field, row = cell['instance'].split('/')
    record = dict(source=source, field=field, row=row, arm=cell['arm'], kind=kind(cell['arm']),
                  workers=cell['workers'], rep=cell['rep'], flagged=False, reasons=[], **extra)
    if record['kind'] == 'grobx':
        record.update(ns=reply.get('solve_ns'), digest=reply.get('basis_reduced_v1'),
                      complete=(reply.get('basis_reduced_v1') is not None
                                and not reply.get('stopped') and not reply.get('flaw')
                                and reply.get('solve_ns') is not None),
                      reply={k: reply.get(k) for k in GROBX_KEEP})
    else:
        record.update(ns=reply.get('call_ns'), digest=reply.get('basis_sha256'),
                      complete=reply.get('status') == 'complete' and reply.get('call_ns') is not None,
                      reply=reply)
    return record


def write_records(records, out):
    with gzip.GzipFile(out, 'wb', mtime=0) as raw:
        for r in records:
            raw.write((json.dumps(r, sort_keys=True) + '\n').encode())


def extract(job_dirs, out):
    records = []
    for job_dir in map(pathlib.Path, job_dirs):
        journal = job_dir / 'journal'
        for text in (journal / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            meta = line['metadata']
            blob = journal / 'blobs' / f"{line['stdout']}.gz"
            stdout = gzip.open(blob, 'rt', errors='replace').read() if blob.exists() else ''
            verdict = (meta.get('contamination') or {}).get('verdict') or {}
            record = record_of(job_dir.name, line['cell'], stdout,
                               process_wall_ns=meta.get('process_wall_ns'), exit=meta.get('exit'),
                               stop=meta.get('stop'),
                               median_khz=(meta.get('freq') or {}).get('median_khz'))
            record.update(flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons', []))
            records.append(record)
    write_records(records, out)
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


# ------------------------------------------------------------------------------------------------
# One attempt as terms.
# ------------------------------------------------------------------------------------------------

def zeebra_terms(reply):
    """A `sig --stages` reply as seconds by term, with its counts."""
    c = reply['counters']
    out = {'bookkeeping': c['bookkeeping_ns'], 'symbolic': c['symbolic_ns'],
           'setup': c['elimination_setup_ns'], 'settle': c['elimination_settle_ns'],
           'interreduction': c['interreduction_ns']}
    out['passes'] = c['elimination_ns'] - out['setup'] - out['settle']
    out['other'] = reply['call_ns'] - sum(
        c[f'{k}_ns'] for k in ('bookkeeping', 'symbolic', 'elimination', 'interreduction'))
    out = {k: v / 1e9 for k, v in out.items()}
    out.update(call=reply['call_ns'] / 1e9, elimination=c['elimination_ns'] / 1e9,
               products=c['coefficient_products'], inter_products=c['interreduction_products'],
               targets=c['targets'], zero_rows=c['zero_rows'], band_rows=reply.get('band_rows', 0),
               batches=reply.get('batches'), lane_batches=reply.get('lane_batches'),
               entries=c['matrix_entries'])
    return out


def grobx_terms(reply):
    """A grobx reply as the same terms, from its round report."""
    report = parse_report(reply['report'])
    rounds = [r for run in report['runs'] for r in run['rounds']]
    inter = report['runs'][-1]['inter']
    out = {term: sum(r[c] for r in rounds for c in clocks) for term, clocks in GROBX_TERM.items()}
    out['interreduction'] = sum(inter.get(c, 0) for c in INTER_CLOCKS)
    text = sum(e['fields'].get('time', 0) for run in report['runs'] for e in run['events']
               if e['kind'] == 'text')
    call = reply['solve_ns'] / 1e9
    out['other'] = call - sum(out.values())
    charges = report['totals']['subtracted_entry_charges']
    out.update({f'clock_{c}': sum(r[c] for r in rounds) for c in ROUND_CLOCKS})
    out.update(call=call, text=text, products=charges,
               inter_products=report['totals']['interreduction_subtracted_entry_charges'],
               inter_reduce=inter.get('reduce', 0),
               echelon_products=report['totals']['input_echelon_subtracted_entry_charges'],
               targets=sum(r['given'] for r in rounds), zero_rows=report['totals']['zero_reductions'],
               band_products=sum(r['subtracted'] for r in rounds if r['bands']),
               band_rounds=sum(1 for r in rounds if r['bands']), batches=len(rounds),
               entries=report['totals']['input_matrix_entries_sum'],
               route='→'.join(str(run['config'].get('engine')) for run in report['runs']))
    return out


def by_degree(reply, grobx_reply):
    """{degree: (Zeebra batches' counts and elimination seconds, grobx rounds' the same)}."""
    out = collections.defaultdict(lambda: [collections.Counter(), collections.Counter()])
    for b in reply.get('signature_batches', []):
        z = out[b['degree']][0]
        z.update(batches=1, cells=b['rows'] * b['columns'], entries=b['matrix_entries'],
                 seconds=b['elimination_ns'] / 1e9)
    for run in parse_report(grobx_reply['report'])['runs']:
        for r in run['rounds']:
            g = out[r['degree']][1]
            g.update(batches=1, band=int(r['bands']), cells=r['rows'] * r['columns'],
                     entries=r['entries'], seconds=r['reduce'] + r['backsub'], charges=r['subtracted'])
    return dict(out)


# ------------------------------------------------------------------------------------------------
# Cells.
# ------------------------------------------------------------------------------------------------

def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def median_terms(each):
    """Per-key median over attempts' term dictionaries; a count that varies keeps its median."""
    out = {k: med([t[k] for t in each]) for k in each[0] if k != 'route'}
    if 'route' in each[0]:
        out['route'] = '/'.join(sorted({t['route'] for t in each}))
    out['n'] = len(each)
    out['products_vary'] = len({t['products'] for t in each}) > 1
    return out


class Records:
    def __init__(self, records):
        self.all = list(records)
        self.ok = collections.defaultdict(list)
        self.dropped = collections.Counter()
        for r in self.all:
            if r['flagged']:
                self.dropped['flagged'] += 1
            elif not r['complete']:
                self.dropped['incomplete'] += 1
            else:
                self.ok[(r['field'], r['row'], r['workers'], r['kind'])].append(r)
        cells = {(r['field'], r['row']) for r in self.all}
        rows = list(dict.fromkeys(r['row'] for r in self.all))
        order = {label: i for i, (_, label) in enumerate(FAMILIES)}
        rows.sort(key=lambda row: (order[family(row)], int(row.split('-')[-2 if '-s' in row else -1])))
        self.cells = [(f, row) for f in FIELD_ORDER for row in rows if (f, row) in cells]
        self.workers = sorted({r['workers'] for r in self.all})

    def of(self, field, row, workers, kind_):
        return self.ok.get((field, row, workers, kind_), [])

    def seconds(self, field, row, workers, kind_):
        return med([r['ns'] / 1e9 for r in self.of(field, row, workers, kind_)])

    def zeebra(self, field, row, workers, kind_='sig'):
        recs = [r for r in self.of(field, row, workers, kind_) if r['reply'].get('counters')]
        return median_terms([zeebra_terms(r['reply']) for r in recs]) if recs else None

    def grobx(self, field, row, workers):
        recs = [r for r in self.of(field, row, workers, 'grobx') if r['reply'].get('report')]
        return median_terms([grobx_terms(r['reply']) for r in recs]) if recs else None

    def ratio(self, field, row, workers, num, den):
        a = {r['rep']: r['ns'] for r in self.of(field, row, workers, num)}
        b = {r['rep']: r['ns'] for r in self.of(field, row, workers, den)}
        if not (a and b):
            return None
        seed = f'{SEED}/{row}@{field}/{workers}/{num}/{den}'
        if len(a) >= 3 and set(a) == set(b):
            return bench_stats.paired_ratio(bench_stats.paired_ratios(a, b), seed=seed)
        return bench_stats.independent_ratio(list(a.values()), list(b.values()), seed=seed)

    def digests(self, field, row):
        return {r['digest'] for (f, w, _, _), recs in self.ok.items() if (f, w) == (field, row)
                for r in recs}


def name(field, row):
    return f'`{row}@{field}`'


def show(x, digits=3):
    return '–' if x is None else f'{x:.{digits}f}'


def pct(x, digits=1):
    return '–' if x is None else f'{100 * x:.{digits}f}%'


def millions(x):
    return '–' if x is None else f'{x / 1e6:,.1f}'


def work_verdict(z, g):
    """(products ÷ charges, whether the work is equal) for one cell's terms."""
    if not (z and g and g['products']):
        return None, None
    ratio = z['products'] / g['products']
    return ratio, abs(ratio - 1) <= WORK_TOLERANCE


def gap_shares(z, g):
    """{term: (Zeebra − grobx seconds, its share of the gap or None when Zeebra is not behind)}."""
    gap = z['call'] - g['call']
    return {t: (z[t] - g[t], (z[t] - g[t]) / gap if gap > 0 else None) for t in TERMS}


# ------------------------------------------------------------------------------------------------
# Tables.
# ------------------------------------------------------------------------------------------------

def header(R, out):
    sources = collections.Counter(r['source'] for r in R.all)
    out += ['# The 31-bit gap to grobx by stage and per product (#1970)', '',
            'Generated by `tables.py tables records.jsonl.gz`; do not edit by hand.', '']
    if set(sources) == {'laptop'}:
        loads = [r['load1'] for r in R.all if r.get('load1') is not None]
        out += ['**Development figures.** Every attempt ran by direct invocation (`run.py`) on a '
                'shared, unpinned laptop' + (f' at a one-minute load of {min(loads):.1f}–{max(loads):.1f}'
                                             if loads else '') +
                '; no figure here is a pinned read, and none transfers to the bench host.', '']
    out += ['Sources: ' + ', '.join(f'`{s}` ({n} attempts)' for s, n in sorted(sources.items()))
            + '. Dropped: ' + (', '.join(f'{v} {k}' for k, v in sorted(R.dropped.items())) or 'none')
            + '.', '']
    versions = sorted({f"{r['reply'].get('version')} `{str(r['reply'].get('revision'))[:8]}`"
                       for r in R.all if r['kind'] == 'grobx' and r['reply'].get('version')})
    out += [f"grobx: {', '.join(versions) or '–'}, `exact_reduction`. A sample is a complete, "
            'unflagged attempt; a figure is the median over a cell\'s samples.', '']


def digest_table(R, out):
    out += ['## 0. Digests', '',
            'One `reduced-basis-v1` digest per row across every arm, engine and worker count, as '
            'the comparison protocol requires. A row with no sample of one engine is not compared.', '',
            '| Row | Samples: dispatcher / staged / team / grobx | Digests | Agree |', '|---|---|--:|---|']
    bad, compared = 0, 0
    for field, row in R.cells:
        digests = R.digests(field, row)
        counts = [sum(len(R.of(field, row, w, k)) for w in R.workers)
                  for k in ('exact', 'sig', 'team', 'grobx')]
        both = counts[0] and counts[1] and counts[3]
        compared += bool(both)
        bad += bool(both) and len(digests) != 1
        verdict = 'not compared' if not both else 'yes' if len(digests) == 1 else '**NO**'
        out.append(f"| {name(field, row)} | {' / '.join(map(str, counts))} | {len(digests)} | {verdict} |")
    out += ['', f'**{compared - bad} of {compared} compared rows agree'
            + (f'; {len(R.cells) - compared} not compared' if compared < len(R.cells) else '') + '.**', '']
    lost = collections.Counter()
    for r in R.all:
        if not r['complete']:
            reason = r.get('stop') or r['reply'].get('error') or r['reply'].get('stopped') or 'no reply'
            lost[(r['field'], r['row'], r['arm'], r['workers'], str(reason))] += 1
    if lost:
        out += ['Attempts without a result:', '', '| Row | Arm | Workers | Attempts | Why |',
                '|---|---|--:|--:|---|']
        out += [f'| {name(f, row)} | `{arm}` | {w} | {n} | {why} |'
                for (f, row, arm, w, why), n in lost.items()]
        out.append('')
    return bad


def work_table(R, out):
    out += ['## 1. Equal work, checked first', '',
            'Zeebra\'s batch products (`counters.coefficient_products`, the staged arm) against '
            'grobx\'s subtraction charges over its rounds. A charge counts a pivot row\'s whole '
            'length, lead included, so it runs one per pivot application above a product count: '
            '0.1–0.4% at M38 (`m38-stage-attribution.md` §5). The rule is the issue\'s: within '
            f'{WORK_TOLERANCE:.0%} at one worker, or the row is a **work difference**. Final '
            'interreduction is counted apart.', '',
            '| Row | Workers | Zeebra targets / zero rows | grobx given / zero | Zeebra products (M) | '
            'grobx charges (M) | Products ÷ charges | Work | Interreduction: Zeebra products (M) | '
            'grobx charges (M) | ÷ |', '|---|--:|---|---|--:|--:|--:|---|--:|--:|--:|']
    verdicts = {}
    for field, row in R.cells:
        for w in R.workers:
            z, g = R.zeebra(field, row, w), R.grobx(field, row, w)
            ratio, equal = work_verdict(z, g)
            if ratio is None:
                continue
            if w == R.workers[0]:
                verdicts[(field, row)] = equal
            mark = '¹' if z['products_vary'] or g['products_vary'] else ''
            inter = z['inter_products'] / g['inter_products'] if g['inter_products'] else None
            out.append(f"| {name(field, row)} | {w} | {z['targets']:,.0f} / {z['zero_rows']:,.0f} | "
                       f"{g['targets']:,.0f} / {g['zero_rows']:,.0f} | {millions(z['products'])}{mark} | "
                       f"{millions(g['products'])} | {ratio:.3f} | "
                       f"{'equal' if equal else '**work difference**'} | "
                       f"{millions(z['inter_products'])} | {millions(g['inter_products'])} | "
                       f"{show(inter)} |")
    out += ['', '¹ The count differs between repetitions (above one worker the cascade discards '
            'and redoes products); the median is shown.', '']
    different = [name(f, r) for (f, r), ok in verdicts.items() if not ok]
    out += [f"**Work differences at one worker: {', '.join(different) or 'none'}.**", '']
    return verdicts


def call_table(R, out):
    out += ['## 2. The call', '',
            'The scored dispatcher (`zeebra-exact`, `--engine adaptive`) against grobx\'s exact arm '
            'at the same count. "Staged ÷ dispatcher" is `zeebra-sig` (`--engine sig --stages`) over '
            'the dispatcher, paired: the stage clocks stand for the scored arm only where the '
            'dispatcher\'s route is the signature engine and this is near 1.', '',
            '| Row | Workers | Zeebra (s) | grobx (s) | Zeebra ÷ grobx | 95% | n | Route, team | '
            'Staged ÷ dispatcher |', '|---|--:|--:|--:|--:|---|---|---|--:|']
    for field, row in R.cells:
        for w in R.workers:
            ci = R.ratio(field, row, w, 'exact', 'grobx')
            if ci is None:
                continue
            z = R.of(field, row, w, 'exact')
            routes = '/'.join(sorted({f"{r['reply'].get('route')}, {r['reply'].get('team')}" for r in z}))
            staged = R.ratio(field, row, w, 'sig', 'exact')
            out.append(f"| {name(field, row)} | {w} | {show(R.seconds(field, row, w, 'exact'))} | "
                       f"{show(R.seconds(field, row, w, 'grobx'))} | {ci.median:.3f} | "
                       f"{ci.lo:.3f}–{ci.hi:.3f} | {ci.n}/{ci.n_ref} | {routes} | "
                       f"{show(staged.median if staged else None)} |")
    out.append('')


def stage_tables(R, out):
    out += ['## 3. Terms of the call on both sides', '',
            'Zeebra: the staged arm\'s clocks (`counters`). "Setup" is `elimination_setup_ns` (a '
            'batch\'s rows, pivot map and lane block), "settle" is `elimination_settle_ns` (outcomes '
            'settled in signature order: each surviving row is made monic there, so pivot '
            'normalisation has no clock of its own and this term bounds it), and "the passes" is '
            'the elimination clock less the two: the kernels with their lane conversions. grobx: '
            'its report under `m33-grobx-attribution.md` §2\'s mapping, which M38 used: bookkeeping '
            '= select + update + record, symbolic = symbolic + encode, the passes = reduce + '
            'backsub, settle = decode, interreduction = its final `inter` matrix; it has no setup '
            'clock (its encode is in symbolic), so "setup" is all excess. "Other" is the call less '
            'the stages. The gap is the staged call less grobx\'s; a share of the gap is shown only '
            'where Zeebra is behind.', '']
    table = {}
    for w in R.workers:
        out += [f'### {w} worker{"s" if w > 1 else ""}', '',
                '| Row | Term | Zeebra (s) | of its call | grobx (s) | of its call | Zeebra − grobx (s) | '
                'Zeebra ÷ grobx | Excess, of Zeebra\'s call | Share of the gap |',
                '|---|---|--:|--:|--:|--:|--:|--:|--:|--:|']
        for field, row in R.cells:
            z, g = R.zeebra(field, row, w), R.grobx(field, row, w)
            if z is None or g is None:
                continue
            table[(field, row, w)] = (z, g)
            shares = gap_shares(z, g)
            for t in TERMS:
                excess, share = shares[t]
                out.append(f"| {name(field, row)} | {LABEL[t]} | {show(z[t])} | {pct(z[t] / z['call'])} | "
                           f"{show(g[t])} | {pct(g[t] / g['call'])} | {excess:+.3f} | "
                           f"{show(z[t] / g[t], 2) if g[t] > 0 else '–'} | {pct(excess / z['call'])} | "
                           f"{pct(share)} |")
            out.append(f"| {name(field, row)} | **call** | {show(z['call'])} | | {show(g['call'])} | | "
                       f"{z['call'] - g['call']:+.3f} | {z['call'] / g['call']:.2f} | "
                       f"{pct((z['call'] - g['call']) / z['call'])} | |")
        out.append('')
    return table


def remainder_table(R, out):
    out += ['### 3b. Zeebra\'s remainder by stage', '',
            '`remainder_stages` of the staged arm (#1907): the call outside symbolic, elimination '
            'and interreduction, as shares of the call. `criteria_ns` is clocked per query under '
            '`--stages` only, which is most of what a staged attempt costs over the dispatcher.', '',
            '| Row | Workers | Remainder | selection | pairs | criteria | extraction | update | other | '
            'pair loop on the team |', '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for field, row in R.cells:
        for w in R.workers:
            recs = [r['reply'] for r in R.of(field, row, w, 'sig') if r['reply'].get('remainder_stages')]
            if not recs:
                continue
            share = lambda key: med([r['remainder_stages'].get(key, 0) / r['call_ns'] for r in recs])
            out.append(f"| {name(field, row)} | {w} | {pct(share('remainder_ns'))} | "
                       + ' | '.join(pct(share(k)) for k in REMAINDER)
                       + f" | {pct(share('pairs_team_ns'))} |")
    out.append('')


def grobx_clock_table(R, table, out):
    out += ['### 3c. grobx\'s round clocks, unmapped', '',
            'The report\'s own clocks summed over its rounds, in seconds, so a term of §3 can be '
            're-mapped: encode sits between its symbolic stage and its reduction, where Zeebra\'s '
            'elimination setup sits, and §3 counts it in symbolic as M33 and M38 did. "Text" is '
            'its basis text, inside §3\'s "other".', '',
            '| Row | Workers | ' + ' | '.join(ROUND_CLOCKS) + ' | inter | text | call | route |',
            '|---|--:|' + '--:|' * (len(ROUND_CLOCKS) + 3) + '---|']
    for (field, row, w), (_, g) in table.items():
        out.append(f"| {name(field, row)} | {w} | " + ' | '.join(show(g[f'clock_{c}']) for c in ROUND_CLOCKS)
                   + f" | {show(g['interreduction'])} | {show(g['text'])} | {show(g['call'])} | {g['route']} |")
    out.append('')


def product_table(R, table, work, out):
    out += ['## 4. Time per product', '',
            'Seconds over the count of §1. Zeebra: the passes and the whole elimination clock per '
            'batch product; grobx: reduce + backsub per charge. Interreduction: each engine\'s stage '
            'per interreduction product or charge. A row §1 marks a work difference is marked ² '
            'here: its per-product ratio compares different work.', '',
            '**Not in today\'s reply:** the time and the products of the sparse arm, the dense arm '
            'and the band separately. M38 read them with `research-lane-census`, which left the '
            'tree in #1884 (`6f22e1e7` is the last commit that carried it). What the reply does '
            'carry is `band_rows`, the target rows swept in a band, shown as a share of the '
            'targets; grobx\'s report says which rounds ran in bands, shown as a share of its '
            'charges. §4b splits elimination by degree instead.', '',
            '| Row | Workers | Zeebra passes, ns/product | Zeebra elimination, ns/product | '
            'grobx reduce + backsub, ns/charge | Passes ÷ grobx | Zeebra G products/s | grobx G charges/s | '
            'Zeebra target rows in a band | Zeebra batches in the lane | grobx charges in band rounds | '
            'Interreduction: Zeebra ns/product | grobx ns/charge |',
            '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for (field, row, w), (z, g) in table.items():
        zp, ze = z['passes'] / z['products'] * 1e9, z['elimination'] / z['products'] * 1e9
        gp = g['passes'] / g['products'] * 1e9
        mark = '' if work.get((field, row), True) else '²'
        lane = f"{z['lane_batches']:.0f} of {z['batches']:.0f}" if z['batches'] else '–'
        out.append(f"| {name(field, row)} | {w} | {zp:.2f} | {ze:.2f} | {gp:.2f} | {zp / gp:.2f}{mark} | "
                   f"{z['products'] / z['elimination'] / 1e9:.2f} | {g['products'] / g['passes'] / 1e9:.2f} | "
                   f"{pct(z['band_rows'] / z['targets'] if z['targets'] else None)} | {lane} | "
                   f"{pct(g['band_products'] / g['products'] if g['products'] else None)} | "
                   f"{show(z['interreduction'] / z['inter_products'] * 1e9 if z['inter_products'] else None, 2)} | "
                   f"{show(g['interreduction'] / g['inter_products'] * 1e9 if g['inter_products'] else None, 2)} |")
    out.append('')


def degree_table(R, out):
    w = R.workers[0]
    out += [f'### 4b. Elimination by degree, {w} worker', '',
            'One repetition of each engine: the sample whose call is its cell\'s median. Zeebra: its batches\' '
            '`elimination_ns` (setup and settle included) and density, entries over rows × columns. '
            'grobx: its rounds\' reduce + backsub, their charges, and how many ran in bands. Where '
            '§1 finds the work equal, grobx\'s charges at a degree are the products both spent '
            'there, which the last column prices Zeebra\'s seconds with.', '',
            '| Row | Degree | Zeebra batches | density | elimination (s) | grobx rounds (in bands) | '
            'density | reduce + backsub (s) | charges (M) | Zeebra ÷ grobx | Zeebra ns per grobx charge | '
            'grobx ns/charge |', '|---|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|']
    for field, row in R.cells:
        zs = [r for r in R.of(field, row, w, 'sig') if r['reply'].get('signature_batches')]
        gs = [r for r in R.of(field, row, w, 'grobx') if r['reply'].get('report')]
        if not (zs and gs):
            continue
        middle = lambda rs: sorted(rs, key=lambda r: r['ns'])[(len(rs) - 1) // 2]
        for degree, (z, g) in sorted(by_degree(middle(zs)['reply'], middle(gs)['reply']).items()):
            if max(z['seconds'], g['seconds']) < 0.0005:
                continue
            density = lambda c: pct(c['entries'] / c['cells']) if c['cells'] else '–'
            per = lambda s: show(s / g['charges'] * 1e9, 2) if g['charges'] else '–'
            out.append(f"| {name(field, row)} | {degree} | {z['batches']} | {density(z)} | "
                       f"{z['seconds']:.3f} | {g['batches']} ({g['band']}) | {density(g)} | "
                       f"{g['seconds']:.3f} | {millions(g['charges'])} | "
                       f"{show(z['seconds'] / g['seconds'], 2) if g['seconds'] > 0 else '–'} | "
                       f"{per(z['seconds'])} | {per(g['seconds'])} |")
    out.append('')


def team_table(R, out):
    rows = []
    for field, row in R.cells:
        for w in R.workers:
            recs = [r['reply'] for r in R.of(field, row, w, 'team') if r['reply'].get('team_idle')]
            if not recs:
                continue
            accounts = [bench_team.account(r) for r in recs]
            stages = collections.defaultdict(lambda: collections.defaultdict(list))
            for a in accounts:
                for s in a['stages']:
                    for k in ('wall_ns', 'seats_ns', 'busy_ns', 'waiting_ns', 'empty_ns'):
                        stages[s['stage']][k].append(s[k])
            call = med([r['call_ns'] for r in recs])
            cpu = med([a['cpu_ratio'] for a in accounts])
            for stage, v in stages.items():
                m = {k: med(x) for k, x in v.items()}
                if m['wall_ns'] < 0.005 * call:
                    continue
                rows.append(f"| {name(field, row)} | {w} | {stage} | {m['wall_ns'] / 1e9:.3f} | "
                            f"{pct(m['wall_ns'] / call)} | {m['busy_ns'] / 1e9:.3f} | "
                            f"{m['waiting_ns'] / 1e9:.3f} | {m['empty_ns'] / 1e9:.3f} | "
                            f"{pct(m['busy_ns'] / m['seats_ns'] if m['seats_ns'] else None)} | "
                            f"{m['busy_ns'] / m['wall_ns']:.2f} | {show(cpu, 2)} |")
    out += ['## 5. Thread-seconds by stage above one worker', '',
            '`zeebra-team` (`--engine sig --stages --team-idle`, the `research-team-idle` build, '
            '#1953), read with `tools/bench_team.py`: a stage\'s wall, and its seats (team size × '
            'wall) as busy, waiting and empty thread-seconds. "Threads busy" is busy over wall. A '
            'stage under 0.5% of the call is left out. Busy is wall-clock on a seat, so on an '
            'unreserved machine a descheduled seat reads as busy; the last column is busy plus '
            'spinning over the process\'s CPU time, which is 1 when the two agree.', '',
            '| Row | Workers | Stage | Wall (s) | of the call | Busy (thread-s) | Waiting | Empty | '
            'Busy, of the seats | Threads busy | Counted ÷ process CPU |',
            '|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|']
    out += rows or ['| – | | | | | | | | | | |']
    out.append('')


def ranking(R, table, work, out):
    out += ['## 6. The ranking by family', '',
            f'Each term\'s share of the gap (§3), mean over the family\'s rows where Zeebra is '
            f'behind, largest first; per-row shares in parentheses, in the row order of §3. A term '
            f'under {PURSUE:.0%} of the gap on every row of the family is recorded and not pursued. '
            'The owner is the open issue that owns the term, or none. A family with a work '
            'difference at one worker is marked ²: its gap is partly work.', '',
            '| Family | Field | Workers | Zeebra ÷ grobx, staged | Rank | Term | Share of the gap | '
            'Excess, of Zeebra\'s call | Pursued | Owner |', '|---|---|--:|---|--:|---|---|--:|---|---|']
    leaders = []
    for _, fam in FAMILIES:
        for field in FIELD_ORDER:
            for w in R.workers:
                cells = [(row, table[(f, row, w)]) for f, row in R.cells
                         if f == field and family(row) == fam and (f, row, w) in table]
                if not cells:
                    continue
                mark = '' if all(work.get((field, row), True) for row, _ in cells) else '²'
                ratios = ', '.join(f"{z['call'] / g['call']:.2f}" for _, (z, g) in cells)
                behind = [(row, z, g) for row, (z, g) in cells if z['call'] > g['call']]
                if not behind:
                    out.append(f'| {fam}{mark} | {FIELD_LABEL[field]} | {w} | {ratios} | – | '
                               'Zeebra is not behind | – | – | – | – |')
                    continue
                ranked = []
                for t in TERMS:
                    shares = [gap_shares(z, g)[t][1] for _, z, g in behind]
                    excess = statistics.mean((z[t] - g[t]) / z['call'] for _, z, g in behind)
                    ranked.append((statistics.mean(shares), t, shares, excess))
                ranked.sort(reverse=True)
                leaders.append((fam, field, w, ranked[0][1], ranked[0][0]))
                for k, (mean, t, shares, excess) in enumerate(ranked, 1):
                    pursued = 'yes' if max(shares) >= PURSUE else 'no: recorded'
                    out.append(f"| {fam}{mark} | {FIELD_LABEL[field]} | {w} | {ratios} | {k} | {LABEL[t]} | "
                               f"{pct(mean)} ({', '.join(pct(s, 0) for s in shares)}) | {pct(excess)} | "
                               f"{pursued} | {owner(t, fam, w) if max(shares) >= PURSUE else '–'} |")
    out += ['', '### The leading term', '',
            '| Family | ' + ' | '.join(f'{FIELD_LABEL[f]}, {w} worker{"s" if w > 1 else ""}'
                                        for f in FIELD_ORDER for w in R.workers
                                        if any(l[1] == f for l in leaders)) + ' |',
            '|---|' + '---|' * sum(1 for f in FIELD_ORDER for w in R.workers
                                   if any(l[1] == f for l in leaders))]
    for _, fam in FAMILIES:
        cells = []
        for f in FIELD_ORDER:
            if not any(l[1] == f for l in leaders):
                continue
            for w in R.workers:
                hit = [l for l in leaders if l[:3] == (fam, f, w)]
                cells.append(f'{LABEL[hit[0][3]]}, {pct(hit[0][4], 0)}' if hit else '–')
        if any(c != '–' for c in cells):
            out.append(f'| {fam} | ' + ' | '.join(cells) + ' |')
    out.append('')


def tables(path):
    R = Records(iter_jsonl(path))
    out = []
    header(R, out)
    bad = digest_table(R, out)
    work = work_table(R, out)
    call_table(R, out)
    table = stage_tables(R, out)
    remainder_table(R, out)
    grobx_clock_table(R, table, out)
    product_table(R, table, work, out)
    degree_table(R, out)
    team_table(R, out)
    ranking(R, table, work, out)
    print('\n'.join(out))
    return 1 if bad else 0


# ------------------------------------------------------------------------------------------------
# Self-test: synthetic replies through every table.
# ------------------------------------------------------------------------------------------------

def _zeebra_reply(scale, products, digest='d1', workers=1):
    ns = lambda s: int(s * scale * 1e9)
    counters = dict(bookkeeping_ns=ns(1), symbolic_ns=ns(2), elimination_ns=ns(6),
                    elimination_setup_ns=ns(0.5), elimination_settle_ns=ns(0.5), interreduction_ns=ns(1),
                    coefficient_products=products, interreduction_products=500, targets=40, zero_rows=10,
                    matrix_entries=900)
    batch = dict(degree=3, rows=10, columns=20, matrix_entries=100, elimination_ns=ns(6))
    return dict(status='complete', call_ns=ns(10.5), basis_sha256=digest, route='Signature',
                team=workers, counters=counters, band_rows=30, batches=4, lane_batches=3,
                signature_batches=[batch],
                remainder_stages=dict(remainder_ns=ns(1.5), selection_ns=ns(0.2), pairs_ns=ns(0.3),
                                      criteria_ns=ns(0.5), extraction_ns=ns(0.1), update_ns=ns(0.2),
                                      other_ns=ns(0.2), pairs_team_ns=0))


def _grobx_reply(charges, digest='d1'):
    stages = 'select=0.100 symbolic=0.900 encode=0.100 reduce=2.900 backsub=0.100 record=0.200 ' \
             'decode=0.200 update=0.200'
    report = '\n'.join([
        '0.000 call echelon=off', '0.001 read field=p',
        '0.002 run number=1 engine=signature',
        '0.003 inputs generators=2 nonzero=2 terms=6',
        f'4.800 round number=1 degree=3 pairs=4 rows=10 given=8 columns=20 entries=100 pivots=6 '
        f'zero=2 reductions=8 subtracted={charges} added=0 bands=yes {stages}',
        '5.000 inter rows=6 given=6 columns=20 entries=60 subtracted=500 elements=6 symbolic=0.050 '
        'encode=0.050 reduce=0.050 decode=0.050',
        '5.100 ran number=1 rounds=1 reduced=8 zero=2 outcome=basis elements=6',
        '5.200 end result=basis'])
    return dict(solve_ns=5_250_000_000, basis_reduced_v1=digest, stopped=None, flaw=None,
                version='0.0.0', revision='0' * 40, exact_reduction=True, threads=1, report=report,
                input='dropped')


def _records(products, charges, digest='d1'):
    out = []
    for rep in range(3):
        for arm, text in (('zeebra-exact', _zeebra_reply(0.95, products)),
                          ('zeebra-sig', _zeebra_reply(1.0, products)),
                          ('grobx-exact-t1', _grobx_reply(charges, digest))):
            cell = dict(instance='m31/katsura-11', arm=arm, workers=1, rep=rep)
            out.append(record_of('laptop', cell, 'noise\n' + json.dumps(text), load1=1.0))
    return out


def self_test():
    records = _records(1000, 1005)
    assert all(r['complete'] for r in records) and 'input' not in records[2]['reply']
    assert record_of('laptop', dict(instance='m31/eco-12', arm='zeebra-sig', workers=8, rep=0),
                     'not json')['complete'] is False
    R = Records(records)
    z, g = R.zeebra('m31', 'katsura-11', 1), R.grobx('m31', 'katsura-11', 1)
    assert abs(z['passes'] - 5.0) < 1e-9 and abs(z['other'] - 0.5) < 1e-9
    assert abs(g['bookkeeping'] - 0.5) < 1e-9 and abs(g['symbolic'] - 1.0) < 1e-9
    assert abs(g['passes'] - 3.0) < 1e-9 and abs(g['interreduction'] - 0.2) < 1e-9
    assert g['band_products'] == g['products'] == 1005 and g['route'] == 'signature'
    assert work_verdict(z, g) == (1000 / 1005, True)
    assert work_verdict(dict(z, products=1100), g)[1] is False
    shares = gap_shares(z, g)
    assert abs(sum(s for _, s in shares.values()) - 1) < 1e-9
    assert abs(shares['passes'][1] - 2.0 / 5.25) < 1e-9
    assert gap_shares(dict(z, call=1.0), g)['passes'][1] is None
    assert owner('passes', 'dense MQ', 1).startswith('#1972') and '#1973' in owner('passes', 'Eco', 8)
    assert owner('settle', 'Eco', 1) == 'none' and owner('setup', 'Katsura', 8) == '#1958'
    with tempfile.TemporaryDirectory() as tmp:
        path = pathlib.Path(tmp) / 'records.jsonl.gz'
        for digest, code in (('d1', 0), ('d2', 1)):
            write_records(_records(1000, 1100, digest), path)
            saved, sys.stdout = sys.stdout, open(pathlib.Path(tmp) / 'tables.md', 'w')
            try:
                rc = tables(path)
            finally:
                sys.stdout.close()
                sys.stdout = saved
            text = (pathlib.Path(tmp) / 'tables.md').read_text()
            assert rc == code and '**work difference**' in text and 'Development figures' in text
            assert ('**NO**' in text) == bool(code)
        # A bench-job journal: one exit record whose stdout is a blob.
        job = pathlib.Path(tmp) / 'job0'
        (job / 'journal' / 'blobs').mkdir(parents=True)
        with gzip.open(job / 'journal' / 'blobs' / 'abc.gz', 'wt') as f:
            f.write(json.dumps(_grobx_reply(1005)))
        line = dict(kind='exit', cell=dict(instance='babybear/eco-12', arm='grobx-exact-t8', workers=8, rep=1),
                    stdout='abc', metadata=dict(exit=0, process_wall_ns=7, contamination=dict(
                        verdict=dict(contaminated=True, reasons=['rest load >= 2']))))
        (job / 'journal' / 'journal.jsonl').write_text(json.dumps(dict(kind='header')) + '\n'
                                                       + json.dumps(line) + '\n')
        extract([job], path)
        (only,) = iter_jsonl(path)
        assert only['source'] == 'job0' and only['flagged'] and only['kind'] == 'grobx'
        assert only['workers'] == 8 and only['ns'] == 5_250_000_000 and only['complete']
    print('tables.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.command == 'extract':
        return extract(a.job_dirs, a.out)
    return tables(a.records)


if __name__ == '__main__':
    sys.exit(main())
