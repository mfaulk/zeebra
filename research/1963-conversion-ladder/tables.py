#!/usr/bin/env python3
"""Records and tables of the conversion ladder (#1963).

    tables.py extract JOB_DIR... --out records.jsonl.gz    one line per attempt, from bench-job journals
    tables.py tables records.jsonl.gz                      the tables in tables.md
    tables.py --self-test

A record is one attempt: where it ran (`source`: the manifest's job name), its cell (instance,
arm, workers, repetition), whether it completed, its lex digest, its conversion clock and its
peak RSS. `kind` is `lex` (Zeebra from the frozen basis, the default conversion), `lex-wiedemann`
and `lex-classical` (a route forced), `point` (the point task from the row, basis in the clock),
`grobx` and `msolve`.

- **The conversion clock.** Zeebra's is the reply's `fglm_ns`, the wall around the conversion
  call; from a frozen basis it is the whole call but for the copy of the generators. grobx's is
  its report's FGLM line (`find` + `change`); msolve's the second `overall(elapsed)` of its
  `-v 2` log. A comparand is given the frozen basis as generators and recomputes a grevlex basis
  from it first: that time is reported beside its conversion and is in neither clock.
- **Stages.** Zeebra's `--stages` reply (`fglm`) has `operator_construction_ns` and
  `dependence_ns`, which with the staircase's enumeration partition the conversion, and three
  clocks that refine `dependence_ns`: `scalar_sequence_ns`, `scalar_reconstruction_ns` and
  `scalar_certificate_ns`. The reply has no clock for a fallback: it names the reason
  (`wiedemann_fallback`) and the route that finished. `walk` here is `dependence_ns` less the
  three scalar clocks, which is the classical walk, a fallback's included; `other` is the
  conversion less construction and dependence.
- **Agreement before any ratio.** Every complete attempt on a row has one lex digest, or the
  row's ratios are withheld.

A sample is a complete, unflagged attempt, and a cell's figure the median over its samples. A
ratio is the median of per-repetition ratios with a paired bootstrap (`tools/bench_stats.py`).
"""
import argparse
import collections
import gzip
import hashlib
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'tools' / 'external'))
sys.path.insert(0, str(HERE))
import bench_stats  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import point_pipeline  # noqa: E402
from research_records import iter_jsonl  # noqa: E402,F401

import manifest as plan  # noqa: E402

KINDS = {'zeebra-lex': 'lex', 'zeebra-lex-wiedemann': 'lex-wiedemann',
         'zeebra-lex-classical': 'lex-classical', 'zeebra-point': 'point', 'msolve-lex': 'msolve'}
GROBX_KEEP = ('solve_ns', 'basis_reduced_v1', 'stopped', 'flaw', 'version', 'revision',
              'exact_reduction', 'threads', 'stats', 'report', 'build', 'guarantee',
              'call_peak_rss_bytes', 'kernel_peak_rss_bytes', 'basis_bytes', 'lex_route')
# The scalar clocks that refine `dependence_ns` in the reply's `fglm` object.
SCALAR = ('scalar_sequence_ns', 'scalar_reconstruction_ns', 'scalar_certificate_ns')
GIB = 1 << 30
SEED = '1963'


def kind(arm):
    return 'grobx' if arm.startswith('grobx-lex') else KINDS[arm]


def ring_of(frozen_path):
    """The ring a frozen record's lex bases are digested in."""
    record = json.loads(pathlib.Path(frozen_path).read_text())[0]
    return dict(variables=record['variables'], field=record['field'])


def cell_key(record):
    return tuple(record[k] for k in ('source', 'instance', 'arm', 'workers', 'rep'))


def last_json(text):
    try:
        return json.loads(text.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {}


def msolve_digest(stdout, ring):
    """`reduced-basis-v1` of the lex basis `msolve -x 2` printed, or None when it printed none."""
    body = '\n'.join(line for line in stdout.splitlines() if not line.startswith('#'))
    if '[' not in body:
        return None
    p = int(ring['field']['characteristic'])
    try:
        basis = point_pipeline.parse_lex_basis(body[body.index('['):], ring['variables'], p)
    except (ValueError, KeyError):
        return None
    basis = [b for b in basis if b]
    if not basis:
        return None
    return public.basis_digest(dict(ring, order='lex'), basis)


def record_of(source, cell, stdout, stderr, ring, lineage, **extra):
    """One attempt's record from its cell, its output and the instance's ring and lineage."""
    record = dict(source=source, instance=cell['instance'], arm=cell['arm'], kind=kind(cell['arm']),
                  workers=cell['workers'], rep=cell['rep'], d=int(lineage['quotient_dimension']),
                  frozen_basis_sha256=lineage['basis_sha256'], flagged=False, reasons=[],
                  comparand_input=lineage.get('comparand_input', 'frozen'),
                  problem=None, basis_ns=None, **extra)
    k = record['kind']
    if k == 'grobx':
        reply = last_json(stdout)
        stages = point_pipeline.grobx_stages(reply.get('report') or '')
        record.update(digest=reply.get('basis_reduced_v1'), conversion_ns=stages.get('conversion'),
                      basis_ns=stages.get('basis'), call_ns=reply.get('solve_ns'),
                      quotient_dimension=stages.get('quotient_dimension'),
                      reply={key: reply.get(key) for key in GROBX_KEEP})
        record['complete'] = (record['digest'] is not None and not reply.get('stopped')
                              and not reply.get('flaw') and record['conversion_ns'] is not None)
        if record['complete'] is False and record['digest'] is not None:
            record['problem'] = 'no FGLM line in the report: grobx did not convert by FGLM'
    elif k == 'msolve':
        stages = point_pipeline.msolve_stages(stderr)
        record.update(digest=msolve_digest(stdout, ring), conversion_ns=stages.get('conversion'),
                      basis_ns=stages.get('basis'), call_ns=None, quotient_dimension=None,
                      reply=dict(stages=stages, stdout_sha256=hashlib.sha256(stdout.encode()).hexdigest(),
                                 stdout_bytes=len(stdout), log_tail=stderr[-2000:]))
        record['complete'] = record['digest'] is not None and record['conversion_ns'] is not None
    else:
        reply = last_json(stdout)
        fglm = reply.get('fglm') or {}
        record.update(digest=reply.get('basis_sha256'), conversion_ns=reply.get('fglm_ns'),
                      call_ns=reply.get('call_ns'), quotient_dimension=fglm.get('quotient_dimension'),
                      reply=reply)
        record['complete'] = reply.get('status') == 'complete' and reply.get('fglm_ns') is not None
        if k == 'point':
            record['basis_ns'] = reply.get('grevlex_ns')
        elif record['complete'] and reply.get('frozen_basis_sha256') != lineage['basis_sha256']:
            # FGLM trusts its input: a frozen record that is not the pinned basis voids the attempt.
            record.update(complete=False, problem='the frozen record is not the pinned basis')
    return record


def write_records(records, out):
    with gzip.GzipFile(out, 'wb', mtime=0) as raw:
        for r in records:
            raw.write((json.dumps(r, sort_keys=True) + '\n').encode())


def extract(job_dirs, out):
    """Records of `bench-job` directories: each exit line of the journal, with the job's own copies
    of the frozen records for the rings."""
    records = []
    bj = plan.bench_job()
    for job_dir in map(pathlib.Path, job_dirs):
        m = json.loads((job_dir / 'manifest.json').read_text())
        by_name = {i['name']: i for i in m['instances']}
        rings = {n: ring_of(bj.input_path(job_dir, i, 'frozen')) for n, i in by_name.items()}
        journal = job_dir / 'journal'

        def blob(digest):
            path = journal / 'blobs' / f'{digest}.gz'
            return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''

        for text in (journal / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            meta, cell = line['metadata'], line['cell']
            verdict = (meta.get('contamination') or {}).get('verdict') or {}
            limits = m['run']['limits']
            record = record_of(m['context']['job'], cell, blob(line.get('stdout')), blob(line.get('stderr')),
                               rings[cell['instance']], by_name[cell['instance']]['lineage'],
                               exit=meta.get('exit'), stop=meta.get('stop'),
                               process_wall_ns=meta.get('process_wall_ns'),
                               peak_rss_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                               load1=None, order=line.get('index'), job=job_dir.name,
                               rss_limit_bytes=limits.get('rss_bytes'), wall_limit_s=limits['wall_seconds'])
            record.update(flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons', []))
            records.append(record)
    write_records(records, out)
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged', file=sys.stderr)


def seconds(ns, digits=2):
    return '–' if ns is None else f'{ns / 1e9:.{digits}f}'


def gib(b):
    return '–' if not b else f'{b / GIB:.2f}'


def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def ratio(a, b, label):
    """`median [lo, hi] (n)` of the per-repetition ratios a ÷ b, or a dash."""
    pairs = bench_stats.paired_ratios(a, b)
    if not pairs:
        return '–'
    ci = bench_stats.paired_ratio(pairs, seed=f'{SEED}/{label}')
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}] ({ci.n})'


class Cells:
    """The records by row, with the samples of each (kind, workers)."""

    def __init__(self, records):
        self.records = list(records)
        self.rows = []
        for r in self.records:
            if r['instance'] not in self.rows:
                self.rows.append(r['instance'])
        order = [plan.name(e['row']) for e in plan.LADDER]
        self.rows.sort(key=lambda i: order.index(i) if i in order else len(order))
        self.samples = collections.defaultdict(list)
        for r in self.records:
            if r['complete'] and not r['flagged']:
                self.samples[r['instance'], r['kind'], r['workers']].append(r)
        self.d = {r['instance']: r['d'] for r in self.records}

    def of(self, row, k, workers):
        return self.samples.get((row, k, workers), [])

    def workers(self, row, kinds):
        return sorted({w for (i, k, w) in self.samples if i == row and k in kinds})

    def by_rep(self, row, k, workers, field='conversion_ns'):
        return {r['rep']: r[field] for r in self.of(row, k, workers) if r[field]}

    def agreed(self, row):
        """The row's one lex digest, or None when its complete attempts hold more than one."""
        digests = {r['digest'] for r in self.records if r['instance'] == row and r['complete']}
        return next(iter(digests)) if len(digests) == 1 else None


def label(row):
    entry = next((e for e in plan.LADDER if plan.name(e['row']) == row), None)
    return f"`{entry['row']}`" if entry else f'`{row}`'


def attempts_table(c):
    out = ['## 1. Attempts', '',
           '| Job | Attempts | Complete | Incomplete | Flagged |', '|---|--:|--:|--:|--:|']
    for source in sorted({r['source'] for r in c.records}):
        rs = [r for r in c.records if r['source'] == source]
        out.append(f"| `{source}` | {len(rs)} | {sum(r['complete'] for r in rs)} | "
                   f"{sum(not r['complete'] for r in rs)} | {sum(r['flagged'] for r in rs)} |")
    bad = [r for r in c.records if not r['complete']]
    if bad:
        out += ['', '| Incomplete attempt | Workers | Repetition | Stop | Why |', '|---|--:|--:|---|---|']
        for r in bad:
            why = r['problem'] or (r['reply'] or {}).get('error') or (r['reply'] or {}).get('stopped') or ''
            out.append(f"| {label(r['instance'])}, `{r['arm']}` | {r['workers']} | {r['rep']} | "
                       f"{r.get('stop') or '–'} | {str(why)[:120]} |")
    return out


def agreement_table(c):
    out = ['## 2. Lex bases, compared before any ratio', '',
           'Every complete attempt of a row, whichever engine, route or worker count, by its '
           '`reduced-basis-v1` lex digest.', '',
           '| D | Row | Lex digest | Zeebra, frozen | Zeebra, forced routes | Zeebra, point task | grobx | msolve | Verdict |',
           '|--:|---|---|--:|--:|--:|--:|--:|---|']
    for row in c.rows:
        rs = [r for r in c.records if r['instance'] == row and r['complete']]
        digests = collections.Counter(r['digest'] for r in rs)

        def count(*kinds):
            n = sum(r['kind'] in kinds for r in rs)
            return str(n) if n else '–'

        digest = c.agreed(row)
        verdict = 'agree' if digest else f'**{len(digests)} digests: ratios withheld**'
        shown = f'`{digest[:16]}…`' if digest else ', '.join(f'`{d[:12]}…` ×{n}' for d, n in digests.items())
        out.append(f"| {c.d[row]:,} | {label(row)} | {shown} | {count('lex')} | "
                   f"{count('lex-wiedemann', 'lex-classical')} | {count('point')} | {count('grobx')} | "
                   f"{count('msolve')} | {verdict} |")
    return out


def stage_split(record):
    """A conversion's six parts in ns: construction, sequence, reconstruction, certificate, walk, other."""
    fglm = record['reply'].get('fglm') or {}
    scalar = [fglm.get(key) or 0 for key in SCALAR]
    construction, dependence = fglm.get('operator_construction_ns') or 0, fglm.get('dependence_ns') or 0
    return [construction, *scalar, dependence - sum(scalar), record['conversion_ns'] - construction - dependence]


def stage_cells(samples):
    """Median seconds of each part over a cell's samples."""
    return [seconds(med(part), 3) for part in zip(*map(stage_split, samples))] or ['–'] * 6


def one(values):
    values = sorted({str(v) for v in values})
    return ', '.join(values) if values else '–'


def conversion_table(c, k, title, lead):
    out = [title, '', lead, '',
           '| D | Row | Members | n | Conversion (s) | Route | Fallback | Construction | Sequence | '
           'Reconstruction | Certificate | Walk | Other | Products | Peak RSS (GiB) |',
           '|--:|---|--:|--:|--:|---|---|--:|--:|--:|--:|--:|--:|--:|--:|']
    for row in c.rows:
        for w in c.workers(row, (k,)):
            s = c.of(row, k, w)
            fglm = [r['reply'].get('fglm') or {} for r in s]
            out.append(f"| {c.d[row]:,} | {label(row)} | {w} | {len(s)} | "
                       f"{seconds(med([r['conversion_ns'] for r in s]), 3)} | {one(f.get('route') for f in fglm)} | "
                       f"{one(f.get('wiedemann_fallback') or 'none' for f in fglm)} | "
                       + ' | '.join(stage_cells(s))
                       + f" | {one(f.get('wiedemann_products') for f in fglm)} | "
                       f"{gib(max(r['peak_rss_bytes'] or 0 for r in s))} |")
    return out


def routes_table(c):
    out = ['## 4. The default beside each forced route', '',
           'Median conversion seconds from the frozen basis; the ratio is forced ÷ default, paired by '
           'repetition. **Not a routing read on a laptop:** the routes rank differently on the bench host.', '',
           '| D | Row | Members | Default (s), route | Wiedemann forced (s), route | ÷ default | '
           'Classical forced (s) | ÷ default |',
           '|--:|---|--:|---|---|---|--:|---|']
    for row in c.rows:
        for w in c.workers(row, ('lex',)):
            cells = []
            for k in ('lex', 'lex-wiedemann', 'lex-classical'):
                s = c.of(row, k, w)
                route = one((r['reply'].get('fglm') or {}).get('route') for r in s)
                cells.append((seconds(med([r['conversion_ns'] for r in s]), 3), route))
            base = c.by_rep(row, 'lex', w)
            agreed = c.agreed(row)
            r1 = ratio(c.by_rep(row, 'lex-wiedemann', w), base, f'{row}/{w}/w') if agreed else 'withheld'
            r2 = ratio(c.by_rep(row, 'lex-classical', w), base, f'{row}/{w}/c') if agreed else 'withheld'
            out.append(f"| {c.d[row]:,} | {label(row)} | {w} | {cells[0][0]}, {cells[0][1]} | "
                       f"{cells[1][0]}, {cells[1][1]} | {r1} | {cells[2][0]} | {r2} |")
    return out


def point_table(c):
    out = ['## 5. The point task beside it', '',
           'The point task from the row itself, basis in the clock. `Conversion ÷ frozen` is its '
           'conversion clock over the frozen-basis conversion at the same count, paired by repetition.', '',
           '| D | Row | Members | n | Call (s) | Basis (s) | Conversion (s) | Search (s) | Point | '
           'Conversion ÷ frozen | Peak RSS (GiB) |',
           '|--:|---|--:|--:|--:|--:|--:|--:|---|---|--:|']
    for row in c.rows:
        for w in c.workers(row, ('point',)):
            s = c.of(row, 'point', w)
            paired = (ratio(c.by_rep(row, 'point', w), c.by_rep(row, 'lex', w), f'{row}/{w}/p')
                      if c.agreed(row) else 'withheld')
            out.append(f"| {c.d[row]:,} | {label(row)} | {w} | {len(s)} | "
                       f"{seconds(med([r['call_ns'] for r in s]))} | {seconds(med([r['basis_ns'] for r in s]))} | "
                       f"{seconds(med([r['conversion_ns'] for r in s]), 3)} | "
                       f"{seconds(med([r['reply'].get('search_ns') for r in s]), 3)} | "
                       f"{one(r['reply'].get('point') for r in s)} | {paired} | "
                       f"{gib(max(r['peak_rss_bytes'] or 0 for r in s))} |")
    return out


def fastest(c, row, k):
    """(workers, median ns) of the count a kind converts fastest at, or None."""
    best = [(med([r['conversion_ns'] for r in c.of(row, k, w)]), w) for w in c.workers(row, (k,))]
    return min(best)[::-1] if best else None


def comparand_table(c):
    out = ['## 6. The comparands', '',
           "A comparand takes generators only. `Given` says which: `frozen`, the frozen basis as its "
           "generators, or `row`, the row's own. `Its grevlex (s)` is what it spends reaching a grevlex "
           "basis from them, outside its conversion clock. `Zeebra ÷ comparand` is the frozen-basis "
           "conversion over the comparand's conversion at the same count, paired by repetition.", '',
           '| D | Row | Comparand | Given | Threads | n | Conversion (s) | Its grevlex (s) | Whole call (s) | '
           'Peak RSS (GiB) | Zeebra ÷ comparand, same count |',
           '|--:|---|---|---|--:|--:|--:|--:|--:|--:|---|']
    for row in c.rows:
        for k in ('grobx', 'msolve'):
            for w in c.workers(row, (k,)):
                s = c.of(row, k, w)
                paired = (ratio(c.by_rep(row, 'lex', w), c.by_rep(row, k, w), f'{row}/{w}/{k}')
                          if c.agreed(row) else 'withheld')
                out.append(f"| {c.d[row]:,} | {label(row)} | {k} | "
                           f"{one(r.get('comparand_input', 'frozen') for r in s)} | {w} | {len(s)} | "
                           f"{seconds(med([r['conversion_ns'] for r in s]), 3)} | "
                           f"{seconds(med([r['basis_ns'] for r in s]), 3)} | "
                           f"{seconds(med([r['call_ns'] for r in s]), 3)} | "
                           f"{gib(max(r['peak_rss_bytes'] or 0 for r in s))} | {paired} |")
    out += ['', '### Fastest count against fastest count', '',
            "Each engine at the count its median conversion is smallest at, of the counts read. Where the "
            "two counts differ the repetitions still pair, since every arm of a repetition ran in one pass.", '',
            '| D | Row | Zeebra at | s | grobx at | s | Zeebra ÷ grobx | Zeebra at 8 ÷ grobx at 8 |',
            '|--:|---|--:|--:|--:|--:|---|---|']
    for row in c.rows:
        z, g = fastest(c, row, 'lex'), fastest(c, row, 'grobx')
        if not (z and g):
            continue
        ok = c.agreed(row)
        both = ratio(c.by_rep(row, 'lex', z[0]), c.by_rep(row, 'grobx', g[0]), f'{row}/fastest') if ok else 'withheld'
        at8 = ratio(c.by_rep(row, 'lex', 8), c.by_rep(row, 'grobx', 8), f'{row}/8/grobx') if ok else 'withheld'
        out.append(f"| {c.d[row]:,} | {label(row)} | {z[0]} | {seconds(z[1], 3)} | {g[0]} | "
                   f"{seconds(g[1], 3)} | {both} | {at8} |")
    return out


def refusal_table(c):
    out = ['## 7. Comparands that do not take a row', '',
           '| D | Row | Comparand | Limit |', '|--:|---|---|---|']
    for row in c.rows:
        entry = next((e for e in plan.LADDER if plan.name(e['row']) == row), None)
        for comparand in ('grobx', 'msolve'):
            taken, why = plan.accepts(entry, comparand) if entry else (True, '')
            if not taken:
                out.append(f"| {c.d[row]:,} | {label(row)} | {comparand} | {why} |")
            elif not c.workers(row, (comparand,)) and comparand == 'msolve':
                out.append(f"| {c.d[row]:,} | {label(row)} | msolve | accepted by 0.12.0's `-x 2`; "
                           "no msolve attempt in these records |")
    return out


def limits_table(c):
    out = ['## 8. Limits in force', '',
           '| Job | Kill wall a cell (s) | RSS ceiling (GiB) | Largest peak RSS (GiB) | Largest one-minute load |',
           '|---|--:|--:|--:|--:|']
    for source in sorted({r['source'] for r in c.records}):
        rs = [r for r in c.records if r['source'] == source]
        loads = [r['load1'] for r in rs if r.get('load1') is not None]
        out.append(f"| `{source}` | {one(r.get('wall_limit_s') for r in rs)} | "
                   f"{one(gib(r.get('rss_limit_bytes')) for r in rs)} | "
                   f"{gib(max(r['peak_rss_bytes'] or 0 for r in rs))} | "
                   f"{max(loads):.1f} |" if loads else f"| `{source}` | | | | – |")
    return out


def tables(records):
    c = Cells(records)
    sections = [
        ['# #1963: the conversion ladder, tables', '',
         'Generated by `tables.py tables`; do not edit. Seconds are medians over a cell\'s complete '
         'attempts and `n` counts them. Peak RSS is the largest over the cell\'s attempts, of the whole '
         'process: for an attempt from a frozen basis it includes reading that basis.'],
        attempts_table(c), agreement_table(c),
        conversion_table(c, 'lex', '## 3. Conversion alone, from the frozen grevlex basis',
                         'The default conversion (`ConversionStrategy::Adaptive`), the team given the '
                         'attempt\'s members. Stage columns are seconds. `Walk` is the dependence stage less '
                         'its three scalar clocks: the classical walk, a fallback\'s included. `Other` is the '
                         'conversion less construction and dependence.'),
        routes_table(c), point_table(c), comparand_table(c), refusal_table(c), limits_table(c)]
    return '\n\n'.join('\n'.join(s) for s in sections) + '\n'


def self_test():
    assert kind('grobx-lex-t8') == 'grobx' and kind('zeebra-lex-classical') == 'lex-classical'
    ring = dict(variables=['x', 'y'], field=dict(characteristic='7', extension_degree=1, defining_polynomial=[]))
    lineage = dict(quotient_dimension='4', basis_sha256='f' * 64)
    lex = public.basis_digest(dict(ring, order='lex'), [{(0, 2): 1, (0, 0): 6}, {(1, 0): 1, (0, 1): 3}])
    assert msolve_digest('#field characteristic: 7\n[y^2-1,\nx+3*y]:\n', ring) == lex
    assert msolve_digest('#nothing\n', ring) is None

    def zeebra(arm, w, rep, ns, **more):
        fglm = dict(route='Wiedemann', wiedemann_fallback=None, quotient_dimension=4,
                    operator_construction_ns=ns // 10, scalar_sequence_ns=ns // 2,
                    scalar_reconstruction_ns=ns // 10, scalar_certificate_ns=ns // 5,
                    dependence_ns=ns // 2 + ns // 10 + ns // 5 + 1000,
                    wiedemann_products=7)
        reply = dict(status='complete', basis_sha256=lex, fglm_ns=ns, call_ns=ns + 5, fglm=fglm,
                     frozen_basis_sha256='f' * 64, **more)
        cell = dict(instance='w59/pt-feistel-mimc-r7', arm=arm, workers=w, rep=rep)
        return record_of('job', cell, json.dumps(reply), '', ring, lineage, peak_rss_bytes=GIB, load1=1.5,
                         rss_limit_bytes=2 * GIB, wall_limit_s=60)

    report = 'x ran number=1 a time=0.5\n y fglm verdict=shape staircase=4 find=0.25 change=0.75\n'
    records = []
    for rep in range(3):
        records.append(zeebra('zeebra-lex', 8, rep, 500_000_000 + rep))
        records.append(zeebra('zeebra-lex-classical', 8, rep, 1_000_000_000))
        records.append(zeebra('zeebra-point', 8, rep, 600_000_000, grevlex_ns=10**9, search_ns=10**8,
                              point='none'))
        cell = dict(instance='w59/pt-feistel-mimc-r7', arm='grobx-lex-t8', workers=8, rep=rep)
        records.append(record_of('job', cell, json.dumps(dict(basis_reduced_v1=lex, report=report,
                                                              solve_ns=2 * 10**9)), '', ring, lineage,
                                 peak_rss_bytes=GIB // 2, load1=2.0, rss_limit_bytes=2 * GIB, wall_limit_s=60))
    assert all(r['complete'] for r in records)
    assert records[3]['conversion_ns'] == 10**9 and records[3]['basis_ns'] == 5 * 10**8
    assert records[2]['basis_ns'] == 10**9 and records[0]['basis_ns'] is None
    assert stage_split(records[1]) == [10**8, 5 * 10**8, 10**8, 2 * 10**8, 1000, 10**8 - 1000]
    text = tables(records)
    assert '| 4 | `pt-feistel-mimc-r7@w59` | `' + lex[:16] in text and '| agree |' in text
    assert '0.500 [0.500, 0.500] (3)' in text          # Zeebra ÷ grobx at 8
    assert '2.000 [2.000, 2.000] (3)' in text          # classical forced ÷ default
    assert 'msolve: `-x 2` needs p < 2^31' in text
    # A second digest withholds the row's ratios; a frozen record that is not the pin is incomplete.
    wrong = zeebra('zeebra-lex', 1, 0, 10**9)
    wrong['digest'] = 'e' * 64
    assert 'ratios withheld' in tables(records + [wrong]) and 'withheld |' in tables(records + [wrong])
    stray = zeebra('zeebra-lex', 1, 0, 10**9)
    stray['reply']['frozen_basis_sha256'] = '0' * 64
    cell = dict(instance='w59/pt-feistel-mimc-r7', arm='zeebra-lex', workers=1, rep=0)
    stray = record_of('job', cell, json.dumps(stray['reply']), '', ring, lineage)
    assert not stray['complete'] and stray['problem'] == 'the frozen record is not the pinned basis'
    print('tables.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    ex = sub.add_parser('extract')
    ex.add_argument('job_dirs', nargs='+')
    ex.add_argument('--out', required=True)
    tb = sub.add_parser('tables')
    tb.add_argument('records', nargs='+')
    a = p.parse_args()
    if a.command == 'extract':
        return extract(a.job_dirs, a.out)
    sys.stdout.write(tables(r for path in a.records for r in iter_jsonl(path)))


if __name__ == '__main__':
    sys.exit(main())
