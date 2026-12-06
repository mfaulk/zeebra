#!/usr/bin/env python3
"""Tables for M40 package A: Z0's scores, the X31 and X64 grids, and the stage table (#1651).

    tables.py extract JOB_DIR... records.jsonl.gz          one line per attempt, both jobs
    tables.py extract-stages JOB_DIR stage-records.jsonl.gz   the counts job's kernel rows, with clocks
    tables.py tables records.jsonl.gz [--flagged]          the tables in tables.md
    tables.py stages stage-records.jsonl.gz                the tables in stage-tables.md

`extract` and `extract-stages` take the job directories first and the output path last. The
one-worker and counts tables are M39 package A's (`../1605-m39-a/tables.py`), read on this
package's jobs; the stage tables are M39 package T's (`../1609-m39-t/table.py`), read on the
kernel rows at 2³¹ − 1 of the counts job.
"""
import collections
import gzip
import importlib.util
import io
import json
import os
import pathlib
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve()


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


a39 = _load('m39_a_tables', HERE.parents[1] / '1605-m39-a' / 'tables.py')
t39 = _load('m39_t_table', HERE.parents[1] / '1609-m39-t' / 'table.py')
m38i = a39.m38i

ONE, COUNTS = 'm40-a-one-worker', 'm40-a-counts'
a39.ONE, a39.COUNTS, a39.SEED = ONE, COUNTS, 'm40-a'
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
t39.ROWS, t39.B4_ROWS, t39.SEED = KERNEL, ('eco-13', 'mq-full-12-s0'), 'm40-a'
STAGE_ARMS = (t39.SIG, t39.EXACT, *t39.GROBX.values())
FIELDS, ROWS, key, interval = a39.FIELDS, a39.ROWS, a39.key, a39.interval
show, span, geo = a39.show, a39.span, a39.geo
PAIRED = (('zeebra-m39-f', 'M39\'s F', '55320494'), ('zeebra-m39-z0', 'M39\'s Z0', '6cf14a21'))
MINIMUM = {ONE: 5, COUNTS: 3}


def one_worker(R, out):
    arms = ('zeebra-exact', 'grobx', 'grobx-exact')
    out.append('## 1. One worker: Z0 against grobx 0.202.1\n')
    out.append('Median seconds over the clean repetitions (n, in the order Zeebra, grobx default, '
               'grobx exact), and Zeebra ÷ grobx with a 95% interval. *At M39\'s F* and *at M39\'s '
               'Z0* are the same ratio with that paired arm as the numerator.\n')
    for field, name, exact, default in FIELDS:
        out.append(f'### {name}: {exact} and {default}\n')
        out.append(f'| Row | n | Zeebra exact, 1 | grobx default | grobx exact | {default} | 95% | '
                   f'{exact} | 95% | {exact} at M39\'s F | {exact} at M39\'s Z0 |')
        out.append('|---|---|--:|--:|--:|--:|---|--:|---|--:|--:|')
        e_all, d_all = {}, {}
        for row in ROWS:
            k = key(field, row)
            z, g, x = (R.seconds(ONE, k, arm, 1) for arm in arms)
            n = '/'.join(str(len(R.of(ONE, k, arm, 1))) for arm in arms)
            d, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx', read=ONE)
            e, _ = m38i.row_ratio(R, k, 'zeebra-exact', 'grobx-exact', read=ONE)
            old = [m38i.row_ratio(R, k, arm, 'grobx-exact', read=ONE)[0] for arm, *_ in PAIRED]
            if e is not None:
                e_all[row] = e.median
            if d is not None:
                d_all[row] = d.median
            out.append(f'| {k} | {n} | {show(z, 3)} | {show(g, 3)} | {show(x, 3)} | '
                       f'{show(d and d.median, 3)} | {interval(d)} | {show(e and e.median, 3)} | '
                       f'{interval(e)} | ' + ' | '.join(show(o and o.median, 3) for o in old) + ' |')
        out.append('')
        for label, v in ((exact, e_all), (default, d_all)):
            aside = {r: x for r, x in v.items() if r != 'noon-10'}
            worst = max(aside, key=aside.get) if aside else None
            out.append(f'- {label}, Noon-10 aside: {span(aside.values())}, worst '
                       f'{worst} ({show(aside.get(worst))}); Noon-10 {show(v.get("noon-10"))}.')
        over = sorted(r for r, x in e_all.items() if x > 1.10)
        out.append(f'- Rows above 1.10 on {exact} (M36\'s row bound): {len(over)} of {len(e_all)}'
                   + (f' ({", ".join(over)}).' if over else '.'))
        out.append('')
    out.append('## 2. Regime means\n')
    out.append('| Score | Arms | ' + ' | '.join(name for name, _ in m38i.REGIMES) + ' |')
    out.append('|---|---|' + '---|' * len(m38i.REGIMES))
    for field, name, exact, default in FIELDS:
        for score, den, text in ((exact, 'grobx-exact', 'grobx `exact_reduction`, 1'),
                                 (default, 'grobx', 'grobx default, 1')):
            for num, tag in (('zeebra-exact', ''), *((arm, f', {label}') for arm, label, _ in PAIRED)):
                if tag and score != exact:
                    continue
                cells = []
                for _, families in m38i.REGIMES:
                    g = a39.regime_geo(R, field, families, num, den)
                    cells.append('–' if g is None else f'{g[0]:.3f} ({g[1]:.3f}–{g[2]:.3f})')
                if any(c != '–' for c in cells):
                    out.append(f'| {score}{tag} | exact, 1 ÷ {text}, at {name} | '
                               + ' | '.join(cells) + ' |')
    out.append('')


def control(R, out):
    out.append('## 3. Z0 against M39\'s F and M39\'s Z0\n')
    out.append('`zeebra-exact` (`ddee8418`) over each paired arm, one worker, paired by repetition. '
               'M39\'s Z0 is read at 2³¹ − 1 only, where the band acts.\n')
    for arm, label, commit in PAIRED:
        out.append(f'### Z0 ÷ {label} (`{commit}`)\n')
        out.append(f'| Row | n | Z0 (s) | {label} (s) | Z0 ÷ {label} | 95% |')
        out.append('|---|--:|--:|--:|--:|---|')
        for field, name, *_ in FIELDS:
            seen, above, below = [], [], []
            for row in ROWS:
                k = key(field, row)
                ci, _ = m38i.row_ratio(R, k, 'zeebra-exact', arm, read=ONE)
                if ci is None:
                    continue
                seen.append(ci.median)
                if ci.lo > 1.01:
                    above.append(row)
                if ci.hi < 0.99:
                    below.append(row)
                out.append(f'| {k} | {len(R.of(ONE, k, arm, 1))} | '
                           f'{show(R.seconds(ONE, k, "zeebra-exact", 1), 3)} | '
                           f'{show(R.seconds(ONE, k, arm, 1), 3)} | {ci.median:.3f} | '
                           f'{interval(ci)} |')
            if seen:
                out.append(f'| **{name}** | | | | **{span(seen, 3)}**, geometric mean '
                           f'{show(geo(seen), 3)} | wholly above 1.01: {", ".join(above) or "none"}; '
                           f'wholly below 0.99: {", ".join(below) or "none"} |')
        out.append('')


def short_cells(R, records, out):
    """Cells with fewer clean repetitions than the issue's minimum, by job."""
    out.append('## 5. Cells under the repetition minimum\n')
    out.append('The issue asks for at least 5 clean repetitions a cell at one worker and 3 on the '
               'counts grid. Cells of each job with fewer; those under 3 are named, as `row arm@count: n`.\n')
    cells = {(r['read'], r['row'], r['arm'], r['workers']) for r in records}
    for read, minimum in MINIMUM.items():
        n = {c: len(R.ok.get(c, [])) for c in sorted(cells) if c[0] == read}
        by = collections.Counter(n.values())
        short = [(c, v) for c, v in n.items() if v < min(minimum, 3)]
        out.append(f'- `{read}`: {sum(v < minimum for v in n.values())} of {len(n)} cells under '
                   f'{minimum}. Cells by clean repetitions: '
                   + ', '.join(f'{by[v]} with {v}' for v in sorted(by, reverse=True)) + '.'
                   + ('' if not short else ' Under 3: '
                      + '; '.join(f'{c[1]} {c[2]}@{c[3]}: {v}' for c, v in short) + '.'))
    out.append('')


def tables(path, flagged=False):
    records = a39.load(path)
    R = m38i.Records(records, flagged)
    out = ['# M40 A: Z0\'s scores and the X31 and X64 grids (#1651)\n',
           'Generated by `tables.py tables` from `records.jsonl.gz`'
           + (', **flagged attempts included**' if flagged else '') + '.\n']
    m38i.sessions(records, out)
    a39.digests(R, out)
    if any(k[0] == ONE for k in R.ok):
        one_worker(R, out)
        control(R, out)
    a39.counts(R, out)
    short_cells(R, records, out)
    print('\n'.join(out))


def job_dir(job, out):
    job = job.rstrip('/')
    if not os.path.isfile(f'{job}/manifest.json'):
        sys.exit(f'{job} is not a job directory (no manifest.json)')
    if os.path.commonpath([os.path.realpath(job), os.path.realpath(out)]) == os.path.realpath(job):
        sys.exit(f'output {out} is inside a job directory')
    return job


def extract_stages(job, out):
    """T's records for the kernel rows at 2³¹ − 1: its extract, on a view of the job that holds
    only those cells, so that a row name is one row."""
    job = job_dir(job, out)
    keep = {f'm31/{row}' for row in KERNEL}
    lines = []
    for line in open(f'{job}/journal/journal.jsonl'):
        r = json.loads(line)
        if r['kind'] == 'exit' and not (r['cell']['instance'] in keep
                                        and r['cell']['arm'] in STAGE_ARMS):
            continue
        lines.append(line)
    band = {}
    for r in map(json.loads, lines):
        if r['kind'] == 'exit' and not r['cell']['arm'].startswith('grobx'):
            try:
                text = gzip.open(f"{job}/journal/blobs/{r['stdout']}.gz", 'rt').read().strip()
                band[r['metadata']['attempt_id']] = json.loads(text.splitlines()[-1]).get('band_rows')
            except (OSError, ValueError, IndexError):
                pass
    sink = io.StringIO()
    with tempfile.TemporaryDirectory() as scratch:
        view = pathlib.Path(scratch) / pathlib.Path(job).name
        (view / 'journal').mkdir(parents=True)
        (view / 'journal' / 'journal.jsonl').write_text(''.join(lines))
        (view / 'journal' / 'blobs').symlink_to(f'{os.path.realpath(job)}/journal/blobs')
        t39.extract_job(str(view), sink)
    with gzip.open(out, 'wt') as final:
        for record in map(json.loads, sink.getvalue().splitlines()):
            record['band_rows'] = band.get(record['attempt'])
            final.write(json.dumps(record, sort_keys=True) + '\n')


def sig_against_exact(R, out):
    out += ['## 2. The forced signature engine is the scored arm', '',
            '`zeebra-sig` (`--engine sig --stages`, whose clocks §3 reads) ÷ `zeebra-exact`, '
            'paired by repetition, at each count; the rows the banded pass swept at one worker '
            '(`band_rows`); and how many basis digests each solver\'s arms returned.', '',
            '| Row | @1 | @4 | @8 | band rows @1 | @8 | Zeebra digests | grobx digests |',
            '|---|--:|--:|--:|--:|--:|--:|--:|']
    for row in KERNEL:
        cells = []
        for w in t39.WORKERS:
            ci, _ = t39.paired(R, row, t39.SIG, t39.EXACT, w)
            cells.append(show(ci and ci.median, 3))
        band = [t39.med([r.get('band_rows') for r in R.of(row, t39.SIG, w)])
                for w in (1, 8)]
        digests = [{r['digest'] for (rw, arm, _), v in R.ok.items() if rw == row
                    and arm.startswith('grobx') == g for r in v} for g in (False, True)]
        out.append(f"| `{row}` | " + ' | '.join(cells) + ' | '
                   + ' | '.join('–' if b is None else f'{b:.0f}' for b in band)
                   + f" | {len(digests[0])} | {len(digests[1])} |")
    out.append('')


def stages(path):
    everything = [json.loads(line) for line in gzip.open(path, 'rt')]
    jobs = list(dict.fromkeys(r['job'] for r in everything))
    R = t39.Records(everything)
    out = ['# M40 A: Z0 by stage at 1, 4 and 8 workers, with the band on (#1651)', '',
           'Generated by `tables.py stages stage-records.jsonl.gz`; do not edit by hand. The tables '
           'are M39 package T\'s (`research/1609-m39-t/table.py`), on the kernel rows at 2³¹ − 1 of '
           'the counts job. The band is on by default at Z0 and sweeps at one worker only.', '',
           f"{len(everything)} attempts; dropped: "
           + (', '.join(f'{v} {k}' for k, v in sorted(R.dropped.items())) or 'none') + '.', '']
    t39.sessions(everything, jobs, out)
    t39.calls(R, out)
    sig_against_exact(R, out)
    ztable = t39.zeebra_tables(R, out)
    t39.serial_table(ztable, out)
    gtable = t39.grobx_tables(R, out)
    t39.side_by_side(ztable, gtable, out)
    t39.b4(ztable, out)
    print('\n'.join(out))


def main():
    argv = sys.argv
    if len(argv) >= 4 and argv[1] == 'extract':
        m38i.extract(argv[2:-1], argv[-1])
    elif len(argv) == 4 and argv[1] == 'extract-stages':
        extract_stages(argv[2], argv[3])
    elif len(argv) >= 3 and argv[1] == 'tables':
        tables(argv[2], flagged='--flagged' in argv[3:])
    elif len(argv) == 3 and argv[1] == 'stages':
        stages(argv[2])
    else:
        raise SystemExit(__doc__)


if __name__ == '__main__':
    main()
