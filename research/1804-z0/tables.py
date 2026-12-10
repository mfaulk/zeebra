#!/usr/bin/env python3
"""Records and tables of M42's Z0 read (#1804).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz [--m41 ../1732-z0/records.jsonl.gz] > tables.md

Clocks. `T-PT1`: `total_ns` of the attempt's `point-pipeline-v1` record, the frozen record to
the first verified point. `T-GB`: the library call, Zeebra's `call_ns` and grobx's `solve_ns`.
`T-GB-conv`: the engine's conversion clock (Zeebra's `fglm_ns`, grobx's FGLM `find` plus
`change`) beside its whole call. A sample is an attempt that completed and that the job's
mode did not flag. `quiet` marks a sample that also met publication mode's two extra rules, load
under 4 on the other CCDs and no compiler. A cell read once is printed with `¹`.
"""
import argparse
import collections
import gzip
import json
import pathlib
import re
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import bench_stats as bs  # noqa: E402

COUNTS = (1, 8, 16, 32)
POINT_KEEP = ('outcome', 'reason', 'total_ns', 'stages', 'quotient_dimension', 'accepted', 'candidates',
              'mutations_rejected', 'verifier', 'answer', 'version', 'characteristic')
PUBLICATION_LOAD = 4


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def grobx_stages(report):
    basis = sum(float(t) for t in re.findall(r' ran number=\d+ .*?\btime=([0-9.]+)', report))
    fglm = re.search(r' fglm verdict=(\S+) staircase=(\d+) find=([0-9.]+) change=([0-9.]+)', report)
    out = dict(basis_ns=int(basis * 1e9))
    if fglm:
        out.update(conversion_ns=int((float(fglm[3]) + float(fglm[4])) * 1e9),
                   quotient_dimension=int(fglm[2]), fglm_verdict=fglm[1])
    return out


def attempt(job_dir, label, kinds, line):
    journal = job_dir / 'journal'
    cell, meta = line['cell'], line['metadata']
    contamination = meta.get('contamination') or {}
    verdict, metrics = contamination.get('verdict') or {}, contamination.get('metrics') or {}
    library = cell['arm'].split('-')[0]
    out = dict(job=job_dir.name, label=label, kind=kinds[cell['arm']], instance=cell['instance'],
               arm=cell['arm'], library=library, workers=cell['workers'], rep=cell['rep'],
               exit=meta['exit'], stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
               peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
               solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
               mode=contamination.get('mode'), flagged=bool(verdict.get('contaminated')),
               reasons=verdict.get('reasons'), rest_load=metrics.get('rest_load'),
               load1=metrics.get('load1'), compilers=metrics.get('compilers'),
               median_khz=(meta.get('freq') or {}).get('median_khz'),
               placement=((meta.get('session') or {}).get('placement') or {}).get('mask'),
               clock_ns=None, status=None)
    rest = out['rest_load']
    out['quiet'] = (not out['flagged'] and rest is not None and rest < PUBLICATION_LOAD
                    and out['compilers'] == 0)
    text = blob(journal, line['stdout'])
    try:
        reply = json.loads(text.strip().splitlines()[-1]) if text.strip() else {}
    except ValueError:
        reply = {}
    if out['kind'] == 'T-PT1':
        out.update({k: reply.get(k) for k in POINT_KEEP})
        out['engine_peak_rss_bytes'] = reply.get('peak_rss_bytes')
        out['pipeline_mode'] = reply.get('mode')
        out['reply'] = reply.get('reply') and {k: v for k, v in reply['reply'].items() if k != 'point'}
        out.update(clock_ns=reply.get('total_ns'), status=reply.get('outcome') or 'no-record')
        out['complete'] = out['status'] == 'verified-point'
    elif library == 'zeebra':
        out.update(clock_ns=reply.get('call_ns'), status=reply.get('status'), error=reply.get('error'),
                   digest=reply.get('lex_sha256') or reply.get('basis_sha256'),
                   route=reply.get('route'), team=reply.get('team'),
                   basis_ns=reply.get('grevlex_ns'), conversion_ns=reply.get('fglm_ns'),
                   quotient_dimension=(reply.get('fglm') or {}).get('quotient_dimension'),
                   fglm=reply.get('fglm'))
        out['complete'] = out['status'] == 'complete' and out['clock_ns'] is not None
    else:
        out.update(clock_ns=reply.get('solve_ns'), digest=reply.get('basis_reduced_v1'),
                   status='complete' if reply.get('basis_reduced_v1') else
                   (reply.get('stopped') or 'no-answer'), **grobx_stages(reply.get('report') or ''))
        out['complete'] = out['status'] == 'complete' and out['clock_ns'] is not None
    return out


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        kinds = {arm['name']: arm.get('contract', 'T-GB') for arm in manifest['arms']}
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                records.append(attempt(job_dir, manifest['context'].get('job'), kinds, line))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {sum(r["quiet"] for r in records)} quiet',
          file=sys.stderr)


def load(path):
    return [json.loads(line) for line in gzip.open(path, 'rt')]


def samples(records, kind, clock='clock_ns'):
    """{(instance, arm, workers): [clean completed attempts by repetition]}"""
    out = collections.defaultdict(list)
    for r in records:
        if r['kind'] == kind and r['complete'] and not r['flagged'] and r.get(clock) is not None:
            out[(r['instance'], r['arm'], r['workers'])].append(r)
    return out


def median(cell, clock='clock_ns'):
    return statistics.median(r[clock] for r in cell) / 1e9 if cell else None


def show(cell, clock='clock_ns', digits=1):
    if not cell:
        return '–'
    return f'{median(cell, clock):.{digits}f}' + ('¹' if len(cell) < 2 else '')


def outcome(records, kind, instance, arm, workers):
    """What a cell with no sample did: its attempts' statuses."""
    seen = sorted({(r['status'] or r['stop'] or 'no-answer') + (' (flagged)' if r['flagged'] else '')
                   for r in records if (r['kind'], r['instance'], r['arm'], r['workers'])
                   == (kind, instance, arm, workers)})
    return ', '.join(seen) if seen else '–'


def gib(cell):
    peaks = [r.get('peak_bytes') or r.get('engine_peak_rss_bytes') or r.get('solver_peak_rss_bytes') or 0
             for r in cell]
    return f'{max(peaks) / 2**30:.1f}' if peaks and max(peaks) else '–'


def paired(num, den, seed):
    """Median of the per-repetition ratios with its paired 95% interval, or None under two pairs."""
    a = {f"{r['job']}:{r['rep']}": r['clock_ns'] for r in num}
    b = {f"{r['job']}:{r['rep']}": r['clock_ns'] for r in den}
    reps = sorted(set(a) & set(b))
    if len(reps) < 2:
        return None
    ci = bs.paired_ratio(bs.paired_ratios({k: a[k] for k in reps}, {k: b[k] for k in reps}), seed=seed)
    return ci, len(reps)


def instances(records, kind):
    return list(dict.fromkeys(r['instance'] for r in records if r['kind'] == kind))


def arms(records, kind, instance):
    return list(dict.fromkeys(r['arm'] for r in records if r['kind'] == kind and r['instance'] == instance))


def fastest(cells, instance, arm):
    best = [(median(cells[(instance, arm, w)]), w) for w in COUNTS if cells.get((instance, arm, w))]
    return min(best) if best else None


def point_tables(records, out):
    cells = samples(records, 'T-PT1')
    out.append('## 1. `T-PT1`: time to one verified point\n')
    out.append('Median seconds of `total_ns` over the clean attempts that returned a verified point; '
               'a cell with none shows what its attempts did.\n')
    out.append('| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB | D |')
    out.append('|---|---|--:|--:|--:|--:|--:|--:|')
    for instance in instances(records, 'T-PT1'):
        for arm in arms(records, 'T-PT1', instance):
            row, peak, dimension = [], [], None
            for w in COUNTS:
                cell = cells.get((instance, arm, w))
                ran = any(r['workers'] == w and r['arm'] == arm and r['instance'] == instance
                          and r['kind'] == 'T-PT1' for r in records)
                row.append(show(cell, digits=2) if cell else (outcome(records, 'T-PT1', instance, arm, w)
                                                              if ran else '–'))
                peak += cell or []
                dimension = dimension or next((r['quotient_dimension'] for r in cell or []
                                               if r.get('quotient_dimension')), None)
            out.append(f'| `{instance}` | {arm} | ' + ' | '.join(row) + f' | {gib(peak)} | {dimension or "–"} |')
    out.append('\n### The baseline for P\n')
    out.append('Each pipeline at its own fastest count. The frozen baseline is the faster of the best '
               'comparand pipeline and Zeebra\'s route at Z0; where it is Zeebra\'s own, P is a gain '
               'and not a standing. The paired figure is the median of the per-repetition ratios '
               'Zeebra ÷ comparand at those counts, with its 95% interval and the number of pairs.\n')
    out.append('| Row | Best comparand | at | s | Zeebra at Z0 | s | Zeebra ÷ comparand | Paired (n) | '
               'Frozen baseline | s | P at Z0 |')
    out.append('|---|---|--:|--:|--:|--:|--:|---|---|--:|--:|')
    for instance in instances(records, 'T-PT1'):
        comparands = [(fastest(cells, instance, arm), arm) for arm in arms(records, 'T-PT1', instance)
                      if not arm.startswith('zeebra')]
        comparands = sorted((best, arm) for best, arm in comparands if best)
        own = fastest(cells, instance, 'zeebra-point')
        if not comparands and not own:
            out.append(f'| `{instance}` | no arm returned a point | – | – | – | – | – | – | – | – | – |')
            continue
        if not comparands:
            out.append(f'| `{instance}` | none returned a point | – | – | {own[1]} | {own[0]:.2f} | – | – | '
                       f'Zeebra at Z0 (gain) | {own[0]:.2f} | 1.00 |')
            continue
        (seconds, count), arm = comparands[0]
        name = arm.split('-')[0]
        if not own:
            out.append(f'| `{instance}` | {name} | {count} | {seconds:.2f} | – | no point | – | – | '
                       f'{name} at {count} | {seconds:.2f} | no point at Z0 |')
            continue
        pair = paired(cells[(instance, 'zeebra-point', own[1])], cells[(instance, arm, count)],
                      f'{instance} P {arm}')
        text = '–' if not pair else f'{pair[0].median:.3f} [{pair[0].lo:.3f}, {pair[0].hi:.3f}] ({pair[1]})'
        frozen = (f'{name} at {count}', seconds) if seconds <= own[0] else ('Zeebra at Z0 (gain)', own[0])
        out.append(f'| `{instance}` | {name} | {count} | {seconds:.2f} | {own[1]} | {own[0]:.2f} | '
                   f'{own[0] / seconds:.3f} | {text} | {frozen[0]} | {frozen[1]:.2f} | '
                   f'{own[0] / frozen[1]:.2f} |')
    out.append('\n### Stages at each arm\'s fastest count\n')
    names = ('construction', 'basis', 'conversion', 'operators', 'sequence', 'dependence', 'extraction',
             'reconstruction', 'check', 'solve')
    out.append('| Row | Arm | at | ' + ' | '.join(names) + ' |')
    out.append('|---|---|--:|' + '--:|' * len(names))
    for instance in instances(records, 'T-PT1'):
        for arm in arms(records, 'T-PT1', instance):
            best = fastest(cells, instance, arm)
            if not best:
                continue
            cell = cells[(instance, arm, best[1])]
            row = []
            for key in names:
                # Zeebra's reply splits the point task itself (`<stage>_ns`, #1680); that split is
                # preferred to the FGLM object's, whose dependence clock spans the whole conversion.
                values = [r['stages'].get(key + '_ns', r['stages'].get(key)) for r in cell if r.get('stages')]
                values = [v for v in values if v is not None]
                row.append(f'{statistics.median(values) / 1e9:.2f}' if values else '–')
            out.append(f'| `{instance}` | {arm} | {best[1]} | ' + ' | '.join(row) + ' |')


def m41_cells(path):
    """Package A's comparand medians of 2026-12-08: {(instance, library, workers): seconds}."""
    grouped = collections.defaultdict(list)
    for r in load(path):
        if r['complete'] and not r['flagged'] and r['library'] != 'zeebra':
            grouped[(r['instance'], r['library'], r['workers'])].append(r['call_ns'])
    return {k: statistics.median(v) / 1e9 for k, v in grouped.items()}


def gb_tables(records, out, m41):
    cells = samples([r for r in records
                     if 'guard' not in (r['label'] or '') and '-sel' not in (r['label'] or '')], 'T-GB')
    out.append('\n## 2. `T-GB`: M41\'s panel at Z0\n')
    out.append('Median library call in seconds, Zeebra\'s dispatcher under the tier\'s explicit limits.\n')
    out.append('| Row | 1 | 8 | 16 | 32 | 32 ÷ 8 | Peak GiB | Team at 32 |')
    out.append('|---|--:|--:|--:|--:|--:|--:|--:|')
    rows = [i for i in instances(records, 'T-GB') if any(k[0] == i for k in cells)]
    for instance in rows:
        row = [show(cells.get((instance, 'zeebra-gb', w))) for w in COUNTS]
        a, b = cells.get((instance, 'zeebra-gb', 32)), cells.get((instance, 'zeebra-gb', 8))
        ratio = f'{median(a) / median(b):.2f}' if a and b else '–'
        team = sorted({str(r.get('team')) for r in a or [] if r.get('team') is not None})
        out.append(f'| `{instance}` | ' + ' | '.join(row) + f' | {ratio} | '
                   f'{gib([r for w in COUNTS for r in cells.get((instance, "zeebra-gb", w), [])])} | '
                   f'{", ".join(team) or "–"} |')
    if not m41:
        return
    out.append('\n### W at one worker, at 8, and fastest against fastest\n')
    out.append('Zeebra at Z0 (this session) ÷ the comparand\'s median of 2026-12-08 at `8acc419b`\'s '
               'session (`research/1732-z0/`): a cross-session ratio.\n')
    out.append('| Row | Comparand | 1 | 8 | Fastest ÷ fastest | Zeebra at | Comparand at |')
    out.append('|---|---|--:|--:|--:|--:|--:|')
    for instance in rows:
        for library in ('grobx', 'msolve'):
            theirs = {w: m41[(instance, library, w)] for w in COUNTS if (instance, library, w) in m41}
            if not theirs:
                continue
            row = []
            for w in (1, 8):
                cell = cells.get((instance, 'zeebra-gb', w))
                row.append(f'{median(cell) / theirs[w]:.2f}' + ('¹' if len(cell) < 2 else '')
                           if cell and w in theirs else '–')
            own = fastest(cells, instance, 'zeebra-gb')
            best = min((s, w) for w, s in theirs.items())
            ratio = f'{own[0] / best[0]:.2f}' if own else '–'
            out.append(f'| `{instance}` | {library} | ' + ' | '.join(row) +
                       f' | {ratio} | {own[1] if own else "–"} | {best[1]} |')


def conv_tables(records, out):
    kind = 'T-GB-conv'
    if not instances(records, kind):
        return
    conversion = samples(records, kind, 'conversion_ns')
    whole = samples(records, kind)
    out.append('\n## 3. `T-GB-conv`: order conversion\n')
    out.append('Median seconds, conversion clock / whole call; a cell with no sample shows what its '
               'attempts did.\n')
    out.append('| Row | Engine | 1 | 8 | 16 | 32 | Peak GiB | D |')
    out.append('|---|---|--:|--:|--:|--:|--:|--:|')
    for instance in instances(records, kind):
        for library in ('zeebra', 'grobx'):
            row, peak, dimension, ran_any = [], [], None, False
            for w in COUNTS:
                arm = 'zeebra-lex' if library == 'zeebra' else f'grobx-lex-t{w}'
                ran = any((r['kind'], r['instance'], r['arm'], r['workers']) == (kind, instance, arm, w)
                          for r in records)
                ran_any |= ran
                cell = whole.get((instance, arm, w))
                if cell:
                    row.append(f'{show(conversion.get((instance, arm, w)), "conversion_ns")} / {show(cell)}')
                    peak += cell
                    dimension = dimension or next((r['quotient_dimension'] for r in cell
                                                   if r.get('quotient_dimension')), None)
                else:
                    row.append(outcome(records, kind, instance, arm, w) if ran else '–')
            if ran_any:
                out.append(f'| `{instance}` | {library} | ' + ' | '.join(row) +
                           f' | {gib(peak)} | {dimension or "–"} |')


def fglm_tables(records, out):
    """Zeebra's conversion stages and its operators' bytes beside the attempt's peak."""
    cells = samples(records, 'T-GB-conv')
    rows = [(k, v) for k, v in cells.items() if k[1] == 'zeebra-lex' and any(r.get('fglm') for r in v)]
    if not rows:
        return
    out.append('\n### Zeebra\'s conversion stages\n')
    out.append('Median seconds a stage; the route is the conversion route the reply names. Peak ÷ '
               'operators is the attempt\'s peak memory over the bytes of the operators it built.\n')
    out.append('| Row | Workers | Route | Operators | Sequence | Dependence | Operator GiB | Peak GiB | '
               'Peak ÷ operators |')
    out.append('|---|--:|---|--:|--:|--:|--:|--:|--:|')
    for (instance, _, w), cell in sorted(rows, key=lambda kv: (kv[0][0], kv[0][2])):
        stage = lambda key: statistics.median((r['fglm'] or {}).get(key) or 0 for r in cell) / 1e9
        operator = statistics.median((r['fglm'] or {}).get('operator_bytes') or 0 for r in cell)
        peak = max(r.get('peak_bytes') or r.get('solver_peak_rss_bytes') or 0 for r in cell)
        route = sorted({str((r['fglm'] or {}).get('route')) for r in cell})
        ratio = f'{peak / operator:.1f}' if operator else '–'
        out.append(f'| `{instance}` | {w} | {", ".join(route)} | {stage("operator_construction_ns"):.1f} | '
                   f'{stage("scalar_sequence_ns"):.1f} | {stage("dependence_ns"):.1f} | '
                   f'{operator / 2**30:.2f} | {peak / 2**30:.1f} | {ratio} |')


def guard_tables(records, out):
    cells = samples([r for r in records if 'guard' in (r['label'] or '')], 'T-GB')
    if not cells:
        return
    out.append('\n## 4. Guards: M40\'s rows at Z0\n')
    out.append('Median library call in seconds, Zeebra alone; a later guard is a paired read against '
               'this binary.\n')
    out.append('| Row | 1 | 8 | Samples |')
    out.append('|---|--:|--:|--:|')
    for instance in dict.fromkeys(k[0] for k in cells):
        one, eight = (cells.get((instance, 'zeebra-guard', w)) for w in (1, 8))
        out.append(f'| `{instance}` | {show(one, digits=3)} | {show(eight, digits=3)} | '
                   f'{len(one or [])}, {len(eight or [])} |')


def selected_tables(records, out):
    mine = [r for r in records if '-sel' in (r['label'] or '')]
    if not mine:
        return
    out.append('\n## 5. Selected-tier attempts\n')
    out.append('One attempt a rung under the selected tier (4 hours, 256 GiB, explicit limits), in the '
               'order entered. The call is the library clock and the wall is the process\'s.\n')
    out.append('| Rung | Workers | Job | Mode | Outcome | Call s | Wall s | Peak GiB | Flagged |')
    out.append('|---|--:|---|---|---|--:|--:|--:|---|')
    for r in mine:
        call = f'{r["clock_ns"] / 1e9:,.0f}' if r.get('clock_ns') else '–'
        wall = f'{r["process_wall_ns"] / 1e9:,.0f}' if r.get('process_wall_ns') else '–'
        peak = f'{r["peak_bytes"] / 2 ** 30:.1f}' if r.get('peak_bytes') else '–'
        result = r['status'] or ('timeout at the tier\'s wall' if r.get('exit') == 124 else f'exit {r.get("exit")}')
        result += f' ({r["stop"]})' if r.get('stop') else ''
        out.append(f'| `{r["instance"]}` | {r["workers"]} | `{r["job"]}` | {r["mode"]} | {result} | '
                   f'{call} | {wall} | {peak} | {"yes" if r["flagged"] else "no"} |')


def tables(a):
    records = load(a.records)
    out = ['# M42 package A: Z0 tables (#1804)\n',
           'Generated by `tables.py tables`; do not edit. Clocks and the meaning of a sample are in '
           '`tables.py`\'s header. A figure marked ¹ is a single attempt.\n']
    by_job = collections.Counter((r['label'], r['job'], r['mode']) for r in records)
    out.append('| Job | Id | Mode | Attempts | Complete | Flagged | Quiet |')
    out.append('|---|---|---|--:|--:|--:|--:|')
    for (label, job, mode), n in by_job.items():
        mine = [r for r in records if r['job'] == job]
        out.append(f'| {label} | `{job}` | {mode} | {n} | {sum(r["complete"] for r in mine)} | '
                   f'{sum(r["flagged"] for r in mine)} | {sum(r["quiet"] for r in mine)} |')
    out.append('')
    point_tables(records, out)
    gb_tables(records, out, m41_cells(a.m41) if a.m41 else None)
    conv_tables(records, out)
    fglm_tables(records, out)
    guard_tables(records, out)
    selected_tables(records, out)
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    t.add_argument('--m41')
    a = p.parse_args()
    (extract if a.command == 'extract' else tables)(a)


if __name__ == '__main__':
    main()
