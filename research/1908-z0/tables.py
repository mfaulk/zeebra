#!/usr/bin/env python3
"""Records and tables of M43's Z0 read (#1908).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md

Clocks. A Zeebra arm's is `call_ns`, the library call. A comparand's is its own clock, as M41 and
M42 read it: grobx's `solve_ns` and msolve's F4 `overall(elapsed)`, both from the log
`comparand_arm --work-dir` keeps. The arm's `call_ns` is the comparand's process wall, which on
grobx also holds the driver's digest of the basis; it is kept as `process_call_ns` and scored
nowhere. The point row's is `call_ns` with `point_stages` beside it. A sample is an attempt
that completed and that the job's mode did not flag; a cell read once is printed with `¹`.
`zeebra-gb` is the timing record; `zeebra-gb-stages` attributes time and enters no ratio but its
own cost.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
import bench_stats as bs  # noqa: E402

COUNTS = (1, 8, 16, 32)
TIMED, STAGED, GUARD, POINT = 'zeebra-gb', 'zeebra-gb-stages', 'zeebra-guard', 'zeebra-point'
COMPARANDS = ('grobx-gb', 'msolve-gb')
REMAINDER = ('selection_ns', 'pairs_ns', 'criteria_ns', 'extraction_ns', 'update_ns', 'other_ns')
NAMED = ('symbolic_ns', 'elimination_ns', 'interreduction_ns')
ZEEBRA_KEEP = ('route', 'team', 'call_peak_rss_bytes', 'peak_rss_bytes', 'basis_elements', 'stages', 'remainder_stages', 'call_cpu_ns', 'point_stages', 'fglm',
               'grevlex_ns', 'fglm_ns', 'batches', 'stopped_by', 'error')
COMPARAND_KEEP = ('outcome', 'limit', 'detail', 'peak_rss_bytes', 'basis_elements', 'version', 'tier')


def blob(journal, digest):
    path = journal / 'blobs' / f'{digest}.gz'
    return gzip.open(path, 'rt', errors='replace').read() if path.exists() else ''


def engine_clock(library, log):
    """(the comparand's own clock in ns, extra fields) from the log its attempt kept, or (None, {})."""
    try:
        text = pathlib.Path(log).read_text(errors='replace')
    except OSError:
        return None, {}
    if library == 'grobx':
        try:
            reply = json.loads(text)
        except ValueError:
            return None, {}
        return reply.get('solve_ns'), dict(parse_ns=reply.get('parse_ns'), digest_ns=reply.get('basis_m33_ns'),
                                           engine_peak_rss_bytes=reply.get('call_peak_rss_bytes'))
    for row in text.splitlines():
        if row.startswith('overall(elapsed)'):
            return round(float(row.split()[1]) * 1e9), {}
    return None, {}


def attempt(job_dir, label, line, logs=None):
    cell, meta = line['cell'], line['metadata']
    contamination = meta.get('contamination') or {}
    verdict, metrics = contamination.get('verdict') or {}, contamination.get('metrics') or {}
    out = dict(job=job_dir.name, label=label, instance=cell['instance'], arm=cell['arm'],
               library=cell['arm'].split('-')[0], workers=cell['workers'], rep=cell['rep'],
               exit=meta['exit'], stop=meta.get('stop'), process_wall_ns=meta.get('process_wall_ns'),
               peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
               solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
               mode=contamination.get('mode'), flagged=bool(verdict.get('contaminated')),
               reasons=verdict.get('reasons'), rest_load=metrics.get('rest_load'),
               load1=metrics.get('load1'), compilers=metrics.get('compilers'),
               median_khz=(meta.get('freq') or {}).get('median_khz'),
               beats=(meta.get('heartbeat') or {}).get('seq'))
    text = blob(job_dir / 'journal', line['stdout'])
    try:
        reply = json.loads(text.strip().splitlines()[-1]) if text.strip() else {}
    except ValueError:
        reply = {}
    out.update(clock_ns=reply.get('call_ns'), digest=reply.get('lex_sha256') or reply.get('basis_sha256'))
    if out['library'] == 'zeebra':
        out.update({k: reply.get(k) for k in ZEEBRA_KEEP if reply.get(k) is not None})
        out['status'] = reply.get('status') or 'no-reply'
        out['complete'] = out['status'] == 'complete' and out['clock_ns'] is not None
    else:
        out.update({k: reply.get(k) for k in COMPARAND_KEEP})
        out['status'] = reply.get('outcome') or 'no-reply'
        # comparand-arm-v1 named the process wall `call_ns`; v2 (#2027) renames it and carries the
        # engine's own clock, which stands in when no log was kept.
        out['process_call_ns'] = reply.get('process_wall_ns', reply.get('call_ns'))
        template = (logs or {}).get(cell['arm'])
        log = template and pathlib.Path(template.format(**cell)) / 'comparand.log'
        out['clock_ns'], extra = engine_clock(out['library'], log) if log else (None, {})
        if out['clock_ns'] is None and reply.get('engine_solve_ns') is not None:
            out['clock_ns'] = reply['engine_solve_ns']
            if out['library'] == 'grobx':
                stages = reply.get('engine_stages') or {}
                extra = dict(parse_ns=stages.get('parse_ns'), digest_ns=stages.get('basis_m33_ns'))
        out.update(extra)
        out['complete'] = out['status'] == 'completed' and out['clock_ns'] is not None
    return out


def extract(a):
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        logs = {arm['name']: arm['argv'][arm['argv'].index('--work-dir') + 1]
                for arm in manifest['arms'] if '--work-dir' in arm['argv']}
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                records.append(attempt(job_dir, manifest['context'].get('job'), line, logs))
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    wall = sum(r['process_wall_ns'] or 0 for r in records) / 3.6e12
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged, {wall:.2f} h of child wall', file=sys.stderr)


def load(path):
    return [json.loads(line) for line in gzip.open(path, 'rt')]


def samples(records):
    """{(instance, arm, workers): [clean completed attempts]}"""
    out = collections.defaultdict(list)
    for r in records:
        if r['complete'] and not r['flagged']:
            out[(r['instance'], r['arm'], r['workers'])].append(r)
    return out


def value(r, key):
    for part in key.split('.'):
        r = (r or {}).get(part)
    return r


def median(cell, key='clock_ns'):
    got = [value(r, key) for r in cell or () if value(r, key) is not None]
    return statistics.median(got) / 1e9 if got else None


def show(cell, key='clock_ns', digits=1):
    m = median(cell, key)
    return '–' if m is None else f'{m:.{digits}f}' + ('¹' if len(cell) < 2 else '')


def outcome(records, instance, arm, workers):
    """What a cell with no sample did."""
    seen = sorted({(r['status'] or r['stop'] or 'no-answer') + (f" ({r['limit']})" if r.get('limit') else '')
                   + (' (flagged)' if r['flagged'] else '')
                   for r in records if (r['instance'], r['arm'], r['workers']) == (instance, arm, workers)})
    return ', '.join(seen) if seen else '–'


def cell_text(records, cells, instance, arm, w, digits=1):
    cell = cells.get((instance, arm, w))
    return show(cell, digits=digits) if cell else outcome(records, instance, arm, w)


def paired(num, den, seed):
    """(median of the per-repetition ratios, low, high, pairs), or None under two pairs."""
    a = {(r['job'], r['rep']): r['clock_ns'] for r in num or ()}
    b = {(r['job'], r['rep']): r['clock_ns'] for r in den or ()}
    reps = sorted(set(a) & set(b))
    if len(reps) < 2:
        return None
    ci = bs.paired_ratio(bs.paired_ratios({str(k): a[k] for k in reps}, {str(k): b[k] for k in reps}), seed=seed)
    return ci, len(reps)


def ratio_text(num, den, seed, digits=2):
    """A paired ratio with its interval, or median over median marked `ᵐ`, or `–`."""
    if not num or not den:
        return '–'
    got = paired(num, den, seed)
    if got:
        ci, n = got
        return f'{ci.median:.{digits}f} [{ci.lo:.{digits}f}, {ci.hi:.{digits}f}] ({n})'
    return f'{median(num) / median(den):.{digits}f}ᵐ'


def plain_ratio(num, den, digits=2):
    return f'{median(num) / median(den):.{digits}f}' if num and den else '–'


def fastest(cells, instance, arm):
    best = [(median(cells[(instance, arm, w)]), w) for w in COUNTS if cells.get((instance, arm, w))]
    return min(best) if best else None


def instances(records, arms):
    return list(dict.fromkeys(r['instance'] for r in records if r['arm'] in arms))


def gib(cell):
    peaks = [(r.get('peak_bytes') if r['library'] == 'zeebra' else r.get('peak_rss_bytes'))
             or r.get('solver_peak_rss_bytes') or 0 for r in cell or ()]
    return f'{max(peaks) / 2**30:.1f}' if peaks and max(peaks) else '–'


def sessions(records, out):
    out.append('## 0. Jobs\n')
    out.append('| Job | Label | Mode | Attempts | Complete | Flagged | Child wall (min) | Load on the other CCDs |')
    out.append('|---|---|---|--:|--:|--:|--:|---|')
    by = collections.defaultdict(list)
    for r in records:
        by[(r['job'], r['label'])].append(r)
    total = 0
    for (job, label), rs in by.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 6e10
        total += wall
        loads = [r['rest_load'] for r in rs if r['rest_load'] is not None]
        span = f'{min(loads):.0f}–{max(loads):.0f}' if loads else '–'
        out.append(f"| `{job}` | {label} | {rs[0]['mode']} | {len(rs)} | {sum(r['complete'] for r in rs)} | "
                   f"{sum(r['flagged'] for r in rs)} | {wall:.1f} | {span} |")
    out.append(f'\nChild wall in all: {total / 60:.2f} hours.\n')


def walls(records, cells, out):
    out.append('## 1. Library call, seconds\n')
    out.append('Median of the clean completed attempts; a cell with none shows what its attempts did. '
               'Peak is the attempt cgroup\'s for Zeebra and the comparand\'s own process for a comparand, '
               'the largest over the row\'s cells.\n')
    out.append('| Row | Arm | 1 | 8 | 16 | 32 | Peak GiB |')
    out.append('|---|---|--:|--:|--:|--:|--:|')
    for instance in instances(records, (TIMED,) + COMPARANDS):
        for arm in (TIMED,) + COMPARANDS:
            if not any(r['instance'] == instance and r['arm'] == arm for r in records):
                continue
            row = [cell_text(records, cells, instance, arm, w) for w in COUNTS]
            every = [r for w in COUNTS for r in cells.get((instance, arm, w), ())]
            out.append(f"| {instance} | {arm.split('-')[0]} | " + ' | '.join(row) + f' | {gib(every)} |')
    out.append('')


def scaling(records, cells, out):
    out.append('## 2. S32: the 32-worker call over the 8-worker call\n')
    out.append('Paired by repetition inside one job where both cells have two or more, with the paired '
               'bootstrap\'s 95% interval and the pairs; `ᵐ` is median over median. 16 ÷ 8 is beside it.\n')
    out.append('| Row | Zeebra 32 ÷ 8 | grobx 32 ÷ 8 | msolve 32 ÷ 8 | Zeebra 16 ÷ 8 | grobx 16 ÷ 8 | msolve 16 ÷ 8 | Zeebra 8 ÷ 1 |')
    out.append('|---|---|---|---|--:|--:|--:|--:|')
    for i, instance in enumerate(instances(records, (TIMED,))):
        c = lambda arm, w: cells.get((instance, arm, w))  # noqa: E731
        row = [ratio_text(c(arm, 32), c(arm, 8), 100 + i) for arm in (TIMED,) + COMPARANDS]
        row += [plain_ratio(c(arm, 16), c(arm, 8)) for arm in (TIMED,) + COMPARANDS]
        row.append(plain_ratio(c(TIMED, 8), c(TIMED, 1)))
        out.append(f'| {instance} | ' + ' | '.join(row) + ' |')
    out.append('')


def standing(records, cells, out):
    out.append('## 3. W at equal counts: Zeebra ÷ comparand\n')
    out.append('Below 1 Zeebra is faster. Paired by repetition where both cells have two or more '
               '(interval and pairs in §3.1); otherwise median over median, `ᵐ`.\n')
    out.append('| Row | Comparand | 1 | 8 | 16 | 32 | Fastest ÷ fastest | Zeebra at | Comparand at |')
    out.append('|---|---|--:|--:|--:|--:|--:|--:|--:|')
    detail = []
    for i, instance in enumerate(instances(records, (TIMED,))):
        for arm in COMPARANDS:
            if not any(cells.get((instance, arm, w)) for w in COUNTS):
                continue
            row = []
            for w in COUNTS:
                z, c = cells.get((instance, TIMED, w)), cells.get((instance, arm, w))
                got = paired(z, c, 200 + i) if z and c else None
                if got:
                    row.append(f'{got[0].median:.2f}')
                    detail.append((instance, arm, w, got))
                else:
                    row.append(plain_ratio(z, c) + ('ᵐ' if z and c else ''))
            fz, fc = fastest(cells, instance, TIMED), fastest(cells, instance, arm)
            both = f'{fz[0] / fc[0]:.2f} | {fz[1]} | {fc[1]}' if fz and fc else '– | – | –'
            out.append(f"| {instance} | {arm.split('-')[0]} | " + ' | '.join(row) + f' | {both} |')
    out.append('\n### 3.1 The paired cells\n')
    out.append('| Row | Comparand | Workers | Zeebra ÷ comparand, 95% interval | Pairs |')
    out.append('|---|---|--:|---|--:|')
    for instance, arm, w, (ci, n) in detail:
        out.append(f"| {instance} | {arm.split('-')[0]} | {w} | {ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}] | {n} |")
    out.append('')


def split(records, cells, out):
    out.append('## 4. The remainder\'s split (`zeebra-gb-stages`), seconds\n')
    out.append('Medians of the staged arm. The remainder is the call less symbolic preprocessing, '
               'elimination and interreduction, and its six terms add up to it; setup and settle are '
               'the calling thread\'s part *inside* elimination. Share is the remainder over the staged call.\n')
    head = ['Row', 'Workers', 'Call', 'Symbolic', 'Elimination', 'Interreduction', '**Remainder**', 'Share',
            'Selection', 'Pairs', 'Criteria', 'Extraction', 'Update', 'Other', 'Setup', 'Settle']
    out.append('| ' + ' | '.join(head) + ' |')
    out.append('|---|--:' + '|--:' * (len(head) - 2) + '|')
    for instance in instances(records, (STAGED,)):
        for w in COUNTS:
            cell = cells.get((instance, STAGED, w))
            if not cell:
                continue
            if median(cell, 'remainder_stages.remainder_ns') is None:
                route = cell[0].get('route')
                out.append(f'| {instance} | {w} | {show(cell)} | ' + ' | '.join(
                    show(cell, f'stages.{k}') for k in NAMED) + f' | not the signature route ({route}) |' + ' |' * 9)
                continue
            call, rem = median(cell), median(cell, 'remainder_stages.remainder_ns')
            row = [show(cell)] + [show(cell, f'stages.{k}') for k in NAMED]
            row += [f'**{rem:.2f}**', f'{100 * rem / call:.0f}%']
            row += [show(cell, f'remainder_stages.{k}', 2) for k in REMAINDER]
            row += [show(cell, f'remainder_stages.{k}', 2) for k in ('elimination_setup_ns', 'elimination_settle_ns')]
            out.append(f'| {instance} | {w} | ' + ' | '.join(row) + ' |')
    out.append('\n### 4.1 What `--stages` costs\n')
    out.append('The staged call over the timing record\'s, paired by repetition.\n')
    out.append('| Row | 1 | 8 | 32 |')
    out.append('|---|---|---|---|')
    for i, instance in enumerate(instances(records, (STAGED,))):
        row = [ratio_text(cells.get((instance, STAGED, w)), cells.get((instance, TIMED, w)), 300 + i, 3)
               for w in (1, 8, 32)]
        out.append(f'| {instance} | ' + ' | '.join(row) + ' |')
    out.append('')


def memory(records, cells, out):
    out.append('## 5. Z0\'s peak memory, GiB (the memory gate\'s denominator)\n')
    out.append('The attempt cgroup\'s peak of the timing record, the largest over a cell\'s clean attempts.\n')
    out.append('| Row | 1 | 8 | 16 | 32 | Route | Team at 32 |')
    out.append('|---|--:|--:|--:|--:|---|--:|')
    for instance in instances(records, (TIMED,)):
        row = [gib(cells.get((instance, TIMED, w))) for w in COUNTS]
        last = next((cells[(instance, TIMED, w)][0] for w in reversed(COUNTS) if cells.get((instance, TIMED, w))), {})
        out.append(f'| {instance} | ' + ' | '.join(row) + f" | {last.get('route', '–')} | {last.get('team', '–')} |")
    out.append('')


def conversion(records, cells, out):
    rows = instances(records, (POINT,))
    if not rows:
        return
    out.append('## 6. The point task at D = 16,807 (`zeebra-point`), seconds\n')
    out.append('| Row | Workers | Outcome | Call | Basis | Operators | Sequence | Dependence | Extraction | Check | Peak GiB |')
    out.append('|---|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for instance in rows:
        for w in COUNTS:
            for r in (r for r in records if (r['instance'], r['arm'], r['workers']) == (instance, POINT, w)):
                keys = ('basis_ns', 'operators_ns', 'sequence_ns', 'dependence_ns', 'extraction_ns', 'check_ns')
                stages = [f'{value(r, "point_stages." + k) / 1e9:.1f}' if value(r, 'point_stages.' + k) is not None
                          else '–' for k in keys]
                call = f"{r['clock_ns'] / 1e9:.1f}" if r['clock_ns'] else '–'
                out.append(f"| {instance} | {w} | {r['status']}{' (flagged)' if r['flagged'] else ''} | {call} | "
                           + ' | '.join(stages) + f' | {gib([r])} |')
    out.append('')


def guards(records, cells, out):
    rows = instances(records, (GUARD,))
    if not rows:
        return
    out.append('## 7. M40\'s guard rows at Z0 (`zeebra-guard`), seconds\n')
    out.append('| Row | 1 | 8 | Peak GiB |')
    out.append('|---|--:|--:|--:|')
    for instance in rows:
        every = [r for w in (1, 8) for r in cells.get((instance, GUARD, w), ())]
        out.append(f'| {instance} | ' + ' | '.join(
            cell_text(records, cells, instance, GUARD, w, 3) for w in (1, 8)) + f' | {gib(every)} |')
    out.append('')


def tables(a):
    records = load(a.records)
    cells = samples(records)
    out = ['# M43 A: Z0 tables (#1908)\n',
           'Written by `tables.py tables` from `records.jsonl.gz`; the note is '
           '[`docs/research/m43-a-z0.md`](../../docs/research/m43-a-z0.md). Zeebra `9b61b171`, `--release`; '
           'grobx 0.202.1 `0ac297af`, msolve 0.11.0. Dev mode on reserved CCDs 1–4, beside other sessions, '
           'unless a job says otherwise.\n']
    sessions(records, out)
    walls(records, cells, out)
    scaling(records, cells, out)
    standing(records, cells, out)
    split(records, cells, out)
    memory(records, cells, out)
    conversion(records, cells, out)
    guards(records, cells, out)
    digests = collections.defaultdict(set)
    for r in records:
        if r['complete'] and r.get('digest'):
            digests[r['instance']].add(r['digest'])
    out.append('## 8. Basis digests\n')
    many = {k: v for k, v in digests.items() if len(v) > 1}
    out.append(f'{len(digests)} rows have a digest; {len(digests) - len(many)} have one digest from every arm '
               'that reports one (Zeebra and grobx; msolve reports none).'
               + (' Divergent: ' + ', '.join(sorted(many)) + '.' if many else '') + '\n')
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    extract(a) if a.command == 'extract' else tables(a)


if __name__ == '__main__':
    main()
