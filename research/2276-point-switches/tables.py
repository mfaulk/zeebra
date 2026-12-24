#!/usr/bin/env python3
"""Records and tables of M45 S's conversion and point-task read (#2276).

    tables.py extract JOB_ID [JOB_ID ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md
    tables.py check records.jsonl.gz                               the outcome rule; rc 1 on a violation

A sample is an attempt that exited 0 with `status: complete` (grobx: no `stopped`) and that
publication mode did not flag. Clocks are the child's: `call_ns` and the stage fields of
`m34_matrix`, `solve_ns` of the grobx driver. Ratios are medians of per-repetition ratios inside
one job with `tools/bench_stats.py`'s bootstrap.
"""
import argparse
import collections
import gzip
import hashlib
import json
import pathlib
import statistics
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import bench_stats  # noqa: E402

JOBS_ROOT = pathlib.Path('/buildcache/bench-jobs')
POINT = ('basis_ns', 'operators_ns', 'sequence_ns', 'dependence_ns', 'extraction_ns', 'check_ns')
FGLM = ('route', 'quotient_dimension', 'operators_built', 'operator_bytes', 'operator_construction_ns',
        'dependence_ns', 'scalar_sequence_ns', 'scalar_reconstruction_ns', 'scalar_certificate_ns',
        'wiedemann_attempts', 'wiedemann_products')
REPLY = ('status', 'route', 'basis_sha256', 'point', 'point_route', 'point_outcome', 'point_reason',
         'point_returned_by', 'point_verified', 'point_attempts', 'probe_limit_ns', 'projection',
         'call_ns', 'call_cpu_ns', 'grevlex_ns', 'fglm_ns', 'search_ns', 'point_stages',
         'call_peak_rss_bytes', 'stop_class', 'error',
         # the grobx driver's reply
         'solve_ns', 'parse_ns', 'basis_m33', 'stopped', 'version', 'threads')
ROUTES = ('orchestrated', 'orchestrated-unprojected', 'projected')
GIB = 1 << 30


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
            fglm = reply.get('fglm') or {}
            verdict = (meta.get('contamination') or {}).get('verdict') or {}
            coordinates = reply.get('coordinates')
            row = dict(
                job=job, label=manifest['context']['job'], mode=manifest['mode'],
                attempt=meta['attempt_id'], **e['cell'], binary_sha256=meta['binary_sha256'],
                exit=meta['exit'], verdict=verdicts.get(e['digest']),
                flagged=bool(verdict.get('contaminated')), reasons=verdict.get('reasons', []),
                fglm={k: fglm.get(k) for k in FGLM} if fglm else None,
                coordinates_sha256=(hashlib.sha256(json.dumps(coordinates).encode()).hexdigest()
                                    if coordinates is not None else None),
                solver_peak_rss_bytes=meta.get('solver_peak_rss_bytes'),
                cgroup_peak_bytes=(meta.get('cgroup') or {}).get('memory_peak_bytes'),
                process_wall_ns=meta['process_wall_ns'], median_khz=(meta.get('freq') or {}).get('median_khz'),
                load_start=meta.get('load_start'))
            row.update({k: reply.get(k) for k in REPLY})
            rows.append(row)
    with gzip.open(out, 'wt') as f:
        for row in rows:
            f.write(json.dumps(row, sort_keys=True) + '\n')
    print(f'{len(rows)} attempts, {sum(map(sample, rows))} clean and complete, '
          f'{sum(r["flagged"] for r in rows)} flagged, '
          f'{sum(r["process_wall_ns"] for r in rows) / 3.6e12:.3f} h of child wall', file=sys.stderr)


def grobx(r):
    return r['arm'].startswith('grobx')


def sample(r):
    if r['exit'] != 0 or r['flagged']:
        return False
    return (r['solve_ns'] is not None and not r['stopped']) if grobx(r) else r['status'] == 'complete'


def clock(r):
    return r['solve_ns'] if grobx(r) else r['call_ns']


def violations(rows):
    """The outcome rule of plan section 3 P, over every attempt, flagged or not."""
    out = []
    for r in rows:
        if grobx(r) or r['exit'] != 0:
            continue
        where = f"{r['attempt']} {r['arm']} {r['instance']} w{r['workers']} rep {r['rep']}"
        if r['arm'] in ROUTES:
            if r['point_outcome'] not in ('found', 'none', 'unknown'):
                out.append(f'{where}: point_outcome {r["point_outcome"]!r}')
            if r['point_outcome'] == 'found' and r['point_verified'] is not True:
                out.append(f'{where}: found but point_verified is {r["point_verified"]!r}')
            if r['point_outcome'] == 'none' and r['point_returned_by'] != 'complete':
                out.append(f'{where}: none returned by {r["point_returned_by"]!r}')
    points = collections.defaultdict(set)
    answers = collections.defaultdict(set)
    for r in rows:
        if grobx(r) or r['exit'] != 0 or r['status'] != 'complete':
            continue
        if r['coordinates_sha256']:
            points[r['instance']].add(r['coordinates_sha256'])
        if r['label'].endswith(('air', 'controls')):
            answers[r['instance']].add(r['point'])
    out += [f'{i}: {len(v)} different points across arms' for i, v in points.items() if len(v) > 1]
    out += [f'{i}: answers differ across arms: {sorted(map(str, v))}' for i, v in answers.items() if len(v) > 1]
    return out


def fmt_s(ns):
    v = ns / 1e9
    return f'{v:,.3f}' if v < 10 else f'{v:,.1f}'


def med(values):
    values = [v for v in values if v is not None]
    return statistics.median(values) if values else None


def cell(value, f=fmt_s):
    return '-' if value is None else f(value)


def ratio(cells, arm, base, key=clock):
    a = {r['rep']: key(r) for r in cells.get(arm, []) if key(r)}
    b = {r['rep']: key(r) for r in cells.get(base, []) if key(r)}
    rs = bench_stats.paired_ratios(a, b)
    if not rs:
        return '-'
    ci = bench_stats.paired_ratio(rs, seed=f'{arm}/{base}')
    return f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}] n={len(rs)}'


def peak(cells, arm, base):
    """Paired solver peak RSS: the median ratio and the largest single one."""
    a = {r['rep']: r['solver_peak_rss_bytes'] for r in cells.get(arm, []) if r['solver_peak_rss_bytes']}
    b = {r['rep']: r['solver_peak_rss_bytes'] for r in cells.get(base, []) if r['solver_peak_rss_bytes']}
    rs = [a[k] / b[k] for k in sorted(set(a) & set(b))]
    return f'{statistics.median(rs):.3f} / {max(rs):.3f}' if rs else '-'


def short(instance):
    field, _, base = instance.partition('/')
    return f'{base}@{field}'


def outcome(rs):
    if grobx(rs[0]):
        return 'lex basis'
    kinds = collections.Counter(
        (r['point_outcome'] or r['point'] or '?') + (f" by {r['point_returned_by']}" if r['point_returned_by'] else '')
        for r in rs)
    return ', '.join(f'{k} ×{n}' for k, n in sorted(kinds.items()))


def route_block(out, cells, label, pairs):
    out.append('| Row | Workers | Arm | n | Call (s) | min–max | Process wall (s) | Outcome | Peak RSS (GiB) |')
    out.append('|---|--:|---|--:|--:|---|--:|---|--:|')
    lines = []
    for (lab, inst, w), arms in sorted(cells.items()):
        if lab != label:
            continue
        for arm, rs in arms.items():
            cs = [clock(r) for r in rs]
            out.append(f'| {short(inst)} | {w} | `{arm}` | {len(rs)} | {fmt_s(med(cs))} | '
                       f'{fmt_s(min(cs))}–{fmt_s(max(cs))} | {fmt_s(med([r["process_wall_ns"] for r in rs]))} | '
                       f'{outcome(rs)} | {med([r["solver_peak_rss_bytes"] for r in rs]) / GIB:.2f} |')
        for arm, base in pairs:
            arm_, base_ = (next((a for a in arms if a.startswith(x)), x) for x in (arm, base))
            if arm_ in arms and base_ in arms:
                # A Zeebra process holds the parsed catalog record; the grobx driver does not.
                rss = '-' if base_.startswith('grobx') else peak(arms, arm_, base_)
                lines.append(f'| {short(inst)} | {w} | `{arm_}` ÷ `{base_}` | {ratio(arms, arm_, base_)} | {rss} |')
    out.append('\nPaired ratios (call; peak RSS as median / largest pair):\n')
    out.append('| Row | Workers | Ratio | Call | Peak RSS |')
    out.append('|---|--:|---|---|---|')
    out += lines


def conversion_block(out, cells, label, arms_order, pairs):
    out.append('| Workers | Arm | n | Call | ' + ' | '.join(k[:-3] for k in POINT)
               + ' | certificate | conversion (`fglm_ns`) | Peak RSS (GiB) | Point | Lex digest |')
    out.append('|--:|---|--:|--:|' + '--:|' * len(POINT) + '--:|--:|--:|---|---|')
    lines = []
    for (lab, inst, w), arms in sorted(cells.items()):
        if lab != label:
            continue
        for arm in arms_order:
            rs = arms.get(arm)
            if not rs:
                continue
            stages = ' | '.join(cell(med([(r['point_stages'] or {}).get(k) for r in rs])) for k in POINT)
            out.append(f'| {w} | `{arm}` | {len(rs)} | {fmt_s(med([r["call_ns"] for r in rs]))} | {stages} | '
                       f'{cell(med([(r["fglm"] or {}).get("scalar_certificate_ns") for r in rs]))} | '
                       f'{cell(med([r["fglm_ns"] for r in rs]))} | '
                       f'{med([r["solver_peak_rss_bytes"] for r in rs]) / GIB:.2f} | '
                       f'{"/".join(sorted({str(r["point"]) for r in rs}))} | '
                       f'{"/".join(sorted({str(r["basis_sha256"])[:12] for r in rs}))} |')
        for arm, base in pairs:
            if arm in arms and base in arms:
                lines.append(f'| {w} | `{arm}` ÷ `{base}` | {ratio(arms, arm, base)} | '
                             f'{ratio(arms, arm, base, lambda r: r["fglm_ns"])} | {peak(arms, arm, base)} |')
    out.append('\nPaired ratios:\n')
    out.append('| Workers | Ratio | Call | Conversion | Peak RSS (median / largest) |')
    out.append('|--:|---|---|---|---|')
    out += lines


def across_workers(out, cells, label, arms_order, key, name):
    """An arm at 32 workers over itself at 16: medians, unpaired (different cells of one job)."""
    by = {w: arms for (lab, _, w), arms in cells.items() if lab == label}
    if 16 not in by or 32 not in by:
        return
    out.append(f'\n{name} at 32 workers over 16 (ratio of medians, unpaired):\n')
    out.append('| Numerator at 32 | Denominator at 16 | Ratio |')
    out.append('|---|---|--:|')
    for arm, base in arms_order:
        if arm in by[32] and base in by[16]:
            a, b = med([key(r) for r in by[32][arm]]), med([key(r) for r in by[16][base]])
            if a and b:
                out.append(f'| `{arm}` | `{base}` | {a / b:.3f} |')


def tables(path):
    rows = [json.loads(line) for line in gzip.open(path, 'rt')]
    out = ['# M45 S, conversion and point-task switches: tables (#2276)\n',
           f'Generated by `tables.py tables` from `{pathlib.Path(path).name}`. Seconds are medians of '
           'clean, complete attempts; ratios are medians of paired per-repetition ratios with 95% '
           'bootstrap intervals.\n']
    out.append('## 0. Jobs\n')
    out.append('| Job | Label | Attempts | Clean, complete | Flagged | Child wall (h) |')
    out.append('|---|---|--:|--:|--:|--:|')
    by_job = collections.defaultdict(list)
    for r in rows:
        by_job[r['job']].append(r)
    for job, rs in by_job.items():
        out.append(f'| `{job}` | `{rs[0]["label"]}` | {len(rs)} | {sum(map(sample, rs))} | '
                   f'{sum(r["flagged"] for r in rs)} | {sum(r["process_wall_ns"] for r in rs) / 3.6e12:.3f} |')
    out.append(f'| | **all** | {len(rows)} | {sum(map(sample, rows))} | {sum(r["flagged"] for r in rows)} | '
               f'{sum(r["process_wall_ns"] for r in rows) / 3.6e12:.3f} |')
    bad = violations(rows)
    out.append(f'\nOutcome rule (every `found` verified, `none` only from a complete route, one point a '
               f'row): {"holds on every attempt" if not bad else "VIOLATED: " + "; ".join(bad)}.\n')

    cells = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in rows:
        if sample(r):
            cells[(r['label'].removeprefix('m45-s-point-'), r['instance'], r['workers'])][r['arm']].append(r)

    out.append('## 1. AIR chain heights 1 and 2: the point by route (P1, P2, #1981, #1895)\n')
    route_block(out, cells, 'air', [
        ('complete', 'z0'), ('orchestrated', 'complete'), ('orchestrated', 'z0'),
        ('orchestrated', 'orchestrated-unprojected'), ('projected', 'complete'), ('projected', 'z0'),
        ('orchestrated', 'grobx-lex'), ('complete', 'grobx-lex'), ('projected', 'grobx-lex')])
    out.append('\n## 2. Controls: the same routes where neither probe applies (P1, P2)\n')
    route_block(out, cells, 'controls', [
        ('complete', 'z0'), ('orchestrated', 'complete'), ('orchestrated', 'z0'),
        ('orchestrated-unprojected', 'complete'), ('projected', 'complete'), ('projected', 'z0')])
    out.append('\n## 3. D = 16,807 on the held-out seed (P3, P4)\n')
    conversion_block(out, cells, 'd16807', ['z0', 'off', 'p3', 'p3p4', 'p3p4-ww32'], [
        ('off', 'z0'), ('p3', 'off'), ('p3', 'z0'), ('p3p4', 'off'), ('p3p4', 'z0'), ('p3p4', 'p3'),
        ('p3p4-ww32', 'p3p4'), ('p3p4-ww32', 'p3'), ('p3p4-ww32', 'z0')])
    across_workers(out, cells, 'd16807', [('off', 'off'), ('p3p4', 'p3p4'), ('p3p4-ww32', 'p3p4')],
                   lambda r: r['fglm_ns'], 'Conversion')
    across_workers(out, cells, 'd16807', [('off', 'off'), ('p3p4', 'p3p4'), ('p3p4-ww32', 'p3p4')],
                   lambda r: r['call_ns'], 'Call')
    out.append('\n## 4. D = 2,401 (P3, P4)\n')
    conversion_block(out, cells, 'd2401', ['z0', 'off', 'p3', 'p4', 'p3p4'], [
        ('off', 'z0'), ('p3', 'off'), ('p3', 'z0'), ('p4', 'off'), ('p4', 'z0'), ('p3p4', 'off'),
        ('p3p4', 'z0'), ('p3p4', 'p3')])

    out.append('\n## 5. Katsura-13, lex task (P5)\n')
    out.append('| Workers | Arm | n | Conversion route | Call | grevlex | Construction | Dependence | '
               'Operators (GiB) | Peak RSS (GiB) | Lex digest |')
    out.append('|--:|---|--:|---|--:|--:|--:|--:|--:|--:|---|')
    lines = []
    for (lab, inst, w), arms in sorted(cells.items()):
        if lab != 'k13':
            continue
        for arm in ('z0', 'off', 'p5', 'walk-off', 'walk-p5'):
            rs = arms.get(arm)
            if not rs:
                continue
            f0 = rs[0]['fglm'] or {}
            out.append(f'| {w} | `{arm}` | {len(rs)} | {f0.get("route")} | {fmt_s(med([r["call_ns"] for r in rs]))} | '
                       f'{cell(med([r["grevlex_ns"] for r in rs]))} | '
                       f'{cell(med([(r["fglm"] or {}).get("operator_construction_ns") for r in rs]))} | '
                       f'{cell(med([(r["fglm"] or {}).get("dependence_ns") for r in rs]))} | '
                       f'{(f0.get("operator_bytes") or 0) / GIB:.2f} | '
                       f'{med([r["solver_peak_rss_bytes"] for r in rs]) / GIB:.2f} | '
                       f'{"/".join(sorted({str(r["basis_sha256"])[:12] for r in rs}))} |')
        for arm, base in (('off', 'z0'), ('p5', 'off'), ('p5', 'z0'), ('walk-p5', 'walk-off')):
            if arm in arms and base in arms:
                lines.append(f'| {w} | `{arm}` ÷ `{base}` | {ratio(arms, arm, base)} | '
                             f'{ratio(arms, arm, base, lambda r: r["fglm_ns"])} | '
                             f'{ratio(arms, arm, base, lambda r: (r["fglm"] or {}).get("dependence_ns"))} | '
                             f'{peak(arms, arm, base)} |')
    out.append('\nPaired ratios:\n')
    out.append('| Workers | Ratio | Call | Conversion | Dependence stage | Peak RSS (median / largest) |')
    out.append('|--:|---|---|---|---|---|')
    out += lines
    across_workers(out, cells, 'k13', [('p5', 'p5'), ('walk-p5', 'walk-p5'), ('walk-off', 'walk-off')],
                   lambda r: (r['fglm'] or {}).get('dependence_ns'), 'Dependence stage')
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('jobs', nargs='+')
    e.add_argument('--out', required=True)
    for name in ('tables', 'check'):
        sub.add_parser(name).add_argument('records')
    a = p.parse_args()
    if a.cmd == 'extract':
        extract(a.jobs, a.out)
    elif a.cmd == 'check':
        bad = violations([json.loads(line) for line in gzip.open(a.records, 'rt')])
        print('\n'.join(bad) if bad else 'the outcome rule holds on every attempt')
        sys.exit(1 if bad else 0)
    else:
        tables(a.records)


if __name__ == '__main__':
    main()
