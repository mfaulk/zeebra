#!/usr/bin/env python3
"""Records and tables of M44 package D's validation (#2157).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md

`extract` is M43 package A's (`research/1908-z0/tables.py`): Zeebra's clock is `call_ns`, grobx's its
engine's `solve_ns`; a sample is an attempt that completed and that publication mode did not flag.
Ratios are medians of per-repetition ratios inside one job (`tools/bench_stats.py`, paired bootstrap).
"""
import argparse
import collections
import importlib.util
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('z0_m43', HERE.parent / '1908-z0' / 'tables.py')
m43 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m43)

SEED = 2157
AIR = tuple(f'babybear/poseidon2-air-chain-{h}' for h in (1, 2, 3))
NARROW = ('m31/cyclic-7', 'm31/katsura-11')
WORKERS = (1, 8, 32)
OPTIONS = ('leads', 'ordered', 'indexed', 'symbolic', 'ordered-indexed', 'leads-ordered-indexed', 'all-four')
REMAINDER = ('selection_ns', 'pairs_ns', 'criteria_ns', 'extraction_ns', 'update_ns', 'other_ns')
STAGES = ('symbolic_ns', 'elimination_ns', 'interreduction_ns')


def short(name):
    return name.split('/')[-1]


def z0_arm(label, instance):
    """Z0's arm in a job: `z0` on the narrow rows; `z0h` on the AIR rows, the only Z0 with height 3."""
    if label.endswith('narrow'):
        return 'z0'
    return 'z0h-stages' if label.endswith('stages') else 'z0h'


def by_job(records):
    out = collections.defaultdict(list)
    for r in records:
        out[r['label']].append(r)
    return out


def sessions(groups, out):
    out.append('## 0. Jobs and contamination\n')
    out.append('| Job | Label | Attempts | Complete | Flagged | Child wall (h) | Load1 (median) | Rest load (median) |')
    out.append('|---|---|--:|--:|--:|--:|--:|--:|')
    for label, rs in sorted(groups.items()):
        loads = sorted(r['load1'] for r in rs if r['load1'] is not None)
        rest = sorted(r['rest_load'] for r in rs if r['rest_load'] is not None)
        mid = (lambda xs: f'{xs[len(xs) // 2]:.1f}' if xs else '–')
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 3.6e12
        out.append(f"| `{rs[0]['job']}` | {label} | {len(rs)} | {sum(r['complete'] for r in rs)} | "
                   f"{sum(r['flagged'] for r in rs)} | {wall:.2f} | {mid(loads)} | {mid(rest)} |")
    out.append('')


def digests(groups, out):
    out.append('## 1. Basis digests\n')
    out.append('| Job | Row | Distinct digests over every complete attempt | Arms |')
    out.append('|---|---|--:|---|')
    for label, rs in sorted(groups.items()):
        rows = sorted({r['instance'] for r in rs})
        for row in rows:
            seen = collections.defaultdict(set)
            for r in rs:
                if r['instance'] == row and r['complete'] and r['digest']:
                    seen[r['digest']].add(r['arm'])
            text = '; '.join(f"`{d[:12]}`: {len(a)} arms" for d, a in sorted(seen.items()))
            out.append(f'| {label} | {short(row)} | {len(seen)} | {text} |')
    out.append('')


def times(label, rs, rows, out):
    cells = m43.samples(rs)
    arms = sorted({r['arm'] for r in rs}, key=lambda a: (not a.startswith('z0'), not a.startswith('main'), a))
    out.append(f'### {label}: medians (s)\n')
    out.append('| Row | Workers | ' + ' | '.join(f'`{a}`' for a in arms) + ' |')
    out.append('|---|--:|' + '--:|' * len(arms))
    for row in rows:
        for w in WORKERS:
            out.append(f'| {short(row)} | {w} | ' + ' | '.join(
                m43.cell_text(rs, cells, row, a, w, digits=3) for a in arms) + ' |')
    out.append('')
    return cells, arms


def ratios(label, rs, rows, cells, arms, den, out, title):
    nums = [a for a in arms if a != den and a.startswith(('main', 'z0'))]
    out.append(f'### {label}: {title} (paired; above 1 the arm is faster)\n')
    out.append('| Row | Workers | ' + ' | '.join(f'`{a}`' for a in nums) + ' |')
    out.append('|---|--:|' + '--:|' * len(nums))
    for row in rows:
        for w in WORKERS:
            d = cells.get((row, den, w))
            out.append(f'| {short(row)} | {w} | ' + ' | '.join(
                m43.ratio_text(d, cells.get((row, a, w)), SEED) for a in nums) + ' |')
    out.append('')


def grobx(label, rs, cells, arms, out):
    gx = [a for a in arms if a.startswith('grobx')]
    if not gx:
        return
    zs = [a for a in arms if a.startswith(('main', 'z0'))]
    for g in gx:
        out.append(f'### {label}: arm ÷ `{g}` (engine clocks, paired; above 1 grobx is faster)\n')
        out.append('| Row | Workers | ' + ' | '.join(f'`{a}`' for a in zs) + ' |')
        out.append('|---|--:|' + '--:|' * len(zs))
        for row in AIR:
            for w in WORKERS:
                d = cells.get((row, g, w))
                out.append(f'| {short(row)} | {w} | ' + ' | '.join(
                    m43.ratio_text(cells.get((row, a, w)), d, SEED) for a in zs) + ' |')
        out.append('')


def memory(label, rs, cells, arms, rows, out):
    zs = [a for a in arms if a.startswith(('main', 'z0'))]
    out.append(f'### {label}: solver peak RSS (GiB, median)\n')
    out.append('| Row | Workers | ' + ' | '.join(f'`{a}`' for a in zs) + ' |')
    out.append('|---|--:|' + '--:|' * len(zs))
    for row in rows:
        for w in WORKERS:
            vals = []
            for a in zs:
                got = sorted(r.get('solver_peak_rss_bytes') or 0 for r in cells.get((row, a, w)) or ())
                vals.append(f'{got[len(got) // 2] / 2**30:.1f}' if got else '–')
            out.append(f'| {short(row)} | {w} | ' + ' | '.join(vals) + ' |')
    out.append('')


def stages(rs, cells, arms, out):
    out.append('### Stage split (s, medians; `stages` then `remainder_stages`)\n')
    keys = STAGES + REMAINDER
    out.append('| Row | Workers | Arm | call | ' + ' | '.join(k[:-3] for k in keys) + ' |')
    out.append('|---|--:|---|--:|' + '--:|' * len(keys))
    for row in AIR:
        for w in WORKERS:
            for a in arms:
                cell = cells.get((row, a, w))
                if not cell:
                    continue
                parts = []
                for k in keys:
                    group = 'stages' if k in STAGES else 'remainder_stages'
                    m = m43.median(cell, f'{group}.{k}')
                    parts.append('–' if m is None else f'{m:.3f}')
                out.append(f'| {short(row)} | {w} | `{a}` | {m43.median(cell):.3f} | ' + ' | '.join(parts) + ' |')
    out.append('')


def extract(a):
    """m43's extract, except that it names a Zeebra arm by its first word, and these are `z0*`, `main-*`."""
    import gzip
    import json
    records = []
    for job_dir in map(pathlib.Path, a.job_dirs):
        manifest = json.loads((job_dir / 'manifest.json').read_text())
        logs = {arm['name']: arm['argv'][arm['argv'].index('--work-dir') + 1]
                for arm in manifest['arms'] if '--work-dir' in arm['argv']}
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            arm = line['cell']['arm']
            zeebra = not arm.startswith('grobx')
            if zeebra:
                line['cell'] = dict(line['cell'], arm=f'zeebra-{arm}')
            r = m43.attempt(job_dir, manifest['context'].get('job'), line, logs)
            r['arm'] = arm
            records.append(r)
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(r, sort_keys=True) + '\n')
    print(f'{len(records)} attempts, {sum(r["complete"] for r in records)} complete, '
          f'{sum(r["flagged"] for r in records)} flagged')


def tables(a):
    records = m43.load(a.records)
    groups = by_job(records)
    out = ['# #2157 tables\n', 'Generated by `tables.py tables records.jsonl.gz`. A cell is the median of clean '
           'attempts; `¹` a single attempt; ratios are paired inside one job with the 95% bootstrap interval '
           'and the number of pairs.\n']
    sessions(groups, out)
    digests(groups, out)
    out.append('## 2. Times and ratios\n')
    for label, rs in sorted(groups.items()):
        rows = NARROW if label.endswith('narrow') else AIR
        cells, arms = times(label, rs, rows, out)
        ratios(label, rs, rows, cells, arms, 'main-default-stages' if label.endswith('stages') else 'main-default',
               out, 'default ÷ arm')
        ratios(label, rs, rows, cells, arms, z0_arm(label, None), out, 'Z0 ÷ arm')
        if label.endswith('air-main'):
            ratios(label, rs, AIR[:2], cells, arms, 'z0', out, '`z0` ÷ arm (harness control: `z0h`)')
        grobx(label, rs, cells, arms, out)
        memory(label, rs, cells, arms, rows, out)
        if label.endswith('stages'):
            stages(rs, cells, arms, out)
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    extract(a) if a.cmd == "extract" else tables(a)


if __name__ == '__main__':
    main()
