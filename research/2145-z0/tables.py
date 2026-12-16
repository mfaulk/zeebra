#!/usr/bin/env python3
"""Records and tables of M44's Z0 reads (#2145).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md

`extract` is M43 package A's (`research/1908-z0/tables.py`): Zeebra's clock is `call_ns`, grobx's
is its engine's `solve_ns` from the directory `comparand_arm` kept, and a sample is an attempt that
completed and that publication mode did not flag.
"""
import argparse
import collections
import importlib.util
import pathlib
import statistics

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location('z0_m43', HERE.parent / '1908-z0' / 'tables.py')
m43 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(m43)

SEED = 2145
AIR = ('babybear/poseidon2-air-chain-1', 'babybear/poseidon2-air-chain-2', 'babybear/poseidon2-air-chain-3')
P2, PT = 'goldilocks/poseidon2-rf2-rp3-s0', 'goldilocks/pt-poseidon2-rf2-rp3-s0'
Z, ZH, ZHS, G = 'zeebra-z0', 'zeebra-z0h', 'zeebra-z0h-stages', 'grobx-gb'
STAGES = ('symbolic_ns', 'elimination_ns', 'interreduction_ns')
REMAINDER = ('selection_ns', 'pairs_ns', 'criteria_ns', 'extraction_ns', 'update_ns', 'other_ns')
POINT_STAGES = ('basis_ns', 'operators_ns', 'sequence_ns', 'dependence_ns', 'extraction_ns', 'check_ns')


def short(name):
    return name.split('/')[-1]


def sessions(records, out):
    out.append('## 0. Jobs and contamination\n')
    out.append('| Job | Label | Mode | Attempts | Complete | Flagged | Flag reasons | Child wall (min) | '
               'Load1 | Rest load | Median MHz |')
    out.append('|---|---|---|--:|--:|--:|---|--:|---|---|---|')
    by = collections.defaultdict(list)
    for r in records:
        by[(r['job'], r['label'])].append(r)
    total = 0
    for (job, label), rs in by.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 6e10
        total += wall
        reasons = collections.Counter(x for r in rs for x in (r['reasons'] or []))

        def span(key, scale=1, digits=1):
            got = [r[key] / scale for r in rs if r.get(key) is not None]
            return f'{min(got):.{digits}f}–{max(got):.{digits}f}' if got else '–'
        out.append(f"| `{job}` | {label} | {rs[0]['mode']} | {len(rs)} | {sum(r['complete'] for r in rs)} | "
                   f"{sum(r['flagged'] for r in rs)} | {', '.join(f'{k} {v}' for k, v in reasons.items()) or '–'} | "
                   f"{wall:.1f} | {span('load1')} | {span('rest_load', digits=2)} | {span('median_khz', 1e3, 0)} |")
    out.append(f'\nChild wall in all: {total / 60:.2f} hours.\n')


def calls(records, cells, rows, arms, counts, out, title):
    out.append(f'## {title}\n')
    out.append('Median of the clean attempts, seconds; process wall and the largest peak beside it. '
               'A cell with no sample shows what its attempts did.\n')
    out.append('| Row | Arm | Workers | n | Call (s) | Range (s) | Process wall (s) | CPU ÷ call | Peak GiB | Route |')
    out.append('|---|---|--:|--:|--:|---|--:|--:|--:|---|')
    for row in rows:
        for arm in arms:
            for w in counts:
                cell = cells.get((row, arm, w))
                if not cell:
                    if any((r['instance'], r['arm'], r['workers']) == (row, arm, w) for r in records):
                        out.append(f'| {short(row)} | {arm} | {w} | 0 | {m43.outcome(records, row, arm, w)} | | | | | |')
                    continue
                got = sorted(r['clock_ns'] / 1e9 for r in cell)
                wall = statistics.median(r['process_wall_ns'] for r in cell) / 1e9
                cpu = [r['call_cpu_ns'] / r['clock_ns'] for r in cell if r.get('call_cpu_ns')]
                routes = sorted({r.get('route') or '' for r in cell}) if arm.startswith('zeebra') else ['']
                cpu_text = f'{statistics.median(cpu):.1f}' if cpu else '–'
                out.append(f'| {short(row)} | {arm} | {w} | {len(cell)} | {m43.median(cell):.3f} | '
                           f'{got[0]:.3f}–{got[-1]:.3f} | {wall:.2f} | {cpu_text} | {m43.gib(cell)} | '
                           f"{', '.join(routes)} |")
    out.append('')


def ratios(cells, rows, pairs, counts, out, title, note):
    out.append(f'## {title}\n')
    out.append(note + '\n')
    out.append('| Row | Ratio | ' + ' | '.join(str(w) for w in counts) + ' |')
    out.append('|---|---|' + '--:|' * len(counts))
    for row in rows:
        for num, den in pairs:
            if not any(cells.get((row, num, w)) and cells.get((row, den, w)) for w in counts):
                continue
            got = [m43.ratio_text(cells.get((row, num, w)), cells.get((row, den, w)), SEED, 3) for w in counts]
            out.append(f'| {short(row)} | {num} ÷ {den} | ' + ' | '.join(got) + ' |')
    out.append('')


def air_stages(cells, out):
    out.append('## 4. Where the AIR call goes at Z0 (`zeebra-z0h-stages`), seconds\n')
    out.append('Medians of the staged attempts. The remainder is the call outside the named stages, '
               'split by `remainder_stages`.\n')
    out.append('| Row | Workers | Staged call | ' + ' | '.join(k[:-3] for k in STAGES) + ' | '
               + ' | '.join(k[:-3] for k in REMAINDER) + ' | Staged ÷ unstaged |')
    out.append('|---|--:|--:|' + '--:|' * (len(STAGES) + len(REMAINDER)) + '--:|')
    for row in AIR:
        for w in (1, 8, 32):
            cell = cells.get((row, ZHS, w))
            if not cell:
                continue
            named = [m43.median(cell, 'stages.' + k) for k in STAGES]
            rem = [m43.median(cell, 'remainder_stages.' + k) for k in REMAINDER]
            fmt = lambda v: '–' if v is None else f'{v:.3f}'  # noqa: E731
            base = cells.get((row, ZH, w))
            out.append(f'| {short(row)} | {w} | {m43.median(cell):.3f} | ' + ' | '.join(map(fmt, named)) + ' | '
                       + ' | '.join(map(fmt, rem)) + f' | {m43.ratio_text(cell, base, SEED, 3)} |')
    out.append('')


def digests(records, out):
    out.append('## 6. Digests\n')
    out.append('Distinct basis digests over the completed attempts of a row, by arm.\n')
    out.append('| Row | Arm | Digests |')
    out.append('|---|---|---|')
    seen = collections.defaultdict(set)
    for r in records:
        if r['complete']:
            seen[(r['instance'], r['arm'])].add((r.get('digest') or '–')[:12])
    for (row, arm), ds in sorted(seen.items()):
        out.append(f"| {short(row)} | {arm} | {', '.join(sorted(ds))} |")
    out.append('')


def point(records, cells, out):
    out.append('## 5. Poseidon2 R_P = 3 at Goldilocks: the basis and the point task, seconds\n')
    out.append('Medians of the clean attempts. The point task\'s stages: *basis* the grevlex basis, '
               '*operators* the multiplication matrices, *sequence* and *dependence* the conversion, '
               '*extraction* root recovery, *check* substitution into the original equations.\n')
    out.append('| Row | Arm | Workers | n | Call | ' + ' | '.join(k[:-3] for k in POINT_STAGES) + ' | Peak GiB |')
    out.append('|---|---|--:|--:|--:|' + '--:|' * len(POINT_STAGES) + '--:|')
    for row, arm in ((P2, 'zeebra-gb'), (PT, 'zeebra-point')):
        for w in (16, 32):
            cell = cells.get((row, arm, w))
            if not cell:
                continue
            st = [m43.median(cell, 'point_stages.' + k) for k in POINT_STAGES] if arm == 'zeebra-point' else []
            st = ['–' if v is None else f'{v:.1f}' for v in st] or ['–'] * len(POINT_STAGES)
            got = sorted(r['clock_ns'] / 1e9 for r in cell)
            out.append(f'| {short(row)} | {arm} | {w} | {len(cell)} | {m43.median(cell):.1f} '
                       f'({got[0]:.1f}–{got[-1]:.1f}) | ' + ' | '.join(st) + f' | {m43.gib(cell)} |')
    out.append('')
    out.append('32 ÷ 16, paired: basis ' + m43.ratio_text(cells.get((P2, 'zeebra-gb', 32)), cells.get((P2, 'zeebra-gb', 16)), SEED, 3)
               + '; point task ' + m43.ratio_text(cells.get((PT, 'zeebra-point', 32)), cells.get((PT, 'zeebra-point', 16)), SEED, 3) + '.\n')


def tables(a):
    records = m43.load(a.records)
    cells = m43.samples(records)
    out = ['# M44 A: Z0 reference tables (#2145)\n',
           'Written by `tables.py tables` from `records.jsonl.gz`; the note is '
           '[`docs/research/m44-z0.md`](../../docs/research/m44-z0.md). Zeebra `9b61b171` (Z0), `--release`; '
           'grobx 0.202.1 `0ac297af` through the driver `2258840b…`. Publication mode on reserved CCDs 1–4 '
           '(CPUs 8–39). Ratios are medians of per-repetition ratios with the paired bootstrap\'s 95% interval '
           'and the pairs; `ᵐ` is median over median.\n']
    sessions(records, out)
    calls(records, cells, AIR, (Z, ZH, ZHS, G), (1, 8, 32), out, '1. AIR chain, heights 1–3')
    ratios(cells, AIR, [(ZH, Z)], (1, 8, 32), out, '2. The harness control: `zeebra-z0h` ÷ `zeebra-z0`',
           'Within [0.98, 1.02] at every count on heights 1 and 2 keeps height 3\'s Z0 figure a reference (note §1.6).')
    ratios(cells, AIR, [(ZH, G), (Z, G)], (1, 8, 32), out, '3. Z0 ÷ grobx default on the AIR chain',
           'Zeebra\'s `call_ns` over grobx\'s `solve_ns`; above 1 grobx is faster.')
    air_stages(cells, out)
    point(records, cells, out)
    digests(records, out)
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
    m43.extract(a) if a.cmd == 'extract' else tables(a)


if __name__ == '__main__':
    main()
