#!/usr/bin/env python3
"""Records and tables of the ranked-cascade validation against Z0 (#2137).

    tables.py extract JOB_DIR [JOB_DIR ...] --out records.jsonl.gz   one line per attempt
    tables.py tables records.jsonl.gz > tables.md

`extract` is M43 package A's (`research/1908-z0/tables.py`): the clock is `call_ns`, a sample is an
attempt that completed and that publication mode did not flag. The tables are: walls per row, field
and worker count; on and off against Z0 per repetition; T32/T8 per arm and field (plan §3 C, at most
0.60 on 4x12); the 8x8 wall cut against Z0 (at least 25% at Goldilocks); and the basis digest of every
completed attempt, which must be one per row across all three arms.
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

SEED = 2137
Z, OFF, ON = 'zeebra-z0', 'zeebra-off', 'zeebra-on'
ARMS = (Z, OFF, ON)
SHAPES = ('4x12', '8x8')
TARGET_T = 0.60
TARGET_CUT = 0.25


def rows(records, shape):
    return list(dict.fromkeys(r['instance'] for r in records if f'bilinear-{shape}' in r['instance']))


def walls(records, cells, out):
    out.append('## 1. Call wall (s), median of the clean attempts; n in brackets\n')
    out.append('| Row | W | Z0 | ranked off | ranked on | off ÷ Z0 | on ÷ Z0 | on ÷ off |')
    out.append('|---|--:|--:|--:|--:|---|---|---|')
    keys = sorted({(r['instance'], r['workers']) for r in records})
    for inst, w in keys:
        c = {arm: cells.get((inst, arm, w)) for arm in ARMS}
        cols = [m43.cell_text(records, cells, inst, arm, w) + (f' ({len(c[arm])})' if c[arm] else '') for arm in ARMS]
        out.append(f"| `{inst}` | {w} | {' | '.join(cols)} | "
                   f"{m43.ratio_text(c[OFF], c[Z], SEED)} | {m43.ratio_text(c[ON], c[Z], SEED)} | "
                   f"{m43.ratio_text(c[ON], c[OFF], SEED)} |")
    out.append('')


def scaling(records, cells, out):
    out.append(f'## 2. T32 ÷ T8 on 4x12 (target at most {TARGET_T:.2f}, plan §3 C)\n')
    out.append('| Row | Z0 | ranked off | ranked on | on meets target |')
    out.append('|---|--:|--:|--:|---|')
    for inst in rows(records, '4x12'):
        t = {}
        for arm in ARMS:
            a, b = cells.get((inst, arm, 32)), cells.get((inst, arm, 8))
            t[arm] = m43.median(a) / m43.median(b) if a and b else None
        got = t[ON]
        verdict = '–' if got is None else ('yes' if got <= TARGET_T else 'no')
        out.append(f"| `{inst}` | " + ' | '.join('–' if t[a] is None else f'{t[a]:.2f}' for a in ARMS)
                   + f' | {verdict} |')
    out.append('')


def cut(records, cells, out):
    out.append(f'## 3. 8x8 wall at 32 workers (target: at least {TARGET_CUT:.0%} less than Z0 at Goldilocks)\n')
    out.append('| Row | Z0 (s) | off (s) | on (s) | on cut vs Z0 | off cut vs Z0 | on meets target |')
    out.append('|---|--:|--:|--:|--:|--:|---|')
    for inst in rows(records, '8x8'):
        c = {arm: cells.get((inst, arm, 32)) for arm in ARMS}
        if not all(c.values()):
            out.append(f"| `{inst}` | " + ' | '.join(m43.cell_text(records, cells, inst, a, 32) for a in ARMS)
                       + ' | – | – | – |')
            continue
        z, off, on = (m43.median(c[a]) for a in (Z, OFF, ON))
        out.append(f'| `{inst}` | {z:.0f} | {off:.0f} | {on:.0f} | {1 - on / z:.1%} | {1 - off / z:.1%} | '
                   f"{'yes' if 1 - on / z >= TARGET_CUT else 'no'} |")
    out.append('\nA single attempt per arm establishes the wall figure, not a published speed claim '
               '(plan §4 asks nine clean pairs on a held-out row).\n')


def peaks(records, cells, out):
    out.append('## 5. Peak memory, paired per repetition (gate: median at most 1.10, every attempt at most 1.25)\n')
    out.append('| Row | W | Peak | Z0 (MiB) | on (MiB) | on ÷ Z0 median | on ÷ Z0 max | on ÷ off median | on ÷ off max |')
    out.append('|---|--:|---|--:|--:|--:|--:|--:|--:|')
    for inst, w in sorted({(r['instance'], r['workers']) for r in records}):
        for key, label in (('peak_bytes', 'cgroup'), ('solver_peak_rss_bytes', 'solver RSS')):
            by = {arm: {r['rep']: r[key] for r in cells.get((inst, arm, w), ()) if r.get(key)} for arm in ARMS}

            def ratios(num, den):
                reps = sorted(set(by[num]) & set(by[den]))
                return [by[num][k] / by[den][k] for k in reps]
            rz, ro = ratios(ON, Z), ratios(ON, OFF)
            if not rz:
                continue
            mib = {arm: statistics.median(by[arm].values()) / 2**20 for arm in (Z, ON)}
            out.append(f'| `{inst}` | {w} | {label} | {mib[Z]:.0f} | {mib[ON]:.0f} | {statistics.median(rz):.3f} | '
                       f'{max(rz):.3f} | {statistics.median(ro):.3f} | {max(ro):.3f} |')
    out.append('')


def digests(records, out):
    out.append('## 4. Basis digests across arms\n')
    seen = collections.defaultdict(lambda: collections.defaultdict(set))
    for r in records:
        if r['complete'] and r.get('digest'):
            seen[r['instance']][r['digest']].add(r['arm'])
    out.append('| Row | Digests | Arms per digest | Verdict |')
    out.append('|---|--:|---|---|')
    for inst, by in sorted(seen.items()):
        arms = '; '.join(f"`{d[:12]}` {', '.join(sorted(a))}" for d, a in by.items())
        out.append(f"| `{inst}` | {len(by)} | {arms} | {'agree' if len(by) == 1 else '**DISAGREE**'} |")
    out.append('')


def sessions(records, out):
    out.append('## 0. Jobs and contamination\n')
    out.append('| Job | Mode | Attempts | Complete | Flagged | Flag reasons | Child wall (h) | Median MHz |')
    out.append('|---|---|--:|--:|--:|---|--:|---|')
    by = collections.defaultdict(list)
    for r in records:
        by[(r['job'], r['label'])].append(r)
    for (job, label), rs in by.items():
        reasons = collections.Counter(x for r in rs for x in (r['reasons'] or []))
        mhz = sorted(r['median_khz'] / 1e3 for r in rs if r.get('median_khz'))
        out.append(f"| `{job}` ({label}) | {rs[0]['mode']} | {len(rs)} | {sum(r['complete'] for r in rs)} | "
                   f"{sum(r['flagged'] for r in rs)} | {', '.join(f'{k} {v}' for k, v in reasons.items()) or '–'} | "
                   f"{sum(r['process_wall_ns'] or 0 for r in rs) / 3.6e12:.2f} | "
                   f"{f'{mhz[0]:.0f}–{mhz[-1]:.0f}' if mhz else '–'} |")
    out.append('')


def tables(a):
    records = m43.load(a.records)
    cells = m43.samples(records)
    out = ['# #2137: the ranked cascade against Z0 (generated by `tables.py`)\n']
    sessions(records, out)
    walls(records, cells, out)
    scaling(records, cells, out)
    cut(records, cells, out)
    digests(records, out)
    peaks(records, cells, out)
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
    m43.extract(a) if a.command == 'extract' else tables(a)


if __name__ == '__main__':
    main()
