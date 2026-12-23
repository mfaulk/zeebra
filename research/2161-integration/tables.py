#!/usr/bin/env python3
"""M44 integration tables (#2161) from jobs 95a5a066c982 (guards) and fcdf5c2e0b8d + 24eec3326b00 (held out).

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's, through #2242's module. Arms pair per repetition on the engine's `call_ns`
and on the solver's peak resident size (`tools/bench_stats.py`). The held-out job and its
continuation pool: a repetition is keyed by job and repetition, and pairs never cross a job. The
guard gate passes when the median paired call ratio is at most 1.02 and the peak ratio at most
1.10 (plan §4). A held-out speed claim needs nine clean pairs and a 95% interval wholly below 1.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

spec = importlib.util.spec_from_file_location('t2242', HERE.parent / '2242-default-flips' / 'tables.py')
t2242 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2242)
TIME_BOUND, PEAK_BOUND, CLAIM_N = 1.02, 1.10, 9

GUARDS = [('Guards: final ÷ Z0 (M40 guard rows)', 'guard-final', 'guard-z0'),
          ('Wide rows: final ÷ Z0 (MQ-20, Poseidon2 R_P = 3 s0)', 'wide-final', 'wide-z0')]
HELDOUT = [('Bilinear 4×12 s8014, final ÷ Z0', 'bl-final', 'bl-z0'),
           ('Bilinear 4×12 s8014, final with `--ranked-cascade` ÷ Z0', 'bl-final-ranked', 'bl-z0'),
           ('Bilinear 4×12 s8014, `--ranked-cascade` on ÷ off', 'bl-final-ranked', 'bl-final'),
           ('Poseidon2 R_P = 3 s8014 basis, final ÷ Z0', 'basis-final', 'basis-z0'),
           ('Poseidon2 R_P = 3 s8014 point task, final ÷ Z0', 'point-final', 'point-z0'),
           ('MQ-20 s1020 at GF(31), final ÷ Z0', 'mq-final', 'mq-z0')]


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['rep'] = f"{r['job']}:{r['rep']}"
    return records


def gate_tables(by, gates, heldout):
    rows = []
    for title, num, den in gates:
        print(f'## {title}\n')
        print('| Row | Workers | Pairs | Z0 or denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |'
              + (' Claim |' if heldout else ''))
        print('|---|--:|--:|--:|--:|--:|--:|' + ('---|' if heldout else ''))
        fails = []
        for (inst, w), cells in sorted(by.items()):
            t = t2242.ratio(cells, t2242.call, num, den, f'{inst} {w} {num} {den}')
            if t is None:
                continue
            p = t2242.ratio(cells, t2242.peak, num, den, f'{inst} {w} {num} {den} peak')
            pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
            line = f'| `{inst}` | {w} | {t["n"]} | {t["den"] / 1e9:.3f} | {t["num"] / 1e9:.3f} | {t2242.fmt(t["ci"])} | {pm} |'
            if heldout:
                ci = t['ci']
                claim = ('faster' if ci.hi < 1 else 'slower' if ci.lo > 1 else 'no difference') \
                    if t['n'] >= CLAIM_N else f'descriptive (n = {t["n"]} < {CLAIM_N})'
                line += f' {claim} |'
            print(line)
            rows.append((title, inst, w, t, p))
            if not heldout and (t['ci'].median > TIME_BOUND or (p and p['ci'].median > PEAK_BOUND)):
                fails.append(f'`{inst}` at {w}')
            if p and (p['ci'].median > PEAK_BOUND or p['worst'] > 1.25):
                fails.append(f'`{inst}` at {w} (peak)')
        if not heldout:
            print(f'\n**Gate (call ≤ {TIME_BOUND}, peak ≤ {PEAK_BOUND}, every peak ≤ 1.25):** '
                  f'{"PASS" if not fails else "FAIL: " + ", ".join(fails)}\n')
        elif fails:
            print(f'\n**Peak bound exceeded:** {", ".join(fails)}\n')
        else:
            print()
    return rows


def scaling(by):
    print('## Bilinear 4×12 s8014: T32/T8\n')
    print('| Arm | T8 (s) | T32 (s) | T32/T8 (ratio of medians) | Pairs |\n|---|--:|--:|--:|--:|')
    inst = next((i for i, _ in by if 'bilinear-4x12' in i), None)
    for arm in ('bl-z0', 'bl-final', 'bl-final-ranked'):
        t8 = [t2242.call(r) for r in by.get((inst, 8), {}).get(arm, [])]
        t32 = [t2242.call(r) for r in by.get((inst, 32), {}).get(arm, [])]
        if t8 and t32:
            m8, m32 = statistics.median(t8), statistics.median(t32)
            print(f'| {arm} | {m8 / 1e9:.3f} | {m32 / 1e9:.3f} | {m32 / m8:.3f} | {len(t8)} / {len(t32)} |')
    print()


def tables(a):
    records = load(a.records)
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# M44 integration tables (#2161)\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, '
          f'{sum((r["process_wall_ns"] or 0) for r in records) / 3.6e12:.2f} h of child wall.\n')
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    for r in clean:
        by[(r['instance'], r['workers'])][r['arm']].append(r)
        digests[r['instance']][r['arm']].add(r.get('digest'))
    gate_tables(by, GUARDS, False)
    gate_tables(by, HELDOUT, True)
    scaling(by)
    print('## Verification\n')
    print('| Row | Basis digests across arms and clean attempts |\n|---|---|')
    for inst, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        print(f'| `{inst}` | {"one digest" if len(every) == 1 else "DIVERGENT " + str(len(every))} ({len(arms)} arms) |')
    bad = [r for r in records if not r['complete'] or r['flagged']]
    if bad:
        print('\n**Not timed:**\n')
        for r in bad:
            print(f'- {r["instance"]} {r["arm"]} w{r["workers"]} rep {r["rep"]}: '
                  f'{r["status"]}{", flagged " + str(r["reasons"]) if r["flagged"] else ""}')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    t2242.t2018.extract(a) if a.cmd == 'extract' else tables(a)


if __name__ == '__main__':
    main()
