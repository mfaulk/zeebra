#!/usr/bin/env python3
"""The pinned read for #1607 (M39 package B, step 3): the band on against Z0, as paired arms.

    read.py manifest --inputs FIELD=DIR... --agent ID --z0 COMMIT=BINARY --band COMMIT=BINARY
                     --main COMMIT=BINARY [--repetitions N] [--mode dev] > manifest.json
    read.py extract JOB_DIR... records.jsonl.gz
    read.py tables records.jsonl.gz

Every arm is `m34_matrix --engine adaptive`. `band` is the band's binary with `--band`, and `off`
is the same binary with default arguments, on the kernel rows and on the off-arm rule's six
BabyBear rows (`research/1602-main-vs-z0/chain.py`). `main` is the commit the band's branch
starts from, on those six rows, so that the off arm's distance from Z0 can be told from `main`'s.
No arm with the band on reads a BabyBear row. `FIELD=DIR` holds `<row>/record.json`. Rows at 2^31 - 1 and KoalaBear (BabyBear's
development proxy; no BabyBear row is read) are scored at one worker, the kernel rows also at
eight, and the rows at 2^64 - 59 are the 64-bit guard.

A ratio is Z0's time over the arm's, so above 1 is faster than Z0: the median of the
per-repetition ratios with a paired-bootstrap 95% interval. A family's figure is the geometric
mean of its rows' medians.
"""
import argparse
import gzip
import hashlib
import json
import math
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
sys.path.insert(0, str(HERE.parents[1] / '1573-m38-integration'))
import bench_stats  # noqa: E402
import tables as m38i  # noqa: E402

FAMILIES = {
    'Chandrasekhar-H': ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12'),
    'Katsura': ('katsura-12', 'katsura-13'),
    'Eco': ('eco-12', 'eco-13'),
    'dense MQ': ('mq-full-11-s0', 'mq-full-12-s0'),
    'Noon': ('noon-9',),
}
ROWS = tuple(row for rows in FAMILIES.values() for row in rows)
# 2^64 - 59's Katsura-13 is an untouched row (research/1424-m37-panel/panel.json).
GUARD_ROWS = tuple(row for row in ROWS if row != 'katsura-13')
OFF_FIELD = 'babybear'
OFF_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12',
            'mq-full-11-s0')
OFF_LIMIT = 1.01
# MILESTONE-BAND-ELIMINATION.md §5.
KERNEL = ('eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-12-s0', 'noon-9')
SCORED = ('m31', 'koalabear')
GUARD = 'w59'
BAR, FLOOR, SLOWEST = 1.10, 1.00, 1 / 1.02
SEED = 1607


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(name, spec, workers, extra=(), instances=None):
    commit, binary = spec.split('=')
    out = dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
               build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                          recipe=f'git archive {commit} | tar -x; '
                                 'cargo build --release --locked --example m34_matrix'),
               argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                     '--wall-s', '300', '--engine', 'adaptive', *extra],
               workers=list(workers), library='zeebra')
    if instances is not None:
        out['instances'] = instances
    return out


def manifest(a):
    inputs = dict(spec.split('=') for spec in a.inputs)
    instances = []
    cells = [(f, row) for f in SCORED for row in ROWS] + [(GUARD, row) for row in GUARD_ROWS]
    read = [f'{field}/{row}' for field, row in cells]
    off_rows = [f'{OFF_FIELD}/{row}' for row in OFF_ROWS]
    for field, row in cells + [(OFF_FIELD, row) for row in OFF_ROWS]:
        if True:
            record = pathlib.Path(inputs[field]) / row / 'record.json'
            instances.append(dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                                  inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    kernel = [f'm31/{row}' for row in KERNEL]
    arms = [arm('z0', a.z0, [1]), arm('band', a.band, [1], ['--band'], read),
            arm('off', a.band, [1], instances=kernel + off_rows),
            arm('main', a.main, [1], instances=off_rows),
            arm('z0-w8', a.z0, [8], instances=kernel),
            arm('band-w8', a.band, [8], ['--band'], kernel)]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1607, agent=a.agent, job='1607-pinned'),
        arms=arms, instances=instances,
        run=dict(workers=[1, 8], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def ratio(records, field, row, num, den):
    """Z0-style ratio `den / num` over the repetitions both arms completed clean."""
    def by_rep(name):
        return {r['rep']: r['ns'] for r in records
                if (r['field'], r['row'], r['arm']) == (field, row, name)
                and r['complete'] and not r['flagged'] and r['ns']}
    a, b = by_rep(den), by_rep(num)
    common = sorted(set(a) & set(b))
    if len(common) < 3:
        return None, len(common)
    ci = bench_stats.paired_ratio(bench_stats.paired_ratios({k: a[k] for k in common},
                                                           {k: b[k] for k in common}),
                                  seed=f'{SEED}/{field}/{row}/{num}/{den}')
    return ci, len(common)


def geo(values):
    return math.exp(statistics.fmean(math.log(v) for v in values))


def cell(ci, n):
    return '–' if ci is None else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f}), {n}'


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    jobs = sorted({r['job'] for r in records})
    flagged = sum(r['flagged'] for r in records)
    void = sorted({r['job'] for r in records if r['session_void']})
    print(f'{len(records)} attempts, {flagged} flagged and left out; jobs {", ".join(jobs)}; '
          f'void sessions: {", ".join(void) or "none"}.\n')
    verdicts, pairs = [], []
    print(f'## The off arm ({OFF_FIELD}, one worker): arm ÷ arm, above 1 is slower\n')
    print('| Row | Z0 (s) | `off` ÷ `z0` | `main` ÷ `z0` | `off` ÷ `main` |')
    print('|---|--:|--:|--:|--:|')
    over, mine = [], []
    for row in OFF_ROWS:
        z0 = [r['ns'] / 1e9 for r in records
              if (r['field'], r['row'], r['arm']) == (OFF_FIELD, row, 'z0')
              and r['complete'] and not r['flagged']]
        a, n = ratio(records, OFF_FIELD, row, 'z0', 'off')
        b, m = ratio(records, OFF_FIELD, row, 'z0', 'main')
        c, k = ratio(records, OFF_FIELD, row, 'main', 'off')
        if a is None or a.lo > OFF_LIMIT:
            over.append(row)
        if c is None or c.lo > OFF_LIMIT:
            mine.append(row)
        print(f'| {row} | {statistics.median(z0) if z0 else float("nan"):.3f} | {cell(a, n)} '
              f'| {cell(b, m)} | {cell(c, k)} |')
    print(f'\nRows whose interval lies wholly above {OFF_LIMIT}: against Z0 '
          f'{", ".join(over) or "none"}; against `main` {", ".join(mine) or "none"}.\n')
    verdicts.append(('off arm against Z0: no interval wholly above 1.01', not over))
    verdicts.append(('off arm against main: no interval wholly above 1.01', not mine))
    for field in SCORED:
        print(f'## {field}, one worker: Z0 ÷ arm (median, 95%, pairs)\n')
        print('| Family | Row | Z0 (s) | `band` | `off` |')
        print('|---|---|--:|--:|--:|')
        passing = []
        for family, rows in FAMILIES.items():
            medians = []
            for row in rows:
                z0 = [r['ns'] / 1e9 for r in records
                      if (r['field'], r['row'], r['arm']) == (field, row, 'z0')
                      and r['complete'] and not r['flagged']]
                band, n = ratio(records, field, row, 'band', 'z0')
                off, m = ratio(records, field, row, 'off', 'z0')
                pairs.append(n)
                if band is not None:
                    medians.append(band.median)
                print(f'| {family} | {row} | {statistics.median(z0) if z0 else float("nan"):.3f} '
                      f'| {cell(band, n)} | {cell(off, m)} |')
            if len(medians) == len(rows):
                mean, low = geo(medians), min(medians)
                ok = mean >= BAR and low >= FLOOR
                if ok:
                    passing.append(family)
                print(f'| **{family}** | geometric mean | | **{mean:.3f}** '
                      f'({"passes" if ok else "does not pass"}: least row {low:.3f}) | |')
        print(f'\nFamilies at {BAR:.2f}x with no row below {FLOOR:.2f}x: '
              f'{", ".join(passing) or "none"}.\n')
        verdicts.append((f'two families at {BAR:.2f}x on {field}', len(passing) >= 2))
    print('## Kernel rows at 2^31 - 1: Z0 ÷ arm\n')
    print('| Row | `band`, 1 worker | `off`, 1 worker | `band-w8` ÷ `z0-w8` |')
    print('|---|--:|--:|--:|')
    slow = []
    for row in KERNEL:
        one, n = ratio(records, 'm31', row, 'band', 'z0')
        again, m = ratio(records, 'm31', row, 'off', 'z0')
        eight, k = ratio(records, 'm31', row, 'band-w8', 'z0-w8')
        for label, ci in (('1 worker', one), ('8 workers', eight)):
            if ci is None or ci.median < SLOWEST:
                slow.append(f'{row} at {label}')
        print(f'| {row} | {cell(one, n)} | {cell(again, m)} | {cell(eight, k)} |')
    print(f'\nKernel rows slower than 1.02x of Z0: {", ".join(slow) or "none"}.\n')
    verdicts.append(('no kernel row slower than 1.02x at 1 or 8 workers', not slow))
    print(f'## The 64-bit guard ({GUARD}), one worker: Z0 ÷ arm\n')
    print('| Row | Z0 (s) | Z0 ÷ `band` |')
    print('|---|--:|--:|')
    missed = []
    for row in GUARD_ROWS:
        z0 = [r['ns'] / 1e9 for r in records
              if (r['field'], r['row'], r['arm']) == (GUARD, row, 'z0')
              and r['complete'] and not r['flagged']]
        band, n = ratio(records, GUARD, row, 'band', 'z0')
        if band is None or band.median < SLOWEST:
            missed.append(row)
        print(f'| {row} | {statistics.median(z0) if z0 else float("nan"):.3f} | {cell(band, n)} |')
    print(f'\n64-bit rows slower than 1.02x (a miss is re-read from one binary before it '
          f'counts, #1488): {", ".join(missed) or "none"}.\n')
    verdicts.append(('no 64-bit row slower than 1.02x', not missed))
    digests = {}
    for r in records:
        if r['complete']:
            digests.setdefault((r['field'], r['row']), set()).add(r['digest'])
    differ = sorted(f'{f}/{row}' for (f, row), d in digests.items() if len(d) != 1)
    print(f'Basis digests: {"equal across arms on every row" if not differ else "DIFFER on " + ", ".join(differ)}.\n')
    verdicts.append(('every basis digest equal', not differ))
    verdicts.append(('no void session', not void))
    verdicts.append((f'at least 9 pairs a scored cell (least {min(pairs)})', min(pairs) >= 9))
    for name, ok in verdicts:
        print(f'- {name}: {"yes" if ok else "NO"}')
    print(f'\nADOPTION GATE: {"met" if all(ok for _, ok in verdicts) else "not met"}')


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', nargs='+', required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--z0', required=True)
    m.add_argument('--band', required=True)
    m.add_argument('--main', required=True)
    m.add_argument('--repetitions', type=int, default=9)
    m.add_argument('--mode', default='dev')
    e = sub.add_parser('extract')
    e.add_argument('paths', nargs='+')
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        m38i.extract(a.paths[:-1], a.paths[-1])
    else:
        tables(a.records)


if __name__ == '__main__':
    main()
