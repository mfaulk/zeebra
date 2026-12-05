#!/usr/bin/env python3
"""The off arm and the pinned read for #1607 (M39 package B), as paired arms of one job.

    read.py manifest --inputs FIELD=DIR... --agent ID --z0 COMMIT=BINARY --band COMMIT=BINARY
                     [--repetitions N] [--mode dev] > manifest.json
    read.py extract JOB_DIR... records.jsonl.gz
    read.py tables records.jsonl.gz

Every arm is `m34_matrix --engine adaptive`. `z0` is Z0's binary. `off` and `band` are one binary,
the band's, with default arguments and with `--band`; `z0-w8`, `off-w8` and `band-w8` are the same
three at eight workers. `FIELD=DIR` holds `<row>/record.json`.

- The off-arm rule: `off` against `z0` on the six BabyBear rows of
  `research/1602-main-vs-z0/chain.py`. No arm with the band on reads a BabyBear row.
- The adoption gate: `band` against `z0` at one worker at 2^31 - 1 and at KoalaBear (the panel's
  development proxy for BabyBear), the five kernel rows at one and eight workers, and the 64-bit
  guard at 2^64 - 59 with `off` and `band` both read, which is the one-binary re-read of #1488.

The rows are fewer than the panel's so that the job fits its budget with nine clean pairs a cell.
A ratio is the median of the per-repetition ratios with a paired-bootstrap 95% interval. A
family's figure is the geometric mean of its read rows' medians.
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
    'Katsura': ('katsura-12',),
    'Eco': ('eco-12', 'eco-13'),
    'dense MQ': ('mq-full-12-s0',),
    'Noon': ('noon-9',),
}
# MILESTONE-BAND-ELIMINATION.md §5.
KERNEL = ('eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-12-s0', 'noon-9')
READ = {
    'm31': tuple(row for rows in FAMILIES.values() for row in rows),
    'koalabear': ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12',
                  'eco-13'),
}
GUARD = 'w59'
GUARD_ROWS = ('gen-chandrasekhar-h-11', 'katsura-12', 'eco-12', 'noon-9')
# The row of `m31` whose `off` arm is read at one worker: the one the first read had slowest.
OFF_AT_ONE = ('noon-9',)
OFF_FIELD = 'babybear'
OFF_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12',
            'mq-full-11-s0')
OFF_LIMIT = 1.01
BAR, FLOOR, SLOWEST, PAIRS = 1.10, 1.00, 1 / 1.02, 9
SEED = 1607


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(name, spec, workers, instances, extra=()):
    commit, binary = spec.split('=')
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; CARGO_INCREMENTAL=0 '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive', *extra],
                workers=list(workers), library='zeebra', instances=instances)


def manifest(a):
    inputs = dict(spec.split('=') for spec in a.inputs)
    scored = [(field, row) for field, rows in READ.items() for row in rows]
    guard = [(GUARD, row) for row in GUARD_ROWS]
    off_rule = [(OFF_FIELD, row) for row in OFF_ROWS]
    instances = []
    for field, row in scored + guard + off_rule:
        record = pathlib.Path(inputs[field]) / row / 'record.json'
        instances.append(dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))

    def names(cells):
        return [f'{field}/{row}' for field, row in cells]

    kernel = names(('m31', row) for row in KERNEL)
    arms = [arm('z0', a.z0, [1], names(scored + guard + off_rule)),
            arm('band', a.band, [1], names(scored + guard), ['--band']),
            arm('off', a.band, [1],
                names(off_rule + guard + [('m31', row) for row in OFF_AT_ONE])),
            arm('z0-w8', a.z0, [8], kernel),
            arm('off-w8', a.band, [8], kernel),
            arm('band-w8', a.band, [8], kernel, ['--band'])]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1607, agent=a.agent, job='1607-pinned'),
        arms=arms, instances=instances,
        run=dict(workers=[1, 8], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


class Read:
    def __init__(self, records):
        self.records = records
        self.least = None

    def clean(self, field, row, name):
        return {r['rep']: r['ns'] for r in self.records
                if (r['field'], r['row'], r['arm']) == (field, row, name)
                and r['complete'] and not r['flagged'] and r['ns']}

    def seconds(self, field, row, name='z0'):
        v = list(self.clean(field, row, name).values())
        return statistics.median(v) / 1e9 if v else float('nan')

    def ratio(self, field, row, top, bottom):
        """`top`'s time over `bottom`'s, over the repetitions both completed clean."""
        a, b = self.clean(field, row, top), self.clean(field, row, bottom)
        common = sorted(set(a) & set(b))
        self.least = len(common) if self.least is None else min(self.least, len(common))
        if len(common) < 3:
            return None
        return bench_stats.paired_ratio(
            bench_stats.paired_ratios({k: a[k] for k in common}, {k: b[k] for k in common}),
            seed=f'{SEED}/{field}/{row}/{top}/{bottom}')


def geo(values):
    return math.exp(statistics.fmean(math.log(v) for v in values))


def cell(ci):
    return '–' if ci is None else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f}), {ci.n}'


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    R = Read(records)
    jobs = sorted({r['job'] for r in records})
    flagged = sum(r['flagged'] for r in records)
    void = sorted({r['job'] for r in records if r['session_void']})
    print(f'{len(records)} attempts, {flagged} flagged and left out; jobs {", ".join(jobs)}; '
          f'void sessions: {", ".join(void) or "none"}. A cell is median (95%), pairs.\n')
    verdicts = []

    print(f'## The off arm ({OFF_FIELD}, one worker): `off` ÷ `z0`, above 1 is slower\n')
    print('| Row | Z0 (s) | `off` ÷ `z0` |')
    print('|---|--:|--:|')
    over = []
    for row in OFF_ROWS:
        ci = R.ratio(OFF_FIELD, row, 'off', 'z0')
        if ci is None or ci.lo > OFF_LIMIT:
            over.append(row)
        print(f'| {row} | {R.seconds(OFF_FIELD, row):.3f} | {cell(ci)} |')
    print(f'\nRows whose interval lies wholly above {OFF_LIMIT}: {", ".join(over) or "none"}.\n')
    verdicts.append(('off arm: no interval wholly above 1.01', not over))

    for field, rows in READ.items():
        print(f'## {field}, one worker: `z0` ÷ `band`, above 1 is faster\n')
        print('| Family | Row | Z0 (s) | `z0` ÷ `band` |')
        print('|---|---|--:|--:|')
        passing = []
        for family, members in FAMILIES.items():
            members = [row for row in members if row in rows]
            medians = []
            for row in members:
                ci = R.ratio(field, row, 'z0', 'band')
                if ci is not None:
                    medians.append(ci.median)
                print(f'| {family} | {row} | {R.seconds(field, row):.3f} | {cell(ci)} |')
            if members and len(medians) == len(members):
                mean, low = geo(medians), min(medians)
                if mean >= BAR and low >= FLOOR:
                    passing.append(family)
                if len(members) > 1:
                    print(f'| **{family}** | geometric mean | | **{mean:.3f}** |')
        print(f'\nFamilies at {BAR:.2f}x with no row below {FLOOR:.2f}x: '
              f'{", ".join(passing) or "none"}.\n')
        verdicts.append((f'two families at {BAR:.2f}x on {field}', len(passing) >= 2))

    print('## Kernel rows at 2^31 - 1, above 1 is faster\n')
    print('| Row | `z0` ÷ `band`, 1 worker | `z0` ÷ `off`, 1 worker | `z0-w8` ÷ `band-w8` '
          '| `z0-w8` ÷ `off-w8` | `off-w8` ÷ `band-w8` |')
    print('|---|--:|--:|--:|--:|--:|')
    slow = []
    for row in KERNEL:
        one = R.ratio('m31', row, 'z0', 'band')
        eight = R.ratio('m31', row, 'z0-w8', 'band-w8')
        for label, ci in (('1 worker', one), ('8 workers', eight)):
            if ci is None or ci.median < SLOWEST:
                slow.append(f'{row} at {label}')
        off = R.ratio('m31', row, 'z0', 'off') if row in OFF_AT_ONE else None
        print(f'| {row} | {cell(one)} | {cell(off)} | {cell(eight)} '
              f'| {cell(R.ratio("m31", row, "z0-w8", "off-w8"))} '
              f'| {cell(R.ratio("m31", row, "off-w8", "band-w8"))} |')
    print(f'\nKernel rows slower than 1.02x of Z0 with the band on: {", ".join(slow) or "none"}.\n')
    verdicts.append(('no kernel row slower than 1.02x at 1 or 8 workers', not slow))

    print(f'## The 64-bit guard ({GUARD}), one worker, above 1 is faster\n')
    print('| Row | Z0 (s) | `z0` ÷ `band` | `z0` ÷ `off` | `off` ÷ `band` (one binary) |')
    print('|---|--:|--:|--:|--:|')
    missed = []
    for row in GUARD_ROWS:
        band = R.ratio(GUARD, row, 'z0', 'band')
        same = R.ratio(GUARD, row, 'off', 'band')
        # A miss counts when the one binary's switch shows it too (#1488).
        if band is None or (band.median < SLOWEST and (same is None or same.median < SLOWEST)):
            missed.append(row)
        print(f'| {row} | {R.seconds(GUARD, row):.3f} | {cell(band)} '
              f'| {cell(R.ratio(GUARD, row, "z0", "off"))} | {cell(same)} |')
    print(f'\n64-bit rows slower than 1.02x of Z0 and of the switch-off arm: '
          f'{", ".join(missed) or "none"}.\n')
    verdicts.append(('no 64-bit row slower than 1.02x', not missed))

    digests = {}
    for r in records:
        if r['complete']:
            digests.setdefault((r['field'], r['row']), set()).add(r['digest'])
    differ = sorted(f'{f}/{row}' for (f, row), d in digests.items() if len(d) != 1)
    print('Basis digests: '
          + ('equal across arms on every row' if not differ else 'DIFFER on ' + ', '.join(differ))
          + '.\n')
    verdicts.append(('every basis digest equal', not differ))
    verdicts.append(('no void session', not void))
    verdicts.append((f'at least {PAIRS} pairs in every ratio (least {R.least})',
                     R.least >= PAIRS))
    for name, ok in verdicts:
        print(f'- {name}: {"yes" if ok else "NO"}')
    print(f'\nOFF-ARM RULE: {"passes" if verdicts[0][1] else "fails"}')
    print(f'ADOPTION GATE: {"met" if all(ok for _, ok in verdicts[1:]) else "not met"}')


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', nargs='+', required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--z0', required=True)
    m.add_argument('--band', required=True)
    m.add_argument('--repetitions', type=int, default=11)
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
