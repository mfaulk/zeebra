#!/usr/bin/env python3
"""The off arm and the pinned read for #1655 (M40 package N), as paired arms of one job.

    read.py manifest --inputs FIELD=DIR... --agent ID --z0 COMMIT=BINARY --team COMMIT=BINARY
                     [--part all|guard] [--repetitions N] [--mode dev] [--job LABEL] > manifest.json
    read.py extract JOB_DIR... records.jsonl.gz
    read.py tables records.jsonl.gz

Every arm is `m34_matrix --engine adaptive`. `z0` is Z0's binary. `off` and `team` are one binary,
the build's, with default arguments and with `--interreduction-team`; `z0-w8`, `off-w8` and
`team-w8` are the same three at eight workers. `FIELD=DIR` holds `<row>/record.json`.

- The off-arm rule: `off` against `z0` at one worker on the six BabyBear rows of
  `research/1602-main-vs-z0/chain.py`. No arm with the switch on reads a BabyBear row.
- The adoption gate: `team-w8` against `z0-w8` on the dense MQ rows at 2^31 - 1, and `team`
  against `z0` on the five kernel rows at one and eight workers. `off-w8` is the one-binary
  control and is reported, not gated.

`--part guard` is the corrective read: `z0` and `team` at one worker on the kernel rows only, the
one-worker guard's cells. Records of several jobs pair within a job, repetition by repetition.

A ratio is the median of the per-repetition ratios with a paired-bootstrap 95% interval. The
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

# MILESTONE-SERIAL-STAGES.md §5.
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
FAMILY = ('mq-full-11-s0', 'mq-full-12-s0')
FIELD = 'm31'
OFF_FIELD = 'babybear'
OFF_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12',
            'mq-full-11-s0')
OFF_LIMIT = 1.01
BAR, FLOOR, SLOWEST, PAIRS = 1.05, 1.00, 1 / 1.02, 9
SEED = 1655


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
    eight = list(dict.fromkeys(KERNEL + FAMILY))
    cells = ([(FIELD, row) for row in eight] + [(OFF_FIELD, row) for row in OFF_ROWS])
    instances = []
    for field, row in cells:
        record = pathlib.Path(inputs[field]) / row / 'record.json'
        instances.append(dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    kernel = [f'{FIELD}/{row}' for row in KERNEL]
    wide = [f'{FIELD}/{row}' for row in eight]
    off_rule = [f'{OFF_FIELD}/{row}' for row in OFF_ROWS]
    switch = ['--interreduction-team']
    if a.part == 'guard':
        instances = [i for i in instances if i['name'] in kernel]
        arms = [arm('z0', a.z0, [1], kernel), arm('team', a.team, [1], kernel, switch)]
        workers = [1]
    else:
        workers = [1, 8]
        arms = [arm('z0', a.z0, [1], kernel + off_rule),
                arm('off', a.team, [1], off_rule),
                arm('team', a.team, [1], kernel, switch),
                arm('z0-w8', a.z0, [8], wide),
                arm('off-w8', a.team, [8], wide),
                arm('team-w8', a.team, [8], wide, switch)]
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1655, agent=a.agent, job=a.job),
        arms=arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


class Read:
    def __init__(self, records):
        self.records = records
        # The fewest pairs behind a ratio, per rule: `gate` (adoption) and `off` (the off arm).
        self.least = {}

    def clean(self, field, row, name, key='ns'):
        return {(r['job'], r['rep']): r[key] for r in self.records
                if (r['field'], r['row'], r['arm']) == (field, row, name)
                and r['complete'] and not r['flagged'] and r[key]}

    def seconds(self, field, row, name='z0'):
        v = list(self.clean(field, row, name).values())
        return statistics.median(v) / 1e9 if v else float('nan')

    def rss(self, field, row, top, bottom):
        a = list(self.clean(field, row, top, 'call_peak_rss_bytes').values())
        b = list(self.clean(field, row, bottom, 'call_peak_rss_bytes').values())
        return statistics.median(a) / statistics.median(b) if a and b else float('nan')

    def ratio(self, field, row, top, bottom, rule='gate'):
        """`top`'s time over `bottom`'s, over the repetitions both completed clean."""
        a, b = self.clean(field, row, top), self.clean(field, row, bottom)
        common = sorted(set(a) & set(b))
        if rule:
            self.least[rule] = min(self.least.get(rule, len(common)), len(common))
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
        ci = R.ratio(OFF_FIELD, row, 'off', 'z0', rule='off')
        if ci is None or ci.lo > OFF_LIMIT:
            over.append(row)
        print(f'| {row} | {R.seconds(OFF_FIELD, row):.3f} | {cell(ci)} |')
    print(f'\nRows whose interval lies wholly above {OFF_LIMIT}: {", ".join(over) or "none"}.\n')
    verdicts.append(('off arm: no interval wholly above 1.01', not over))

    print('## Dense MQ at 2^31 - 1, eight workers: `z0-w8` ÷ `team-w8`, above 1 is faster\n')
    print('| Row | Z0 at 8 (s) | `z0-w8` ÷ `team-w8` | `off-w8` ÷ `team-w8` (one binary) '
          '| `z0-w8` ÷ `off-w8` | peak RSS, `team-w8` ÷ `z0-w8` |')
    print('|---|--:|--:|--:|--:|--:|')
    medians = []
    for row in FAMILY:
        ci = R.ratio(FIELD, row, 'z0-w8', 'team-w8')
        if ci is not None:
            medians.append(ci.median)
        print(f'| {row} | {R.seconds(FIELD, row, "z0-w8"):.3f} | {cell(ci)} '
              f'| {cell(R.ratio(FIELD, row, "off-w8", "team-w8", rule=None))} '
              f'| {cell(R.ratio(FIELD, row, "z0-w8", "off-w8", rule=None))} '
              f'| {R.rss(FIELD, row, "team-w8", "z0-w8"):.3f} |')
    family = len(medians) == len(FAMILY) and geo(medians) >= BAR and min(medians) >= FLOOR
    if len(medians) == len(FAMILY):
        print(f'| **dense MQ** | | **{geo(medians):.3f}** (geometric mean) | | | |')
    print()
    verdicts.append((f'dense MQ at {BAR:.2f}x on the 8-worker call, no row below {FLOOR:.2f}x',
                     family))

    print('## Kernel rows at 2^31 - 1, above 1 is faster\n')
    print('| Row | Z0 at 1 (s) | `z0` ÷ `team`, 1 worker | Z0 at 8 (s) | `z0-w8` ÷ `team-w8` '
          '| `off-w8` ÷ `team-w8` (one binary) | `z0-w8` ÷ `off-w8` '
          '| peak RSS at 8, `team-w8` ÷ `z0-w8` |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|')
    slow = []
    for row in KERNEL:
        one = R.ratio(FIELD, row, 'z0', 'team')
        eight = R.ratio(FIELD, row, 'z0-w8', 'team-w8')
        for label, ci in (('1 worker', one), ('8 workers', eight)):
            if ci is None or ci.median < SLOWEST:
                slow.append(f'{row} at {label}')
        print(f'| {row} | {R.seconds(FIELD, row):.3f} | {cell(one)} '
              f'| {R.seconds(FIELD, row, "z0-w8"):.3f} | {cell(eight)} '
              f'| {cell(R.ratio(FIELD, row, "off-w8", "team-w8", rule=None))} '
              f'| {cell(R.ratio(FIELD, row, "z0-w8", "off-w8", rule=None))} '
              f'| {R.rss(FIELD, row, "team-w8", "z0-w8"):.3f} |')
    print(f'\nKernel rows slower than 1.02x of Z0 with the switch on: '
          f'{", ".join(slow) or "none"}.\n')
    verdicts.append(('no kernel row slower than 1.02x at 1 or 8 workers', not slow))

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
    verdicts.append((f'at least {PAIRS} pairs in every adoption ratio (least {R.least["gate"]})',
                     R.least['gate'] >= PAIRS))
    print(f'The off arm\'s ratios rest on at least {R.least["off"]} pairs; the off-arm rule sets '
          'no floor.\n')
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
    m.add_argument('--team', required=True)
    m.add_argument('--repetitions', type=int, default=11)
    m.add_argument('--mode', default='dev')
    m.add_argument('--job', default='1655-pinned')
    m.add_argument('--part', choices=('all', 'guard'), default='all')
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
