#!/usr/bin/env python3
"""The bench reads for M40 package P, the band in the parallel cascade (#1641).

    read.py inputs   --catalog FILE --inputs DIR
    read.py manifest off-arm  --inputs DIR --z0 BIN --p BIN --p-commit HASH --agent ID
    read.py manifest adoption --inputs DIR --z0 BIN --p BIN --p-commit HASH --agent ID
    read.py manifest corrective --inputs DIR --z0 BIN --p BIN --p-commit HASH --agent ID
    read.py extract  JOB_DIR... records.jsonl.gz
    read.py tables   records.jsonl.gz

`off-arm` is the off-arm rule's read (plan §6): P's binary with default arguments against Z0 at
one worker on the six BabyBear rows of `../1602-main-vs-z0/chain.py`. `adoption` is the pinned
read: Z0, P with `--no-band-cascade` and P with `--band-cascade` at 1, 8 and 16 workers on the
kernel rows at 2³¹ − 1 and at KoalaBear, so the switch's effect is read from one binary and the
gate's ratios against Z0 come from the same job. `corrective` is the same job on a `main` where
package E keeps the cascade's rows and S's parallel symbolic stage is on (the corrective
iteration, the note's §7): its gate is read off ÷ on, so that it credits the band alone, and Z0
is the guard's baseline only. `inputs` writes one `record.json` a row from a
catalog `m34_matrix --catalog` reads.

A ratio is the median of the per-repetition ratios with a paired-bootstrap 95% interval. Flagged
attempts are excluded.
"""
import argparse
import collections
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

Z0 = 'ddee84183bb01b738ca922fa1ab595e00b0eeece'
OFF_FIELD = 'babybear'
OFF_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12', 'mq-full-11-s0')
FIELDS = ('m31', 'koalabear')
KERNEL = ('eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9')
WORKERS = (1, 8, 16)
SEED = 'm40-p'
BAR = 1.10
GUARD = 1.02


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def inputs(a):
    catalog = {r['id']: r for r in json.loads(a.catalog.read_text())}
    for field, rows in ((OFF_FIELD, OFF_ROWS), *((f, KERNEL) for f in FIELDS)):
        for row in rows:
            out = a.inputs / field / row
            out.mkdir(parents=True, exist_ok=True)
            (out / 'record.json').write_text(json.dumps([catalog[f'{row}@{field}']]) + '\n')


def arm(name, commit, binary, workers, flags=()):
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive', *flags],
                workers=list(workers), library='zeebra')


def instance(root, field, row):
    record = root / field / row / 'record.json'
    return dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                inputs=dict(record=dict(path=str(record), sha256=sha(record))))


def manifest(a):
    if a.read == 'off-arm':
        workers = [1]
        arms = [arm('z0', Z0, a.z0, workers), arm('p-off', a.p_commit, a.p, workers)]
        instances = [instance(a.inputs, OFF_FIELD, row) for row in OFF_ROWS]
        repetitions = a.repetitions or 7
    else:
        workers = list(WORKERS)
        arms = [arm('z0', Z0, a.z0, workers),
                arm('p-off', a.p_commit, a.p, workers, ('--no-band-cascade',)),
                arm('p-on', a.p_commit, a.p, workers, ('--band-cascade',))]
        instances = [instance(a.inputs, f, row) for f in FIELDS for row in KERNEL]
        repetitions = a.repetitions or 5
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1641, agent=a.agent, job=a.job or f'm40-p-{a.read}'),
        arms=arms, instances=instances,
        run=dict(workers=workers, cpus='8-23', repetitions=repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def ratio(ok, read, field, row, num, den, workers):
    """Paired interval of `num ÷ den`, or `None` when either arm has fewer than three reads."""
    a = {r['rep']: r['ns'] for r in ok[(read, field, row, num, workers)]}
    b = {r['rep']: r['ns'] for r in ok[(read, field, row, den, workers)]}
    if len(set(a) & set(b)) < 3:
        return None
    return bench_stats.paired_ratio(bench_stats.paired_ratios(a, b),
                                    seed=f'{SEED}/{read}/{field}/{row}/{num}/{den}/{workers}')


def cell(ci):
    return '–' if ci is None else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f})'


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for read in dict.fromkeys(r['read'] for r in records):
        mine = [r for r in records if r['read'] == read]
        ok = collections.defaultdict(list)
        for r in mine:
            if not r['flagged'] and r['complete'] and r['ns'] is not None:
                ok[(read, r['field'], r['row'], r['arm'], r['workers'])].append(r)
        cells = list(dict.fromkeys((r['field'], r['row']) for r in mine))
        counts = sorted({r['workers'] for r in mine})
        print(f'## `{read}`\n')
        print(f'Job `{mine[0]["job"]}`: {len(mine)} attempts, '
              f'{sum(not r["complete"] for r in mine)} incomplete, '
              f'{sum(r["flagged"] for r in mine)} flagged and excluded; '
              f'session {"VOID" if mine[0]["session_void"] else "not void"}.\n')
        by = collections.defaultdict(set)
        for r in mine:
            if r['complete']:
                by[(r['field'], r['row'])].add(r['digest'])
        same = all(len(d) == 1 for d in by.values()) and len(by) == len(cells)
        print(f'Basis digests: {"equal across arms and worker counts on every row" if same else "DIFFER"}.\n')
        if 'off-arm' in read:
            off_arm(ok, read, cells)
        else:
            adoption(ok, read, cells, counts)


def off_arm(ok, read, cells):
    print('| Row | `z0` (s) | `p-off` ÷ `z0` (95%) | Interval wholly above 1.01 |')
    print('|---|--:|--:|---|')
    worst = False
    for field, row in cells:
        ci = ratio(ok, read, field, row, 'p-off', 'z0', 1)
        base = [r['ns'] / 1e9 for r in ok[(read, field, row, 'z0', 1)]]
        above = ci is not None and ci.lo > 1.01
        worst |= above
        print(f'| {row} | {statistics.median(base):.3f} | {cell(ci)} | {"yes" if above else "no"} |')
    print(f'\nOff-arm rule: **{"FAIL" if worst else "pass"}**.\n')


def adoption(ok, read, cells, counts):
    for num, den, what in (('z0', 'p-on', 'speedup of the band over Z0'),
                           ('p-off', 'p-on', 'speedup of the band over its own off arm'),
                           ('p-off', 'z0', 'the off arm against Z0, above 1 is slower'),
                           ('p-on', 'z0', 'the band against Z0, above 1 is slower')):
        print(f'### `{num}` ÷ `{den}`: {what}\n')
        print('| Field | Row | ' + ' | '.join(f'{w} workers' for w in counts) + ' |')
        print('|---|---|' + '--:|' * len(counts))
        for field, row in cells:
            print(f'| {field} | {row} | '
                  + ' | '.join(cell(ratio(ok, read, field, row, num, den, w)) for w in counts)
                  + ' |')
        print()
    print('### Seconds, median\n')
    print('| Field | Row | Workers | `z0` | `p-off` | `p-on` |')
    print('|---|---|--:|--:|--:|--:|')
    for field, row in cells:
        for w in counts:
            s = [statistics.median([r['ns'] / 1e9 for r in ok[(read, field, row, a, w)]] or [math.nan])
                 for a in ('z0', 'p-off', 'p-on')]
            print(f'| {field} | {row} | {w} | ' + ' | '.join(f'{x:.3f}' for x in s) + ' |')
    gate_num = 'p-off' if 'corrective' in read else 'z0'
    print('\n### The gate\n')
    print(f'A family passes when the geometric mean of its read rows is at least {BAR:.2f} and no '
          'read row is below 1.00. One row a family is read, so the mean is the row.\n')
    print(f'| Field | Family | `{gate_num}` ÷ `p-on`, 8 workers | Passes |')
    print('|---|---|--:|---|')
    passed = collections.defaultdict(int)
    for field in dict.fromkeys(f for f, _ in cells):
        fam = collections.defaultdict(list)
        for f, row in cells:
            ci = ratio(ok, read, f, row, gate_num, 'p-on', 8)
            if f == field and ci is not None:
                fam[m38i.family(row)].append(ci.median)
        for name, values in fam.items():
            good = geo(values) >= BAR and min(values) >= 1.0
            passed[field] += good
            print(f'| {field} | {name} | {geo(values):.3f} | {"yes" if good else "no"} |')
    slow = []
    for field, row in cells:
        for w in counts:
            ci = ratio(ok, read, field, row, 'p-on', 'z0', w)
            if ci is not None and ci.median > GUARD:
                slow.append(f'{field}/{row} at {w} ({ci.median:.3f})')
    print(f'\nFamilies passing: ' + ', '.join(f'{f} {n}' for f, n in passed.items())
          + f'. Rows slower than {GUARD:.2f}× of Z0 with the band on: '
          + (', '.join(slow) if slow else 'none') + '.\n')
    ok_gate = all(passed[f] >= 2 for f in dict.fromkeys(f for f, _ in cells)) and not slow
    print(f"P's adoption gate: **{'met' if ok_gate else 'NOT met'}**.\n")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('--catalog', type=pathlib.Path, required=True)
    i.add_argument('--inputs', type=pathlib.Path, required=True)
    m = sub.add_parser('manifest')
    m.add_argument('read', choices=('off-arm', 'adoption', 'corrective'))
    m.add_argument('--inputs', type=pathlib.Path, required=True)
    m.add_argument('--z0', required=True)
    m.add_argument('--p', required=True)
    m.add_argument('--p-commit', required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--repetitions', type=int)
    m.add_argument('--job')
    e = sub.add_parser('extract')
    e.add_argument('paths', nargs='+')
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'inputs':
        inputs(a)
    elif a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        m38i.extract(a.paths[:-1], a.paths[-1])
    else:
        tables(a.records)


if __name__ == '__main__':
    main()
