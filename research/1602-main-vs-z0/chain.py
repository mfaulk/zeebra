#!/usr/bin/env python3
"""The chain read for #1602: Z0, `main` after each M38 switch merge, and `main`, as paired arms.

    chain.py manifest --inputs DIR --agent ID --arm NAME=COMMIT=BINARY... [--rows ROW...]
    chain.py extract JOB_DIR... records.jsonl.gz
    chain.py tables records.jsonl.gz

Every arm is `m34_matrix --engine adaptive` at one worker with default arguments, so no M38 switch
is on in any of them. `--inputs` holds `babybear/<row>/record.json` as #1573's manifest wrote it.
The first `--arm` is the baseline every ratio is taken against. A ratio is the median of the
per-repetition ratios with a paired-bootstrap 95% interval.
"""
import argparse
import gzip
import hashlib
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
sys.path.insert(0, str(HERE.parents[1] / '1573-m38-integration'))
import bench_stats  # noqa: E402
import tables as m38i  # noqa: E402

FIELD = 'babybear'
ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12', 'mq-full-11-s0')


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(spec):
    name, commit, binary = spec.split('=')
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                           recipe=f'git archive {commit} | tar -x; '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive'],
                workers=[1], library='zeebra')


def manifest(a):
    instances = []
    for row in a.rows:
        record = a.inputs / FIELD / row / 'record.json'
        instances.append(dict(name=f'{FIELD}/{row}', params=dict(id=f'{row}@{FIELD}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1602, agent=a.agent, job=a.job),
        arms=[arm(spec) for spec in a.arm], instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for read in dict.fromkeys(r['read'] for r in records):
        mine = [r for r in records if r['read'] == read]
        R = m38i.Records(mine)
        arms = list(dict.fromkeys(r['arm'] for r in mine))
        rows = list(dict.fromkeys(r['row'] for r in mine))
        base = arms[0]
        flagged = sum(r['flagged'] for r in mine)
        print(f'## `{read}`: each arm ÷ `{base}`\n')
        print(f'{len(mine)} attempts, {flagged} flagged; job `{mine[0]["job"]}`.\n')
        print('| Row | ' + f'`{base}` (s) | ' + ' | '.join(f'`{a}`' for a in arms[1:]) + ' |')
        print('|---|--:|' + '--:|' * (len(arms) - 1))
        for row in rows:
            cells = []
            for a in arms[1:]:
                ci, _ = m38i.row_ratio(R, row, a, base, read=read)
                cells.append('–' if ci is None else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f})')
            print(f'| {row} | {m38i.show(R.seconds(read, row, base, 1), 3)} | '
                  + ' | '.join(cells) + ' |')
        digests = {row: {r['digest'] for r in mine if r['row'] == row and r['complete']}
                   for row in rows}
        same = all(len(d) == 1 for d in digests.values())
        print(f'\nBasis digests: {"equal across arms on every row" if same else "DIFFER"}.\n')


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', type=pathlib.Path, required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--arm', action='append', required=True)
    m.add_argument('--rows', nargs='+', default=list(ROWS))
    m.add_argument('--repetitions', type=int, default=7)
    m.add_argument('--mode', default='dev')
    m.add_argument('--job', default='1602-chain')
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
