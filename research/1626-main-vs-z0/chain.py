#!/usr/bin/env python3
"""The chain read for #1626: Z0, `main` after each merge that touched the build, and the fix.

    chain.py manifest --inputs FIELD=DIR... --agent ID --arm NAME=COMMIT=BINARY[=incremental]...
                      [--rows FIELD/ROW...] [--repetitions N] [--job LABEL] > manifest.json
    chain.py extract JOB_DIR... records.jsonl.gz
    chain.py tables records.jsonl.gz
    chain.py callsites BINARY...

Every arm is `m34_matrix --engine adaptive` at one worker with default arguments, so no switch is
on in any of them. `FIELD=DIR` holds `<row>/record.json`. The rows are the off-arm rule's six
(`research/1602-main-vs-z0/chain.py`) and two at 2^64 - 59. The first `--arm` is the baseline
every ratio is taken against: the median of the per-repetition ratios, above 1 slower, with a
paired-bootstrap 95% interval over the repetitions both arms completed unflagged.

`callsites` counts, by variable count, the signature engine's call sites of the out-of-line
monomial product, quotient and signature mask in a binary (`objdump -d -C`): the inlining the
regression is.
"""
import argparse
import collections
import gzip
import hashlib
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve()
sys.path.insert(0, str(HERE.parents[2] / 'tools'))
sys.path.insert(0, str(HERE.parents[1] / '1573-m38-integration'))
import bench_stats  # noqa: E402
import tables as m38i  # noqa: E402

ROWS = (('babybear', 'noon-10'), ('babybear', 'noon-9'), ('babybear', 'gen-chandrasekhar-h-12'),
        ('babybear', 'katsura-12'), ('babybear', 'eco-12'), ('babybear', 'mq-full-11-s0'),
        ('w59', 'noon-9'), ('w59', 'gen-chandrasekhar-h-11'))
LIMIT = 1.01
SEED = 1626
CALLEES = (('product', re.compile(r'Monomial<(\d+)> as core::ops::arith::Mul>::mul$')),
           ('quotient', re.compile(r'Monomial<(\d+)>>::checked_div$')),
           ('mask', re.compile(r'sigf4::signature::mask::<(\d+)>$')))


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def arm(spec):
    name, commit, binary, *mode = spec.split('=')
    # `incremental` is the build #1607's arms had: the workstation's `CARGO_INCREMENTAL=1`.
    incremental = int(mode == ['incremental'])
    return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                build=dict(profile='release',
                           flags='thin LTO, codegen-units 16 (Cargo.toml), '
                                 f'CARGO_INCREMENTAL={incremental}',
                           recipe=f'git archive {commit} | tar -x; '
                                  f'CARGO_INCREMENTAL={incremental} '
                                  'cargo build --release --locked --example m34_matrix'),
                argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers', '{workers}',
                      '--wall-s', '300', '--engine', 'adaptive'],
                workers=[1], library='zeebra')


def manifest(a):
    inputs = dict(spec.split('=') for spec in a.inputs)
    instances = []
    for field, row in (spec.split('/') for spec in a.rows):
        record = pathlib.Path(inputs[field]) / row / 'record.json'
        instances.append(dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='dev',
        context=dict(issue=1626, agent=a.agent, job=a.job),
        arms=[arm(spec) for spec in a.arm], instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def ratio(records, field, row, num, den):
    """`num ÷ den` over the repetitions both arms completed unflagged, and how many those are."""
    def by_rep(name):
        return {r['rep']: r['ns'] for r in records
                if (r['field'], r['row'], r['arm']) == (field, row, name)
                and r['complete'] and not r['flagged'] and r['ns']}
    a, b = by_rep(num), by_rep(den)
    common = sorted(set(a) & set(b))
    if len(common) < 3:
        return None, len(common)
    ci = bench_stats.paired_ratio(bench_stats.paired_ratios({k: a[k] for k in common},
                                                           {k: b[k] for k in common}),
                                  seed=f'{SEED}/{field}/{row}/{num}/{den}')
    return ci, len(common)


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for read in dict.fromkeys(r['read'] for r in records):
        mine = [r for r in records if r['read'] == read]
        arms = list(dict.fromkeys(r['arm'] for r in mine))
        rows = list(dict.fromkeys((r['field'], r['row']) for r in mine))
        base = arms[0]
        flagged = sum(r['flagged'] for r in mine)
        void = any(r['session_void'] for r in mine)
        print(f'## `{read}`: each arm ÷ `{base}`, above 1 slower\n')
        print(f'{len(mine)} attempts, {flagged} flagged and left out; job `{mine[0]["job"]}`; '
              f'session {"VOID" if void else "not void"}.\n')
        print('| Row | ' + f'`{base}` (s) | ' + ' | '.join(f'`{a}`' for a in arms[1:]) + ' |')
        print('|---|--:|' + '--:|' * (len(arms) - 1))
        above = collections.defaultdict(list)
        for field, row in rows:
            cells = []
            for a in arms[1:]:
                ci, n = ratio(mine, field, row, a, base)
                cells.append('–' if ci is None
                             else f'{ci.median:.3f} ({ci.lo:.3f}–{ci.hi:.3f}), {n}')
                if ci is not None and ci.lo > LIMIT:
                    above[a].append(f'{field}/{row}')
            seconds = sorted(r['ns'] / 1e9 for r in mine
                             if (r['field'], r['row'], r['arm']) == (field, row, base)
                             and r['complete'] and not r['flagged'] and r['ns'])
            median = seconds[len(seconds) // 2] if seconds else float('nan')
            print(f'| {field}/{row} | {median:.3f} | ' + ' | '.join(cells) + ' |')
        digests = {key: {r['digest'] for r in mine
                         if (r['field'], r['row']) == key and r['complete']} for key in rows}
        same = all(len(d) == 1 for d in digests.values())
        print(f'\nBasis digests: {"equal across arms on every row" if same else "DIFFER"}.\n')
        print(f'Rows whose interval lies wholly above {LIMIT}:\n')
        for a in arms[1:]:
            print(f'- `{a}`: {", ".join(above[a]) or "none"}')
        print()


def callsites(binaries):
    for binary in binaries:
        proc = subprocess.Popen(
            ['objdump', '-d', '-C', '--no-show-raw-insn', '-j', '.text', binary],
            stdout=subprocess.PIPE, text=True, errors='replace')
        head = re.compile(r'^[0-9a-f]+ <(.*)>:$')
        call = re.compile(r'\s(?:call|jmp)\s+[0-9a-f]+ <(.*)>$')
        sites = {name: collections.Counter() for name, _ in CALLEES}
        current = ''
        for line in proc.stdout:
            line = line.rstrip()
            m = head.match(line)
            if m:
                current = m.group(1)
                continue
            m = call.search(line)
            if not m or 'grobner::sigf4::' not in current or m.group(1) == current:
                continue
            for name, pattern in CALLEES:
                hit = pattern.search(m.group(1))
                if hit:
                    sites[name][int(hit.group(1))] += 1
        print(f'{pathlib.Path(binary).name} {sha(binary)[:16]}')
        for name, _ in CALLEES:
            shapes = ', '.join(f'{n}: {k}' for n, k in sorted(sites[name].items()))
            print(f'  {name}: {shapes or "none"}')


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', action='append', required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--arm', action='append', required=True)
    m.add_argument('--rows', nargs='+', default=['/'.join(row) for row in ROWS])
    m.add_argument('--repetitions', type=int, default=10)
    m.add_argument('--job', default='1626-chain')
    e = sub.add_parser('extract')
    e.add_argument('paths', nargs='+')
    t = sub.add_parser('tables')
    t.add_argument('records')
    c = sub.add_parser('callsites')
    c.add_argument('binaries', nargs='+')
    a = p.parse_args()
    if a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        m38i.extract(a.paths[:-1], a.paths[-1])
    elif a.cmd == 'tables':
        tables(a.records)
    else:
        callsites(a.binaries)


if __name__ == '__main__':
    main()
