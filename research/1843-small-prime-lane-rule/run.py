#!/usr/bin/env python3
"""#1843: the small-prime lane under #1123's entry rule and under the reuse rule, on the laptop.

    run.py inputs STUDY OUTPUT [--gamba DIR] [--qualify BIN] [--set NAME ...]
    run.py time MATRIX OUTPUT RECORDS --set NAME [--arm A ...] [--workers 1] [--repetitions 3]
        [--stages] [--engine adaptive|sig] [--row ID ...]

`inputs` writes one `corpus-instance-v1` catalog per row under OUTPUT/inputs/, from
`sig_f4_study --generate` (STUDY, built with `research-sigf4`) or, for the two MinRank rows, the
gamba fixtures at `GAMBA_REVISION` (GPL-3.0, read from `--gamba`, never committed).

`time` runs `m34_matrix --engine adaptive --memory-ceiling 24G` (MATRIX, built without research
features) on each row of a set, once per arm and repetition, the arm order rotated by repetition,
and appends one JSON line per attempt to RECORDS. Every attempt of a row must return one basis
digest. `--stages` adds the signature engine's counters (products, targets, batches, lane
batches) to the reply and its stage clocks cost time, so such a file is a count, not a timing.
Peak RSS is `/usr/bin/time`'s (`-l` on macOS, `-v` on Linux). Laptop clocks are development figures. `--engine sig` with a
MATRIX built with `research-sigf4-split` is the count pass: the forced signature route, whose
reply carries `lane_batches`, the work counters and the per-batch split log (entries, products).

Arms:
- `field`: the default (no small lane);
- `lane`: `--lane16`, the lane on every batch (#945);
- `entries`: `--lane16 --lane-min-entries 100000`, #1123's frozen rule;
- `reuseN`: `--lane16 --lane16-min-reuse N`, the 31-bit lane's reuse rule (#1273) at threshold N;
- any arm with `+ir` appended: the same with `--interreduction-lane` (#1840).
"""
import argparse
import json
from pathlib import Path
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import campaign_record  # noqa: E402
from research_records import sha256_file  # noqa: E402

GAMBA_REVISION = 'f18c2db3a288f20f63f752b44e0171cf1cb86163'
GAMBA_SHA256 = {
    'minrank_d_3_p_2_q_7_r_2-15.txt':
        '1e55fd15f4828367ec0a3006958f01c369a27326a1ed481b14549e957dc40d2e',
    'minrank_d_3_p_2_q_8_r_2-15.txt':
        'f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646',
}

# #1123's rows, development and held-out alike: all of them are development data now.
REPRO = ([f'mq-dense-15-s15@{f}' for f in ('gf31', 'gf32003')]
         + [f'{r}@{f}' for r in ('katsura-8', 'cyclic-6', 'mq-random-10-s10') for f in ('gf31', 'gf32003')]
         + ['noon-6@gf32003']
         + [f'mq-dense-16-s16@{f}' for f in ('gf31', 'gf32003', 'gf7681')]
         + [f'{r}@{f}' for r in ('katsura-7', 'katsura-9', 'cyclic-7', 'noon-7', 'noon-8', 'eco-8',
                                 'mq-random-9-s9', 'mq-random-11-s11') for f in ('gf32003', 'gf7681')])
# Held out from the rule: the M35 small-prime panel's families at GF(32003), the panel's
# development field (`research/1351-small-prime-panel/panel.json`), and #1787's rows.
# The panel's own rungs are Katsura-11/12, Eco-12/13, Cyclic-7/8, Noon-8/9 and mq-full-11/12-s0
# (Cyclic-7 and Noon-8 are in REPRO); Chandrasekhar-H has no generator here. The rungs below them
# are added as unseen scales. `mq-full` rows come from `m33_qualify --input-only` (`--qualify`).
PANEL = ['katsura-10@gf32003', 'katsura-11@gf32003', 'katsura-12@gf32003', 'eco-10@gf32003',
         'eco-11@gf32003', 'eco-12@gf32003', 'eco-13@gf32003', 'cyclic-8@gf32003', 'noon-9@gf32003',
         'mq-random-12-s12@gf32003', 'mq-full-11-s0@gf32003', 'mq-full-12-s0@gf32003']
QUALIFY = ('mq-full-',)
GAP = ['mq-dense-18-s18@gf31', 'mq-dense-20-s20@gf31',
       'gamba-minrank_d_3_p_2_q_7_r_2@gf32003', 'gamba-minrank_d_3_p_2_q_8_r_2@gf32003']
L = ['mq-dense-16-s16@gf31', 'mq-dense-18-s18@gf31', 'gamba-minrank_d_3_p_2_q_7_r_2@gf32003',
     'noon-6@gf32003', 'noon-7@gf32003', 'noon-8@gf32003']
SETS = {'repro': REPRO, 'panel': PANEL, 'gap': GAP, 'l': L}

ARMS = {'field': [], 'lane': ['--lane16'], 'entries': ['--lane16', '--lane-min-entries', '100000']}
REUSE = re.compile(r'reuse(\d+)')
RSS = re.compile(r'^\s*(\d+)\s+maximum resident set size', re.M)
RSS_KB = re.compile(r'Maximum resident set size \(kbytes\): (\d+)')


def flags(arm):
    if arm.endswith('+ir'):
        return [*flags(arm.removesuffix('+ir')), '--interreduction-lane']
    if arm in ARMS:
        return ARMS[arm]
    m = REUSE.fullmatch(arm)
    if not m:
        raise ValueError(f'{arm}: not an arm')
    return ['--lane16', '--lane16-min-reuse', m[1]]


def row_dir(output, row):
    return output / 'inputs' / row.replace('@', '_at_')


def write_inputs(a):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    for name in a.set or SETS:
        for row in SETS[name]:
            d = row_dir(a.output, row)
            if (d / 'catalog.json').exists():
                continue
            d.mkdir(parents=True, exist_ok=True)
            stem, field = row.split('@')
            if stem.startswith('gamba-'):
                fixture = stem.removeprefix('gamba-') + '-15.txt'
                path = a.gamba / fixture
                if sha256_file(path) != GAMBA_SHA256[fixture]:
                    raise ValueError(f'{path}: not the admitted fixture')
                record = campaign_record.gamba_record(path.read_bytes(), fixture, GAMBA_REVISION)
            else:
                qualify = stem.startswith(QUALIFY)
                if qualify and a.qualify is None:
                    raise SystemExit(f'{row}: needs --qualify BIN')
                argv = ([a.qualify, '--field', field, '--name', stem, '--input-only'] if qualify else
                        [a.study, '--generate', '--engine', 'f4', '--field', field, '--name', stem,
                         '--input-only'])
                lines = subprocess.run([str(x) for x in argv], cwd=ROOT, check=True, capture_output=True,
                                       text=True, timeout=600).stdout.splitlines()
                record = campaign_record.record(json.loads(lines[-1]),
                                                'm33_qualify' if qualify else 'sig_f4_study', revision)
            (d / 'catalog.json').write_text(json.dumps([record]) + '\n')
            print(row, record['id'], len(record['variables']), len(record['equations']), flush=True)


def attempt(argv, timeout):
    linux = platform.system() == 'Linux'
    done = subprocess.run(['/usr/bin/time', '-v' if linux else '-l', *map(str, argv)], cwd=ROOT,
                          capture_output=True, text=True, timeout=timeout, check=True)
    if linux:
        rss = RSS_KB.search(done.stderr)
        return json.loads(done.stdout.strip().splitlines()[-1]), int(rss.group(1)) * 1024 if rss else None
    rss = RSS.search(done.stderr)
    return json.loads(done.stdout.strip().splitlines()[-1]), int(rss.group(1)) if rss else None


def time_rows(a):
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    a.records.parent.mkdir(parents=True, exist_ok=True)
    out = a.records.open('a')
    out.write(json.dumps(dict(header=True, zeebra_revision=revision, platform=platform.platform(),
                              stages=a.stages, engine=a.engine, matrix_sha256=sha256_file(a.matrix))) + '\n')
    arms = a.arm or ['field', 'lane', 'entries', 'reuse4']
    rows = a.row or [r for name in a.set for r in SETS[name]]
    digests = {}
    for workers in [int(w) for w in a.workers.split(',')]:
        for rep in range(a.repetitions):
            order = arms[rep % len(arms):] + arms[:rep % len(arms)]
            for row in rows:
                catalog = row_dir(a.output, row) / 'catalog.json'
                record_id = json.loads(catalog.read_text())[0]['id']
                for arm in order:
                    argv = [a.matrix.resolve(), '--catalog', catalog, '--id', record_id,
                            '--engine', a.engine, '--workers', str(workers),
                            '--wall-s', str(a.wall_s), '--memory-ceiling', '24G', *flags(arm)]
                    if a.stages:
                        argv.append('--stages')
                    reply, rss = attempt(argv, a.wall_s + 120)
                    if reply.get('status') != 'complete':
                        raise ValueError(f'{row} {arm} t{workers}: {reply.get("status")} {reply.get("error")}')
                    digest = digests.setdefault(row, reply['basis_sha256'])
                    if reply['basis_sha256'] != digest:
                        raise ValueError(f'{row} {arm} t{workers}: basis {reply["basis_sha256"]} != {digest}')
                    out.write(json.dumps(dict(row=row, arm=arm, workers=workers, repetition=rep,
                                              call_ns=reply['call_ns'], peak_rss_bytes=rss,
                                              reply=reply)) + '\n')
                    out.flush()
                    print(row, arm, workers, rep, f'{reply["call_ns"] / 1e9:.4f}', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    i = sub.add_parser('inputs')
    i.add_argument('study', type=Path)
    i.add_argument('output', type=Path)
    i.add_argument('--gamba', type=Path)
    i.add_argument('--qualify', type=Path, help='m33_qualify, for the mq-full rows')
    i.add_argument('--set', action='append', choices=sorted(SETS))
    t = sub.add_parser('time')
    t.add_argument('matrix', type=Path)
    t.add_argument('output', type=Path)
    t.add_argument('records', type=Path)
    t.add_argument('--set', action='append', choices=sorted(SETS), default=[])
    t.add_argument('--row', action='append')
    t.add_argument('--arm', action='append')
    t.add_argument('--workers', default='1')
    t.add_argument('--repetitions', type=int, default=3)
    t.add_argument('--stages', action='store_true')
    t.add_argument('--engine', default='adaptive', choices=('adaptive', 'sig'))
    t.add_argument('--wall-s', type=int, default=1200)
    a = p.parse_args()
    {'inputs': write_inputs, 'time': time_rows}[a.cmd](a)


if __name__ == '__main__':
    main()
