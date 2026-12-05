#!/usr/bin/env python3
"""M39 package U, stage 2 (#1608): the off-arm read and the pinned read of `SigF4Options::row_reuse`.

    pinned.py manifest offarm --z0 COMMIT=BINARY --plain COMMIT=BINARY --agent ID \\
                              --inputs DIR [--repetitions N] [--mode MODE] > manifest-offarm.json
    pinned.py manifest pinned --z0 COMMIT=BINARY --sig COMMIT=BINARY --agent ID \\
                              --inputs DIR [--repetitions N] [--mode MODE] > manifest-pinned.json
    pinned.py extract JOB_DIR records.jsonl.gz
    pinned.py tables offarm|pinned records.jsonl.gz

Off-arm read. `z0` is the frozen baseline binary and `off` the switch commit's own build, both
with no features and both `m34_matrix --engine adaptive`, so the switch is off in each. Rows: the
six of `research/1602-main-vs-z0/chain.py`, at its field (`--inputs` holds `babybear/<row>`).

Pinned read. `z0` as above; `reuse` and `reuse-pk` are the switch commit built with
`--features research-sigf4`, `--engine sig --stages --row-reuse` without and with `--packed-keys`.
The dispatcher does not carry the switch, so the candidate arms run the forced signature engine.
Rows: Katsura-12 and 13, dense MQ 11 and 12 and Noon-9 at 2^31 - 1 (`--inputs` holds
`m31/<row>`), and Katsura-12, dense MQ-11 and Eco-12 at 2^64 - 59 (`w59/<row>`): the two families
the re-read had nearest the bar, in as many repetitions as the hour allows.

Rules, fixed here before either job was submitted (plan §6):

- A time is the in-process `call_ns` of an attempt that completed and was not flagged. A ratio is
  the median of per-repetition ratios with a paired percentile bootstrap
  (`tools/bench_stats.paired_ratio`).
- Off-arm rule: `off ÷ z0` in seconds a row; the switch merges only if no row's interval lies
  wholly above 1.01.
- Adoption, per configuration (`reuse`, `reuse-pk`), all of:
  speed: `z0 ÷ arm` at 1.05 or more on two families at 2^31 - 1, a family passing when the
  geometric mean of its rows' median speedups reaches the bar and no row's is below 1.00;
  64-bit guard: no 2^64 - 59 row's `arm ÷ z0` above 1.02;
  digests equal to `z0`'s on every row;
  memory: the median `call_peak_rss_bytes` within 1.10 of `z0`'s on every row.
  All four: adopt. A cell with fewer than nine clean pairs is insufficient evidence, and a
  configuration that needs it is deferred. A valid read that misses the speed bar or the 64-bit
  guard: reject. Memory alone missing: defer.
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

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

OFFARM_ROWS = ('noon-10', 'noon-9', 'gen-chandrasekhar-h-12', 'katsura-12', 'eco-12',
               'mq-full-11-s0')
PINNED_ROWS = {'m31': ('katsura-12', 'katsura-13', 'mq-full-11-s0', 'mq-full-12-s0', 'noon-9'),
               'w59': ('katsura-12', 'mq-full-11-s0', 'eco-12')}
FAMILY = {'gen-chandrasekhar-h': 'Chandrasekhar-H', 'katsura': 'Katsura', 'eco': 'Eco',
          'mq-full': 'dense MQ', 'noon': 'Noon'}
CONFIGS = {'reuse': ['--row-reuse'], 'reuse-pk': ['--row-reuse', '--packed-keys']}
BAR, GUARD, MEMORY, OFF_ARM, PAIRS = 1.05, 1.02, 1.10, 1.01, 9
SEED = '1608-pinned'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def family(row):
    return next(v for k, v in FAMILY.items() if row.split('/')[1].startswith(k))


def manifest(a):
    def arm(name, spec, features, argv):
        commit, binary = spec.split('=')
        build = f'cargo build --release --locked{features} --example m34_matrix'
        return dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                    build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                               recipe=f'git archive {commit} | tar -x; {build}'),
                    argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers',
                          '{workers}', '--wall-s', '300', *argv],
                    workers=[1], library='zeebra')

    arms = [arm('z0', a.z0, '', ['--engine', 'adaptive'])]
    if a.kind == 'offarm':
        arms.append(arm('off', a.plain, '', ['--engine', 'adaptive']))
        rows = [('babybear', row) for row in OFFARM_ROWS]
    else:
        arms += [arm(name, a.sig, ' --features research-sigf4', ['--engine', 'sig', '--stages', *flags])
                 for name, flags in CONFIGS.items()]
        rows = [(field, row) for field, names in PINNED_ROWS.items() for row in names]
    instances = []
    for field, row in rows:
        record = a.inputs / field / row / 'record.json'
        instances.append(dict(name=f'{field}/{row}', params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1608, agent=a.agent, job=f'1608-{a.kind}'),
        arms=arms, instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=a.mode_wait,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def extract(job, out):
    job = job.rstrip('/')
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged, void = {}, None
    for r in rows:
        if r['kind'] == 'stop':
            verdict = r['values'].get('contamination', {})
            flagged.update(verdict.get('flagged', {}))
            void = verdict.get('void', void)
    verdict = {r['exit_digest']: (r['details']['attempt_id'], r['status'])
               for r in rows if r['kind'] == 'verdict'}
    with gzip.open(out, 'wt') as sink:
        for e in (r for r in rows if r['kind'] == 'exit'):
            c, m = e['cell'], e['metadata']
            attempt, status = verdict.get(e['digest'], (None, None))
            try:
                text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
                rec = json.loads(text.splitlines()[-1])
            except (OSError, ValueError, IndexError):
                rec = {}
            sink.write(json.dumps(dict(
                job=pathlib.Path(job).name, session_void=void, row=c['instance'],
                arm=c['arm'], rep=c['rep'], attempt=attempt, harness=status,
                flagged=attempt in flagged,
                flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                       for reason in flagged.get(attempt, [])],
                khz=(m.get('perf') or {}).get('effective_khz'),
                at=(m.get('before') or {}).get('at'), end=(m.get('after') or {}).get('at'),
                ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                complete=rec.get('status') == 'complete', route=rec.get('route'),
                counters=rec.get('counters'), row_reuse=rec.get('row_reuse'),
                call_peak_rss_bytes=rec.get('call_peak_rss_bytes')), sort_keys=True) + '\n')


class Read:
    def __init__(self, records):
        self.all = records
        self.rows = list(dict.fromkeys(r['row'] for r in records))
        self.ok = collections.defaultdict(dict)
        for r in records:
            if not r['flagged'] and r['complete'] and r['ns'] is not None:
                self.ok[(r['row'], r['arm'])][r['rep']] = r

    def seconds(self, row, arm):
        return {rep: r['ns'] / 1e9 for rep, r in self.ok.get((row, arm), {}).items()}

    def median(self, row, arm, get):
        v = [get(r) for r in self.ok.get((row, arm), {}).values() if get(r) is not None]
        return statistics.median(v) if v else None

    def ratio(self, row, top, bottom):
        """`top ÷ bottom` in seconds per repetition: the interval, or None with no pair."""
        ratios = bench_stats.paired_ratios(self.seconds(row, top), self.seconds(row, bottom))
        if not ratios:
            return None
        return bench_stats.paired_ratio(ratios, seed=f'{SEED}/{row}/{top}/{bottom}')


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def cell(ci):
    return '–' if ci is None else f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}]'


def session(records, out):
    flags = collections.Counter(f for r in records for f in r['flags'])
    out(f"Job `{records[0]['job']}`: {len(records)} attempts, "
        f"{sum(r['complete'] for r in records)} completed, "
        f"{sum(r['flagged'] for r in records)} flagged "
        f"({'; '.join(f'{k} ×{v}' for k, v in flags.most_common()) or 'none'}); "
        f"void: {records[0]['session_void']}. First attempt {min(r['at'] for r in records)}, "
        f"last ended {max(r['end'] for r in records)}.\n")


def digests(R, out):
    bad = [row for row in R.rows
           if len({r['digest'] for r in R.all if r['row'] == row and r['complete']}) != 1]
    out('Basis digests: ' + ('one a row across every arm.' if not bad
                             else f'**DIFFER** on {", ".join(bad)}.') + '\n')
    return not bad


def offarm(records, out):
    R = Read(records)
    out('## Off-arm read: the switch commit with the switch off against Z0\n')
    session(records, out)
    out(f'| Row | `z0` (s) | `off ÷ z0` [95%] | pairs | Wholly above {OFF_ARM:.2f} |')
    out('|---|--:|---|--:|---|')
    above = []
    for row in R.rows:
        ci = R.ratio(row, 'off', 'z0')
        over = ci is not None and ci.lo > OFF_ARM
        above += [row] if over else []
        out(f"| {row} | {statistics.median(R.seconds(row, 'z0').values()):.3f} | {cell(ci)} | "
            f"{ci.n if ci else 0} | {'yes' if over else 'no'} |")
    out('')
    same = digests(R, out)
    ok = not above and same and not records[0]['session_void']
    out(f"Off-arm rule: **{'PASS' if ok else 'FAIL'}**"
        + (f" ({', '.join(above)} wholly above)" if above else '') + '.\n')


def pinned(records, out):
    R = Read(records)
    m31 = [row for row in R.rows if row.startswith('m31/')]
    w59 = [row for row in R.rows if row.startswith('w59/')]
    out('## Pinned read: `row_reuse` against Z0\n')
    session(records, out)
    same = digests(R, out)
    work = [row for row in R.rows if len({json.dumps(
        {k: v for k, v in r['counters'].items()
         if not k.endswith('_ns') and k != 'signature_metadata_bytes'}, sort_keys=True)
        for r in R.all if r['row'] == row and r['arm'] in CONFIGS and r['complete']}) != 1]
    out('Work counters across the two configurations: '
        + ('one set a row.' if not work else f'**DIFFER** on {", ".join(work)}.') + '\n')
    mib = lambda b: '–' if b is None else f'{b / 2**20:.0f}'  # noqa: E731
    rss = lambda r: r['call_peak_rss_bytes']  # noqa: E731
    verdicts = {}
    for arm in CONFIGS:
        out(f'### `{arm}`\n')
        out('| Row | `z0` (s) | `z0 ÷ arm` [95%] | pairs | `z0` peak RSS (MiB) | arm (MiB) | '
            'arm ÷ `z0` | Terms served | Buffer peak (MiB) |')
        out('|---|--:|---|--:|--:|--:|--:|--:|--:|')
        speed, memory, pairs = {}, {}, {}
        for row in R.rows:
            ci = R.ratio(row, 'z0', arm)
            base, mine = R.median(row, 'z0', rss), R.median(row, arm, rss)
            reuse = next(iter(R.ok.get((row, arm), {}).values()), {}).get('row_reuse') or {}
            speed[row], pairs[row] = ci, ci.n if ci else 0
            memory[row] = mine / base if base and mine else None
            served = f"{100 * reuse['served_terms'] / reuse['terms']:.0f}%" if reuse else '–'
            out(f"| {row} | {statistics.median(R.seconds(row, 'z0').values()):.3f} | {cell(ci)} | "
                f"{pairs[row]} | {mib(base)} | {mib(mine)} | "
                + ('–' if memory[row] is None else f'{memory[row]:.3f}')
                + f" | {served} | {mib(reuse.get('peak_bytes'))} |")
        out('')
        out(f'| Family at 2^31 − 1 | Rows | Geometric mean of `z0 ÷ arm` | Worst row | '
            f'Passes {BAR:.2f} |')
        out('|---|--:|--:|---|---|')
        passed = []
        for fam in dict.fromkeys(family(row) for row in m31):
            rows = [row for row in m31 if family(row) == fam and speed[row] is not None]
            mean = geo([speed[row].median for row in rows])
            worst = min(rows, key=lambda row: speed[row].median)
            ok = mean >= BAR and speed[worst].median >= 1.0
            passed += [fam] if ok else []
            out(f"| {fam} | {len(rows)} | {mean:.3f} | {speed[worst].median:.3f} ({worst}) | "
                f"{'yes' if ok else 'no'} |")
        slow = [row for row in w59 if speed[row] is not None and 1 / speed[row].median > GUARD]
        heavy = [row for row in R.rows if memory[row] is not None and memory[row] > MEMORY]
        thin = [row for row in R.rows if pairs[row] < PAIRS]
        fast = len(passed) >= 2
        if records[0]['session_void'] or thin:
            verdict = 'defer (insufficient evidence)'
        elif not same:
            verdict = 'reject (digests differ)'
        elif not fast or slow:
            verdict = 'reject'
        elif heavy:
            verdict = 'defer (memory)'
        else:
            verdict = 'adopt'
        verdicts[arm] = verdict
        out(f"\nSpeed: {len(passed)} families at the bar ({', '.join(passed) or 'none'}); needs 2: "
            f"{'pass' if fast else 'fail'}. 64-bit guard: "
            + (f"fail ({', '.join(slow)})" if slow else 'pass')
            + f". Memory within {MEMORY:.2f}: " + (f"fail ({', '.join(heavy)})" if heavy else 'pass')
            + f". Fewer than {PAIRS} clean pairs: {', '.join(thin) or 'no row'}. "
            f'**Verdict: {verdict}.**\n')
    return verdicts


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('kind', choices=('offarm', 'pinned'))
    m.add_argument('--inputs', type=pathlib.Path, required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--z0', required=True)
    m.add_argument('--plain')
    m.add_argument('--sig')
    m.add_argument('--repetitions', type=int, default=9)
    m.add_argument('--mode', default='publication')
    m.add_argument('--mode-wait', type=int, default=3600)
    e = sub.add_parser('extract')
    e.add_argument('job')
    e.add_argument('out')
    t = sub.add_parser('tables')
    t.add_argument('kind', choices=('offarm', 'pinned'))
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        extract(a.job, a.out)
    else:
        records = [json.loads(line) for line in gzip.open(a.records, 'rt')]
        (offarm if a.kind == 'offarm' else pinned)(records, print)


if __name__ == '__main__':
    main()
