#!/usr/bin/env python3
"""M39 package U, first read (#1608): the flat row buffer at 2^31 - 1, packed keys off and on.

    read.py manifest --inputs DIR --agent ID --z0 COMMIT=BINARY --bin COMMIT=BINARY \\
                     [--mode dev|publication] [--job NAME] [--repetitions N] \\
                     [--z0-rows ROW...] [--aa-rows ROW...] > manifest.json
    read.py extract JOB_DIR records.jsonl.gz
    read.py tables [--flagged] records.jsonl.gz

Arms. `--bin` is `m34_matrix` built with `--features research-adjacent`; four of its arms are the
read, all `--engine sig --stages` at one worker:

    off       no flag               pk        --packed-keys
    flat      --adjacent-flat       flat-pk   --adjacent-flat --packed-keys

Two controls run on a subset of rows. `off-aa` is `off` again, the A/A. `z0` is the frozen
baseline binary (`--z0`, no features) as package A scores it, `--engine adaptive`: `off` against
it shows whether the feature build or the `sig` entry moves the baseline the four arms share.

Rules, fixed here before the job was submitted (plan §6):

- A time is the in-process `call_ns` of an attempt that completed and was not flagged. A row's
  ratio is the median of per-repetition ratios with a paired percentile bootstrap
  (`tools/bench_stats.paired_ratio`), written as a speedup: baseline ÷ candidate.
- A family is the read rows of one generator. It passes a bar when the geometric mean of its
  rows' median speedups is at least the bar and no row's median speedup is below 1.00.
- U's go rule: the flat buffer passes 1.03 on two families, with packed keys off (`off ÷ flat`)
  or on (`pk ÷ flat-pk`). Either column passing on two families is a pass.
- `packed_keys` alone: `off ÷ pk` against 1.05 on two families.
- The mechanisms add when `off ÷ flat-pk` is within its interval of
  (`off ÷ pk`) × (`off ÷ flat`).
- Added after the session came back void (more than 20% of its attempts flagged):
  `tables --flagged` times every attempt, for comparison only, and the clock table.
- The re-read (job name `1608-reread`), fixed before it was submitted: the same arms and rules
  from the build with the buffer's missed rows on the shipping lookups, in publication mode,
  which holds each attempt until no compiler runs and the load is under 4. The first session's
  clock followed the builds on the other CCDs. The controls shrink to fit the hour: `z0` on
  Katsura-12, Eco-12 and dense MQ-11, the A/A on Chandrasekhar-H 11 and dense MQ-11.
- Digests and work counters must be equal across the four arms on every row; `z0`'s digest too.
"""
import argparse
import collections
import gzip
import hashlib
import json
import math
import pathlib
import random
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
        'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9')
Z0_ROWS = ('gen-chandrasekhar-h-12', 'katsura-12', 'eco-12', 'mq-full-11-s0', 'noon-9')
AA_ROWS = ('gen-chandrasekhar-h-11', 'katsura-12', 'mq-full-11-s0')
FIELD = 'm31'
FAMILY = {'gen-chandrasekhar-h': 'Chandrasekhar-H', 'katsura': 'Katsura', 'eco': 'Eco',
          'mq-full': 'dense MQ', 'noon': 'Noon'}
FLAGS = {'off': [], 'pk': ['--packed-keys'], 'flat': ['--adjacent-flat'],
         'flat-pk': ['--adjacent-flat', '--packed-keys']}
TIMES = {'bookkeeping_ns', 'element_hashing_ns', 'symbolic_ns', 'elimination_ns',
         'interreduction_ns', 'total_ns'}
# The monomial table's own bytes, which the packed index changes by construction.
NOT_WORK = TIMES | {'signature_metadata_bytes'}
GO, PACKED = 1.03, 1.05
SEED = '1608-first-read'


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def family(row):
    return next(v for k, v in FAMILY.items() if row.startswith(k))


def manifest(a):
    z0_commit, z0_bin = a.z0.split('=')
    commit, binary = a.bin.split('=')
    instances = []
    for row in ROWS:
        record = a.inputs / FIELD / row / 'record.json'
        instances.append(dict(name=f'{FIELD}/{row}', params=dict(id=f'{row}@{FIELD}'),
                              inputs=dict(record=dict(path=str(record), sha256=sha(record)))))

    def arm(name, commit, binary, features, argv, rows=None):
        build = f'cargo build --release --locked{features} --example m34_matrix'
        out = dict(name=name, commit=commit, binary=binary, sha256=sha(binary),
                   build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                              recipe=f'git archive {commit} | tar -x; {build}'),
                   argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers',
                         '{workers}', '--wall-s', '300', *argv],
                   workers=[1], library='zeebra')
        if rows:
            out['instances'] = [f'{FIELD}/{row}' for row in rows]
        return out

    feature = ' --features research-adjacent'
    sig = ['--engine', 'sig', '--stages']
    arms = [arm('z0', z0_commit, z0_bin, '', ['--engine', 'adaptive'], a.z0_rows)]
    arms += [arm(name, commit, binary, feature, sig + flags) for name, flags in FLAGS.items()]
    arms.append(arm('off-aa', commit, binary, feature, sig, a.aa_rows))
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode=a.mode,
        context=dict(issue=1608, agent=a.agent, job=a.job),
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
                job=pathlib.Path(job).name, session_void=void, row=c['instance'].split('/')[1],
                arm=c['arm'], rep=c['rep'], attempt=attempt, harness=status,
                flagged=attempt in flagged,
                flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                       for reason in flagged.get(attempt, [])],
                khz=(m.get('perf') or {}).get('effective_khz'),
                at=(m.get('before') or {}).get('at'), end=(m.get('after') or {}).get('at'),
                ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                complete=rec.get('status') == 'complete', route=rec.get('route'),
                counters=rec.get('counters'), adjacent=rec.get('adjacent'),
                call_peak_rss_bytes=rec.get('call_peak_rss_bytes'),
                process_peak_rss_bytes=m.get('observed_peak_rss_bytes')), sort_keys=True) + '\n')


class Read:
    def __init__(self, records, flagged=False):
        self.all = records
        self.ok = collections.defaultdict(dict)
        for r in records:
            if (flagged or not r['flagged']) and r['complete'] and r['ns'] is not None:
                self.ok[(r['row'], r['arm'])][r['rep']] = r

    def value(self, row, arm, key=None):
        """Per repetition: the call's seconds, or the `counters` clock `key`'s."""
        get = (lambda r: r['ns']) if key is None else (lambda r: r['counters'][key])
        return {rep: get(r) / 1e9 for rep, r in self.ok.get((row, arm), {}).items()}

    def median(self, row, arm, get):
        v = [get(r) for r in self.ok.get((row, arm), {}).values() if get(r) is not None]
        return statistics.median(v) if v else None

    def speedup(self, row, base, cand, key=None):
        """`base ÷ cand` per repetition: `(interval, ratios)`, or `(None, [])` with no pair."""
        ratios = bench_stats.paired_ratios(self.value(row, base, key), self.value(row, cand, key))
        if not ratios:
            return None, []
        return bench_stats.paired_ratio(ratios, seed=f'{SEED}/{row}/{base}/{cand}/{key}'), ratios


def geo(values):
    return math.exp(statistics.mean(math.log(v) for v in values))


def cell(ci, digits=3):
    return '–' if ci is None else f'{ci.median:.{digits}f} [{ci.lo:.{digits}f}, {ci.hi:.{digits}f}]'


def family_mean(R, fam, base, cand):
    """The family's geometric mean of median speedups, its bootstrap interval, and its rows."""
    rows = [(row, *R.speedup(row, base, cand)) for row in ROWS if family(row) == fam]
    rng = random.Random(f'{SEED}/{fam}/{base}/{cand}')
    draws = sorted(geo([statistics.median(rng.choices(ratios, k=len(ratios)))
                        for _, _, ratios in rows]) for _ in range(bench_stats.DRAWS))
    lo, hi = draws[int(0.025 * len(draws))], draws[int(0.975 * len(draws)) - 1]
    return geo([ci.median for _, ci, _ in rows]), lo, hi, rows


def rule(R, out, title, base, cand, bar):
    out(f'### {title}: `{base} ÷ {cand}` against {bar:.2f}×\n')
    out('| Family | Rows | Geometric mean [95%] | Worst row | Short of the bar | Passes |')
    out('|---|--:|---|---|--:|---|')
    passed = []
    for fam in dict.fromkeys(family(row) for row in ROWS):
        mean, lo, hi, rows = family_mean(R, fam, base, cand)
        worst_row, worst, _ = min(rows, key=lambda r: r[1].median)
        ok = mean >= bar and worst.median >= 1.0
        passed += [fam] if ok else []
        out(f'| {fam} | {len(rows)} | {mean:.3f} [{lo:.3f}, {hi:.3f}] | '
            f'{worst.median:.3f} ({worst_row}) | {max(0.0, bar - mean):.3f} | '
            f'{"yes" if ok else "no"} |')
    out(f'\nFamilies passing: {len(passed)} ({", ".join(passed) or "none"}); the rule needs 2. '
        f'**{"PASS" if len(passed) >= 2 else "FAIL"}.**\n')
    return len(passed) >= 2


def clock(records, out):
    out('## The clock, by repetition\n')
    out('Median effective clock of the attempts of a repetition, and the widest gap between two '
        'arms of one row inside it. The rule flags an attempt more than 3% off the median of its '
        'own arm and row across the session.\n')
    out('| Repetition | Started | Median GHz | Lowest | Highest | Flagged | '
        'Widest gap inside a row |')
    out('|--:|---|--:|--:|--:|--:|--:|')
    for rep in sorted({r['rep'] for r in records}):
        mine = [r for r in records if r['rep'] == rep]
        khz = [r['khz'] / 1e6 for r in mine]
        gap = max(max(v) / min(v) - 1 for v in (
            [r['khz'] for r in mine if r['row'] == row] for row in ROWS))
        out(f"| {rep} | {min(r['at'] for r in mine)[11:19]} | {statistics.median(khz):.3f} | "
            f"{min(khz):.3f} | {max(khz):.3f} | {sum(r['flagged'] for r in mine)} of {len(mine)} | "
            f'{100 * gap:.1f}% |')
    out('')


def tables(path, flagged=False):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    R = Read(records, flagged)
    out = print
    if flagged:
        out('**Flagged attempts are timed in every table below: for comparison only, never a '
            'verdict.**\n')
    flags = collections.Counter(f for r in records for f in r['flags'])
    out('## Session\n')
    out(f"Job `{records[0]['job']}`: {len(records)} attempts, "
        f"{sum(r['complete'] for r in records)} completed, "
        f"{sum(r['flagged'] for r in records)} flagged "
        f"({'; '.join(f'{k} ×{v}' for k, v in flags.most_common()) or 'none'}); "
        f"void: {records[0]['session_void']}. First attempt {min(r['at'] for r in records)}, "
        f"last ended {max(r['end'] for r in records)}.\n")

    clock(records, out)
    out('## Controls\n')
    out('| Row | `off` (s) | A/A: `off ÷ off-aa` [95%] | pairs | `z0 ÷ off` [95%] | pairs | '
        '`z0 ÷ flat` [95%] | `z0 ÷ flat-pk` [95%] |')
    out('|---|--:|---|--:|---|--:|---|---|')
    for row in ROWS:
        if not (R.value(row, 'off-aa') or R.value(row, 'z0')):
            continue
        aa, z0 = R.speedup(row, 'off', 'off-aa')[0], R.speedup(row, 'z0', 'off')[0]
        out(f"| {row} | {statistics.median(R.value(row, 'off').values()):.3f} | {cell(aa)} | "
            f"{aa.n if aa else '–'} | {cell(z0)} | {z0.n if z0 else '–'} | "
            f"{cell(R.speedup(row, 'z0', 'flat')[0])} | "
            f"{cell(R.speedup(row, 'z0', 'flat-pk')[0])} |")

    out('\n## The four arms, by row\n')
    out('Speedups: baseline ÷ candidate, median of per-repetition ratios [95%].\n')
    out('| Row | `off` (s) | pairs | Packed keys: `off ÷ pk` | Flat: `off ÷ flat` | '
        'Flat, keys on: `pk ÷ flat-pk` | Both: `off ÷ flat-pk` | Product of the two |')
    out('|---|--:|--:|---|---|---|---|--:|')
    for row in ROWS:
        pk, flat = R.speedup(row, 'off', 'pk')[0], R.speedup(row, 'off', 'flat')[0]
        on, both = R.speedup(row, 'pk', 'flat-pk')[0], R.speedup(row, 'off', 'flat-pk')[0]
        pairs = min(ci.n for ci in (pk, flat, on, both))
        out(f"| {row} | {statistics.median(R.value(row, 'off').values()):.3f} | {pairs} | "
            f'{cell(pk)} | {cell(flat)} | {cell(on)} | {cell(both)} | '
            f'{pk.median * flat.median:.3f} |')

    out('\n## The rules\n')
    go_off = rule(R, out, "U's go rule, packed keys off", 'off', 'flat', GO)
    go_on = rule(R, out, "U's go rule, packed keys on", 'pk', 'flat-pk', GO)
    out(f"**U's go rule: {'PASS' if go_off or go_on else 'FAIL'}** "
        f"(keys off: {'pass' if go_off else 'fail'}; keys on: {'pass' if go_on else 'fail'}).\n")
    packed = rule(R, out, '`packed_keys` alone', 'off', 'pk', PACKED)
    rule(R, out, 'Both mechanisms (reported, no rule)', 'off', 'flat-pk', PACKED)
    out(f"**`packed_keys` at {PACKED:.2f}×: {'PASS' if packed else 'FAIL'}.**\n")

    out('## The symbolic stage\n')
    out('| Row | Symbolic, of the call (`off`) | `off ÷ pk` | `off ÷ flat` | `off ÷ flat-pk` | '
        'Rows served | Terms served |')
    out('|---|--:|---|---|---|--:|--:|')
    for row in ROWS:
        share = R.median(row, 'off', lambda r: r['counters']['symbolic_ns'] / r['ns'])
        adj = next(iter(R.ok[(row, 'flat')].values()))['adjacent']
        out(f'| {row} | {100 * share:.1f}% | '
            + ' | '.join(cell(R.speedup(row, 'off', arm, 'symbolic_ns')[0])
                         for arm in ('pk', 'flat', 'flat-pk'))
            + f" | {100 * adj['hit_rows'] / adj['rows']:.1f}% | "
              f"{100 * adj['saved_probes'] / adj['terms']:.1f}% |")

    out('\n## Peak memory\n')
    out('Median `call_peak_rss_bytes`, MiB, and each arm ÷ `off`. The buffer is its own peak '
        '(two arenas and the slot table); `unbuffered` counts rows its budget turned away.\n')
    out('| Row | `z0` | `off` | `pk` | `flat` | `flat-pk` | `pk ÷ off` | `flat ÷ off` | '
        '`flat-pk ÷ off` | Buffer peak | Unbuffered |')
    out('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for row in ROWS:
        rss = {arm: R.median(row, arm, lambda r: r['call_peak_rss_bytes'])
               for arm in ('z0', *FLAGS)}
        adj = next(iter(R.ok[(row, 'flat')].values()))['adjacent']
        mib = lambda v: '–' if v is None else f'{v / 2**20:.0f}'  # noqa: E731
        out(f'| {row} | ' + ' | '.join(mib(rss[arm]) for arm in ('z0', *FLAGS)) + ' | '
            + ' | '.join(f"{rss[arm] / rss['off']:.3f}" for arm in ('pk', 'flat', 'flat-pk'))
            + f" | {mib(adj['peak_retained_bytes'])} | {adj['unbuffered']} |")

    out('\n## Digests and counters\n')
    bad = []
    for row in ROWS:
        done = [r for r in records if r['row'] == row and r['complete']]
        if len({r['digest'] for r in done}) != 1:
            bad.append(f'{row}: digests differ')
        # Every `_ns` counter is a clock; #1614 added some after the first read.
        work = {json.dumps({k: v for k, v in r['counters'].items()
                            if k not in NOT_WORK and not k.endswith('_ns')},
                           sort_keys=True) for r in done if r['arm'] in FLAGS}
        if len(work) != 1:
            bad.append(f'{row}: work counters differ')
    done = sum(r['complete'] for r in records)
    out(f'{done} completed attempts. '
        + ('One basis digest a row across every arm, `z0` included, and one set of work counters '
           'a row across the four arms.' if not bad else 'DIFFER: ' + '; '.join(bad)))


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--inputs', type=pathlib.Path, required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--z0', required=True)
    m.add_argument('--bin', required=True)
    m.add_argument('--repetitions', type=int, default=10)
    m.add_argument('--mode', default='dev')
    m.add_argument('--mode-wait', type=int, default=3600)
    m.add_argument('--job', default='1608-first-read')
    m.add_argument('--z0-rows', nargs='+', default=list(Z0_ROWS))
    m.add_argument('--aa-rows', nargs='+', default=list(AA_ROWS))
    e = sub.add_parser('extract')
    e.add_argument('job')
    e.add_argument('records')
    t = sub.add_parser('tables')
    t.add_argument('--flagged', action='store_true',
                   help='also time the flagged attempts: a void session, for comparison only')
    t.add_argument('records')
    a = p.parse_args()
    if a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        extract(a.job, a.records)
    else:
        tables(a.records, a.flagged)


if __name__ == '__main__':
    main()
