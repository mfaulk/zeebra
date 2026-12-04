#!/usr/bin/env python3
"""The bench host's pinned read of `SigF4Options::packed_keys` (#1569): manifest, records, tables.

    bench-host.py manifest --from DIR --inputs DIR --bin BIN --commit SHA --agent ID \\
                           [--repetitions N] [--job NAME] [--rows FIELD/ROW ...] > manifest.json
    bench-host.py extract JOB_DIR... records.jsonl.gz
    bench-host.py tables [--flagged] records.jsonl.gz [JOB...]

One `m34_matrix` binary (`--features research-sigf4`) is both arms: `off` is `--engine sig
--stages`, `on` adds `--packed-keys`. `--from` holds #1549's saved requests
(`<field>/<row>/record.json`), the rows #1568 read Z0 on.

A sample is an attempt that completed and was not flagged contaminated; its time is the in-process
`call_ns`. A row's ratio is the median of per-repetition on ÷ off with a paired percentile
bootstrap (`tools/bench_stats.paired_ratio`). `tables` also applies the plan's §6 adoption rule and
checks that the digest and every work counter agree between the arms on every attempt.
`--flagged` also times the flagged attempts: a void session's pairs, for comparison only.
"""
import argparse
import collections
import gzip
import hashlib
import json
import math
import pathlib
import shutil
import statistics
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / 'tools'))
import bench_stats  # noqa: E402

ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13',
        'katsura-12', 'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9', 'noon-10')
FIELDS = ('m31', 'w59')
FAMILY = {'gen-chandrasekhar-h': 'Chandrasekhar-H', 'katsura': 'Katsura', 'eco': 'Eco',
          'mq-full': 'dense MQ', 'noon': 'Noon'}
# Noon is reported and not counted toward the two families: the plan's §2 leaves it to #1416.
SCORED = ('Chandrasekhar-H', 'Katsura', 'Eco', 'dense MQ')
TIMES = {'bookkeeping_ns', 'element_hashing_ns', 'symbolic_ns', 'elimination_ns',
         'interreduction_ns', 'total_ns'}
# The table's own bytes, which the packed index changes by construction (the note's §3).
NOT_WORK = TIMES | {'signature_metadata_bytes'}
GAIN, GUARD = 1.05, 1.02


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def family(row):
    return next(v for k, v in FAMILY.items() if row.startswith(k))


def manifest(a):
    wanted = a.rows or [f'{f}/{r}' for f in FIELDS for r in ROWS]
    instances = []
    for name in wanted:
        field, row = name.split('/')
        out = a.inputs / field / row
        out.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(a.source / field / row / 'record.json', out / 'record.json')
        instances.append(dict(name=name, params=dict(id=f'{row}@{field}'),
                              inputs=dict(record=dict(path=str(out / 'record.json'),
                                                      sha256=sha(out / 'record.json')))))
    build = 'cargo build -j24 --release --locked --features research-sigf4 --example m34_matrix'

    def arm(name, flags):
        return dict(name=name, commit=a.commit, binary=a.bin, sha256=sha(a.bin),
                    build=dict(profile='release', flags='thin LTO, codegen-units 16 (Cargo.toml)',
                               recipe=f'git archive {a.commit} | tar -x; {build}'),
                    argv=['--catalog', '{inputs[record]}', '--id', '{id}', '--workers',
                          '{workers}', '--wall-s', '300', '--engine', 'sig', '--stages', *flags],
                    workers=[1], library='zeebra')

    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='publication',
        context=dict(issue=1569, agent=a.agent, job=a.job),
        arms=[arm('off', []), arm('on', ['--packed-keys'])], instances=instances,
        run=dict(workers=[1], cpus='8-23', repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0, mode_wait_seconds=3600,
                 limits=dict(wall_seconds=330, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None, output_bytes=1073741824))), indent=1))


def extract(jobs, out):
    with gzip.open(out, 'wt') as sink:
        for job in jobs:
            job = job.rstrip('/')
            rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
            name = (json.load(open(f'{job}/manifest.json')).get('context') or {}).get('job')
            flagged, void = {}, None
            for r in rows:
                if r['kind'] == 'stop':
                    verdict = r['values'].get('contamination', {})
                    flagged.update(verdict.get('flagged', {}))
                    void = verdict.get('void', void)
            verdict = {r['exit_digest']: (r['details']['attempt_id'], r['status'])
                       for r in rows if r['kind'] == 'verdict'}
            for e in (r for r in rows if r['kind'] == 'exit'):
                c = e['cell']
                attempt, status = verdict.get(e['digest'], (None, None))
                field, row = c['instance'].split('/')
                try:
                    text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
                    rec = json.loads(text.splitlines()[-1])
                except (OSError, ValueError, IndexError):
                    rec = {}
                sink.write(json.dumps(dict(
                    job=pathlib.Path(job).name, session=name, session_void=void, field=field,
                    row=row, arm=c['arm'], rep=c['rep'], attempt=attempt, harness=status,
                    flagged=attempt in flagged,
                    flags=[' '.join(w for w in reason.split() if not w[0].isdigit())
                           for reason in flagged.get(attempt, [])],
                    khz=(e['metadata'].get('perf') or {}).get('effective_khz'),
                    ns=rec.get('call_ns'), digest=rec.get('basis_sha256'),
                    complete=rec.get('status') == 'complete', route=rec.get('route'),
                    counters=rec.get('counters'),
                    call_peak_rss_bytes=rec.get('call_peak_rss_bytes')), sort_keys=True) + '\n')


def interval(ratios, seed):
    return bench_stats.paired_ratio(ratios, seed=seed)


def tables(path, jobs, flagged=False):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    sessions = collections.OrderedDict()
    for r in records:
        sessions.setdefault(r['job'], []).append(r)
    print('## Sessions\n')
    print('| Job | Name | Attempts | Completed | Flagged | Void | Flags |')
    print('|---|---|--:|--:|--:|---|---|')
    for job, recs in sessions.items():
        flags = collections.Counter(f for r in recs for f in r['flags'])
        print(f"| `{job}` | {recs[0]['session']} | {len(recs)} | "
              f"{sum(r['complete'] for r in recs)} | {sum(r['flagged'] for r in recs)} | "
              f"{recs[0]['session_void']} | "
              f"{'; '.join(f'{k} ×{v}' for k, v in flags.most_common()) or '–'} |")
    for job, recs in sessions.items():
        if jobs and job not in jobs:
            continue
        print(f"\n## `{job}` ({recs[0]['session']})\n")
        session(job, recs, flagged)


def session(job, recs, flagged=False):
    cells = collections.defaultdict(dict)
    identical, compared = True, 0
    for r in recs:
        cells[(r['field'], r['row'], r['rep'])][r['arm']] = r
    # Exactness is checked on every completed pair, flagged or not: contamination moves a clock,
    # never a counter.
    differ = []
    for key, pair in sorted(cells.items()):
        if len(pair) == 2 and all(p['complete'] for p in pair.values()):
            compared += 1
            off, on = pair['off'], pair['on']
            work = [{k: v for k, v in (p['counters'] or {}).items() if k not in NOT_WORK}
                    for p in (off, on)]
            if off['digest'] != on['digest'] or work[0] != work[1] or not off['digest']:
                identical = False
                differ.append(key)
    print('| Row | Pairs | Call off (s) | Call on (s) | Call on ÷ off, median [95%] | off ÷ on | '
          'Symbolic off (s) | Symbolic on (s) | Symbolic on ÷ off [95%] | Symbolic, of the call off |')
    print('|---|--:|--:|--:|---|--:|--:|--:|---|--:|')
    speed = collections.defaultdict(dict)
    for field in FIELDS:
        for row in ROWS:
            pairs = [p for (f, w, _), p in sorted(cells.items())
                     if (f, w) == (field, row) and len(p) == 2
                     and all(x['complete'] and (flagged or not x['flagged']) and x['ns']
                             for x in p.values())]
            if not pairs:
                continue
            med = statistics.median
            call = interval([p['on']['ns'] / p['off']['ns'] for p in pairs],
                            f'1569/{job}/{field}/{row}/call')
            sym = interval([p['on']['counters']['symbolic_ns'] / p['off']['counters']['symbolic_ns']
                            for p in pairs], f'1569/{job}/{field}/{row}/symbolic')
            share = med([p['off']['counters']['symbolic_ns'] / p['off']['ns'] for p in pairs])
            speed[field][row] = call
            print(f"| `{row}` / {field} | {len(pairs)} | "
                  f"{med([p['off']['ns'] for p in pairs]) / 1e9:.3f} | "
                  f"{med([p['on']['ns'] for p in pairs]) / 1e9:.3f} | "
                  f"**{call.median:.3f}** [{call.lo:.3f}, {call.hi:.3f}] | {1 / call.median:.3f}× | "
                  f"{med([p['off']['counters']['symbolic_ns'] for p in pairs]) / 1e9:.3f} | "
                  f"{med([p['on']['counters']['symbolic_ns'] for p in pairs]) / 1e9:.3f} | "
                  f"{sym.median:.3f} [{sym.lo:.3f}, {sym.hi:.3f}] | {100 * share:.1f}% |")
    print(f"\nDigest and work counters, off against on, over {compared} completed pairs: "
          f"**{'identical' if identical else 'DIFFER: ' + repr(differ)}**.\n")

    if 'm31' in speed:
        print('| Family at 2³¹ − 1 | Rows: off ÷ on, median [95%] | Geometric mean | '
              f'Every row ≥ {GAIN}× | Every row\'s lower bound ≥ {GAIN}× |')
        print('|---|---|--:|---|---|')
        met = []
        for fam in (*SCORED, 'Noon'):
            rows = [(row, iv) for row, iv in speed['m31'].items() if family(row) == fam]
            if not rows:
                continue
            geo = math.exp(statistics.fmean(math.log(1 / iv.median) for _, iv in rows))
            every = all(1 / iv.median >= GAIN for _, iv in rows)
            bound = all(1 / iv.hi >= GAIN for _, iv in rows)
            if every and fam in SCORED:
                met.append(fam)
            cells_ = ', '.join(f'{1 / iv.median:.3f} [{1 / iv.hi:.3f}, {1 / iv.lo:.3f}]'
                               for _, iv in rows)
            print(f"| {fam} | {cells_} | {geo:.3f}× | {'yes' if every else 'no'} | "
                  f"{'yes' if bound else 'no'} |")
        print(f"\nFamilies with every row at {GAIN}× or more: {len(met)} "
              f"({', '.join(met) or 'none'}); the rule needs two: "
              f"**{'met' if len(met) >= 2 else 'not met'}**.")
    if 'w59' in speed:
        slow = [(row, iv) for row, iv in speed['w59'].items() if iv.median > GUARD]
        worst = max(speed['w59'].items(), key=lambda kv: kv[1].median)
        print(f"\n64-bit guard (no row's median on ÷ off above {GUARD}): "
              f"**{'MISSED on ' + ', '.join(r for r, _ in slow) if slow else 'held'}**; the "
              f"slowest row is `{worst[0]}` at {worst[1].median:.3f} "
              f"[{worst[1].lo:.3f}, {worst[1].hi:.3f}].")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    m = sub.add_parser('manifest')
    m.add_argument('--from', dest='source', type=pathlib.Path, required=True)
    m.add_argument('--inputs', type=pathlib.Path, required=True)
    for name in ('bin', 'commit', 'agent'):
        m.add_argument(f'--{name}', required=True)
    m.add_argument('--repetitions', type=int, default=9)
    m.add_argument('--job', default='m38-n-packed-keys')
    m.add_argument('--rows', nargs='*')
    e = sub.add_parser('extract')
    e.add_argument('paths', nargs='+')
    t = sub.add_parser('tables')
    t.add_argument('--flagged', action='store_true')
    t.add_argument('records')
    t.add_argument('jobs', nargs='*')
    a = p.parse_args()
    if a.cmd == 'manifest':
        manifest(a)
    elif a.cmd == 'extract':
        extract(a.paths[:-1], a.paths[-1])
    else:
        tables(a.records, a.jobs, a.flagged)


if __name__ == '__main__':
    main()
