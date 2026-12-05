#!/usr/bin/env python3
"""#1653 / #1652 step 1: the monomial table's lookup traces and the screen that replays them.

    screen.py capture --matrix M34_MATRIX --catalog CATALOG --out DIR [--cpus LIST] [--check]
    screen.py manifest --binary TABLE_SCREEN --commit SHA --agent ID --traces DIR > manifest.json
    screen.py verdict JOB_DIR [--save FILE]
    screen.py verdict --lines FILE...

`capture` runs each kernel row once on `m34_matrix --engine sig --workers 1` built with
`research-table-trace`, with `ZEEBRA_TABLE_TRACE` naming the row's trace, and prints each
trace's size and SHA-256 as `traces.sha256` holds them; `--check` compares. The capture is
deterministic: a row's trace is the same bytes from any process on any machine.

`manifest` writes the `bench-job` manifest of the screen: one process reads the five traces at
1 and 8 workers, five processes. `verdict` reads the finished job, or saved reply lines.

The gate (`docs/MILESTONE-SERIAL-STAGES.md` §6, "S's step 1"), read here as:

- **speedup**: on a trace, the median over the clean processes of `rounds@1` over `rounds@8`
  (each the median over the process's rounds of whole replays: rows, merge, sort) is 2.5 or
  more, and so is `shipped` over `rounds@8`: the one-thread replay is whichever of the two is
  the faster;
- **reader**: on every gate trace the median of `rounds@1` over `shipped` is at most 1.03;
- **stable**: at least five clean processes, and every one reads the trace at 2.5 or more
  against both one-thread arms;
- pass: two or more of Eco-13, Katsura-13, Chandrasekhar-H 13 and dense MQ-12 hold speedup and
  stable, and the reader holds on all four. Noon-9 is printed and is not among the four.
"""
import argparse
import collections
import gzip
import hashlib
import json
import os
import pathlib
import statistics
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROWS = ['eco-13', 'katsura-13', 'gen-chandrasekhar-h-13', 'mq-full-12-s0', 'noon-9']
GATE_ROWS = ROWS[:4]
FIELD = 'm31'
GO, TRACES, TOLERANCE, PROCESSES, WORKERS = 2.5, 2, 1.03, 5, 8


def sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def recorded():
    out = {}
    for line in open(HERE / 'traces.sha256'):
        name, _, rest = line.partition(':')
        out[name.strip()] = rest.rsplit('sha256', 1)[1].strip()
    return out


def capture(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    expected = recorded() if a.check else {}
    for row in ROWS:
        path = out / f'{row}.tabletrace'
        for stale in out.glob(f'{row}.tabletrace*'):
            stale.unlink()
        argv = [a.matrix, '--catalog', a.catalog, '--id', f'{row}@{FIELD}', '--engine', 'sig',
                '--workers', '1']
        if a.cpus:
            argv = ['taskset', '-c', a.cpus] + argv
        done = subprocess.run(argv, capture_output=True, text=True, check=True,
                              env=dict(os.environ, ZEEBRA_TABLE_TRACE=str(path)))
        reply = json.loads(done.stdout[done.stdout.index('{'):])
        if reply['status'] != 'complete':
            sys.exit(f'{row}: {reply["status"]}')
        extra = sorted(p.name for p in out.glob(f'{row}.tabletrace.*'))
        if extra or not path.exists():
            sys.exit(f'{row}: expected one table a run, found {[path.name] + extra}')
        digest = sha256(path)
        print(f'{row}: basis {reply["basis_sha256"][:16]}, {path.stat().st_size} bytes, '
              f'sha256 {digest}', flush=True)
        if a.check and expected.get(row) != digest:
            sys.exit(f'{row}: traces.sha256 holds {expected.get(row)}')


def manifest(a):
    expected, inputs = recorded(), {}
    for row in ROWS:
        path = pathlib.Path(a.traces).resolve() / f'{row}.tabletrace'
        digest = sha256(path)
        if digest != expected[row]:
            sys.exit(f'{path}: sha256 {digest} is not traces.sha256\'s {expected[row]}')
        inputs[row] = dict(path=str(path), sha256=digest)
    binary = pathlib.Path(a.binary)
    arm = dict(
        name='screen', commit=a.commit, binary=str(binary), sha256=sha256(binary),
        build=dict(profile='release', flags='.cargo/config.toml (x86-64-v3)',
                   recipe=f'git archive {a.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                          'cargo build --release --locked --features research-table-rounds '
                          '--example table_screen'),
        argv=['--traces', ','.join(f'{{inputs[{row}]}}' for row in ROWS),
              '--workers', f'1,{WORKERS}', '--rounds', str(a.rounds)])
    print(json.dumps(dict(
        schema='bench-job-manifest-v1', mode='dev',
        context=dict(issue=1652, agent=a.agent, job='table-screen'),
        arms=[arm],
        instances=[dict(name='m31-table-traces', params={}, inputs=inputs)],
        run=dict(workers=[WORKERS], cpus=a.cpus, repetitions=a.repetitions, interleave='rotate',
                 seeds=[0], retries=0,
                 limits=dict(wall_seconds=1800, kill_after_seconds=30, rss_bytes=17179869184,
                             live_bytes=None))), indent=1))


def from_job(job):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged = set()
    for r in rows:
        if r['kind'] == 'stop':
            flagged |= set(r['values'].get('contamination', {}).get('flagged', {}))
    verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
    clean, dirty, dropped = [], [], collections.Counter()
    for e in (r for r in rows if r['kind'] == 'exit'):
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            reply = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError, KeyError):
            dropped['no reply'] += 1
            continue
        if verdict.get(e['digest']) in flagged:
            dropped['contaminated'] += 1
            dirty.append(reply)
        else:
            clean.append(reply)
    return clean, dirty, dropped


def ratio(trace, over, under):
    """The median over the process's rounds of arm `over`'s whole replay over arm `under`'s."""
    arms = {arm['arm']: arm['rounds_ns'] for arm in trace['arms']}
    whole = lambda t: t[0] + t[2]
    return statistics.median(whole(a) / whole(b) for a, b in zip(arms[over], arms[under]))


def decide(attempts):
    """Prints the tables and returns whether the gate passes."""
    wide = f'rounds@{WORKERS}'
    speedup, against_shipped, reader = (collections.defaultdict(list) for _ in range(3))
    shape = {}
    for a in attempts:
        for t in a['traces']:
            name = t['trace']
            shape[name] = t
            speedup[name].append(ratio(t, 'rounds@1', wide))
            against_shipped[name].append(ratio(t, 'shipped', wide))
            reader[name].append(ratio(t, 'rounds@1', 'shipped'))
    names = [r for r in ROWS if r in shape] + sorted(set(shape) - set(ROWS))
    print('| Trace | Lookups | Inserts | First sightings | Deferred by one reader | Rounds a batch, most |')
    print('|---|--:|--:|--:|--:|--:|')
    for n in names:
        t = shape[n]
        one = next(arm for arm in t['arms'] if arm['arm'] == 'rounds@1')
        print(f"| {n} | {t['lookups']:,} | {t['inserts']:,} | {t['sightings']:,} | "
              f"{100 * one['deferred'] / t['lookups']:.2f}% | {t['deepest_batch_rounds']} |")
    print()
    print(f'| Trace | rounds@1 / {wide} | [min, max] over processes | shipped / {wide} | '
          'rounds@1 / shipped | [min, max] |')
    print('|---|--:|--:|--:|--:|--:|')
    med = statistics.median
    for n in names:
        print(f'| {n} | {med(speedup[n]):.3f} | [{min(speedup[n]):.3f}, {max(speedup[n]):.3f}] | '
              f'{med(against_shipped[n]):.3f} | {med(reader[n]):.3f} | '
              f'[{min(reader[n]):.3f}, {max(reader[n]):.3f}] |')
    gate = [n for n in GATE_ROWS if n in shape]
    fast = []
    print(f'\n{len(attempts)} clean processes.')
    for n in gate:
        ok = med(speedup[n]) >= GO and med(against_shipped[n]) >= GO
        stable = (len(speedup[n]) >= PROCESSES
                  and min(speedup[n] + against_shipped[n]) >= GO)
        print(f'{n}: {med(speedup[n]):.3f}x ({"speedup ok" if ok else "below"}), '
              f'{"stable" if stable else "NOT stable"}; reader {med(reader[n]):.3f} '
              f'({"ok" if med(reader[n]) <= TOLERANCE else "OUT"})')
        if ok and stable:
            fast.append(n)
    reader_ok = all(med(reader[n]) <= TOLERANCE for n in gate)
    passed = len(fast) >= TRACES and reader_ok and len(gate) == len(GATE_ROWS)
    print(f'\n{len(fast)} of {len(gate)} gate traces at {GO}x and stable (rule: {TRACES}); '
          f'reader within {TOLERANCE} on {"every" if reader_ok else "NOT every"} gate trace.')
    print(f'VERDICT: {"pass" if passed else "fail"}')
    return passed


def verdict(a):
    if a.lines:
        attempts = [json.loads(open(f).read().strip().splitlines()[-1]) for f in a.paths]
        dirty, dropped = [], {}
    else:
        attempts, dirty, dropped = from_job(a.paths[0])
        if a.save:
            for path, replies in ((a.save, attempts), (a.save.replace('.jsonl', '-flagged.jsonl'), dirty)):
                with open(path, 'w') as out:
                    out.writelines(json.dumps(r, separators=(',', ':')) + '\n' for r in replies)
    if dropped:
        print(f'dropped: {dict(dropped)}', file=sys.stderr)
    if not attempts:
        sys.exit('no clean process to read')
    sys.exit(0 if decide(attempts) else 1)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    c = sub.add_parser('capture')
    c.add_argument('--matrix', required=True)
    c.add_argument('--catalog', required=True)
    c.add_argument('--out', required=True)
    c.add_argument('--cpus', default='')
    c.add_argument('--check', action='store_true')
    c.set_defaults(go=capture)
    m = sub.add_parser('manifest')
    m.add_argument('--binary', required=True)
    m.add_argument('--commit', required=True)
    m.add_argument('--agent', required=True)
    m.add_argument('--traces', required=True)
    m.add_argument('--repetitions', type=int, default=PROCESSES)
    m.add_argument('--rounds', type=int, default=5)
    m.add_argument('--cpus', default='8-15')
    m.set_defaults(go=manifest)
    v = sub.add_parser('verdict')
    v.add_argument('paths', nargs='+')
    v.add_argument('--lines', action='store_true')
    v.add_argument('--save')
    v.set_defaults(go=verdict)
    a = p.parse_args()
    a.go(a)


if __name__ == '__main__':
    main()
