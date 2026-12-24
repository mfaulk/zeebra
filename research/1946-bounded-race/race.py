#!/usr/bin/env python3
"""A harness race of conventional F4 against the signature route under one budget (#1946).

    race.py list
    race.py records --bin DIR --exporter PATH --commit SHA --out DIR [--air DIR] [ROW ...]
    race.py stops   --matrix BIN --records DIR --out DIR [--only SUBSTRING]
    race.py run     --matrix BIN --records DIR --out DIR [--only SUBSTRING] [--repetitions 3]
    race.py observe --matrix BIN --records DIR --out DIR [--only SUBSTRING]
    race.py half    --matrix BIN --records DIR --out DIR [--only SUBSTRING]
    race.py one     --matrix BIN --catalog FILE --id ID --workers W --memory-ceiling BYTES
                    --wall-s S --k K --variant continue|restart [--split-cpus]

No library code: every contestant is one `examples/m34_matrix` process. `race_test.py` holds the
tests, over stand-in children.

The race (`race`). One clock starts before the static choice is read and stops when the last
child is reaped. Both forced routes start at half the workers and half the memory ceiling each.
The first to print a complete reply inside the probe of k seconds wins and the other is killed.
If neither has, the dispatcher's own route (`--engine adaptive --route-only` at the full count,
read inside the clock) is kept and the other killed, and then, since a running process cannot be
given workers:

    continue   the kept route runs on at half the workers and half the ceiling
    restart    the kept route is killed too and started again at the full count and ceiling

A route that stops or fails is out; the other is then the survivor. The wall is one budget for
the whole attempt, and the resident sets of the live children are summed against one ceiling.
A forced arm or the dispatcher alone is the same function with one contestant, so every arm is
on the same clock.

The footprint of an attempt is everything it held: `elapsed_s` (the clock), `thread_seconds`
(each child's workers times the time from its start to its reaping, a killed loser and a
discarded probe included), `cpu_seconds` (each child's user and system time from `wait4`),
`peak_workers` and `peak_rss_kb` (the largest sum over live children, polled).

`stops` is step 1: each engine under `--wall-s` well below its completion, the overrun past the
limit, and what an external SIGTERM or SIGKILL costs. `observe` records what the stage heartbeat
(#1907) shows of each route at each probe length; nothing decides on it.

`half` runs the dispatcher alone at half the workers and half the ceiling on the rows it routes
correctly: what the halving costs with no rival beside it, so a race's cost divides into the
halving and the rivalry. It was added after the race had been read and decides nothing.

`one` is a single race as one command with one reply line, the shape a job runner starts: the
survivor's reply with a `race` object beside it. `--split-cpus` (Linux) pins each contestant to
one half of the affinity mask the command was started under, in CPU order, so on the bench host
the two teams sit on disjoint CCDs; a restart takes the whole mask again.

Rows, the roles and the held-out families are `ROWS` and `HELD_OUT`, fixed before any race ran.
"""
import argparse
import json
import os
import pathlib
import resource
import signal
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]

ISSUE = 1946
GIB = 1 << 30
WORKERS = 8                 # the laptop's count: 4 + 4 in the probe
MEMORY_BYTES = 16 * GIB     # one ceiling: 8 GiB a route in the probe
BUDGET_S = 60               # the wall of every attempt, a race's whole clock included
KS = (1, 3, 10, 30)         # probe lengths in seconds
VARIANTS = ('continue', 'restart')
ENGINES = ('f4', 'sig')
REPETITIONS = 3
HARNESS_MARGIN_S = 15       # a solo arm is killed this long past its own `--wall-s` (grace 10 s)

# id, the family of `tools/online_dispatch.py`, role. `failure`: the dispatcher's route is documented
# as the slower one at 8 workers at this commit (both bilinear rules are off by default).
# `fixed`: a documented failure a default rule has since moved to conventional F4 (`sparse_cubic`,
# #1906); read both ways and used for neither bound. `control`: M40 and M41 rows of seconds.
ROWS = [dict(id=i, family=f, role=r) for i, f, r in (
    ('bilinear-7x7-s4-m21-d100@babybear', 'bilinear-sparse', 'failure'),
    ('bilinear-7x7-s3-m28-d150@babybear', 'bilinear-sparse', 'failure'),
    ('bilinear-7x7-s3-m17-d150@babybear', 'bilinear-sparse', 'failure'),
    ('bilinear-7x7-s6-m20-d150@babybear', 'bilinear-sparse', 'failure'),
    ('minrank-ks-m9-n9-k4-r5-s1@gf31', 'minrank-ks', 'failure'),
    ('minrank-ks-m8-n8-k5-r4-s1@m31', 'minrank-ks', 'failure'),
    ('minrank-ks-m8-n8-k6-r4-s1@gf31', 'minrank-ks', 'failure'),
    ('poseidon2-rf2-rp3-s0@koalabear', 'poseidon2-koalabear', 'fixed'),
    ('poseidon2-air-chain-1@babybear', 'air-chain', 'fixed'),
    ('katsura-12@babybear', 'katsura', 'control'),
    ('katsura-13@babybear', 'katsura', 'control'),
    ('eco-12@babybear', 'eco', 'control'),
    ('mq-full-11-s0@babybear', 'dense-mq', 'control'),
    ('mq-full-12-s0@babybear', 'dense-mq', 'control'),
    ('noon-9@babybear', 'noon', 'control'),
    ('gen-chandrasekhar-h-11@babybear', 'chandrasekhar-h', 'control'),
    ('gen-chandrasekhar-h-13@babybear', 'chandrasekhar-h', 'control'),
)]
# The families no choice of k reads: one of the failures and one of the controls. Declared here,
# in the commit that carries the harness, before a race had run on any row.
HELD_OUT = ('minrank-ks', 'chandrasekhar-h')

# Step 1's rows and limits. The square 7x7 row is the one conventional F4 does not finish in
# minutes (#1858's README); chain 1 is the row the signature route overran on (#1855 §4).
STOP_ROWS = ('poseidon2-air-chain-1@babybear', 'bilinear-7x7-s3-m14-d150@babybear')
STOP_LIMITS = {8: (5, 15, 60), 4: (5, 15)}
STOP_ENGINES = ('sig', 'f4', 'adaptive')
SIGNAL_AT_S = 5


# ---------------------------------------------------------------------------------------------
# The race.

def parse_reply(stdout):
    """The last line of a child's stdout as a reply; `{}` when there is none."""
    try:
        reply = json.loads(stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        return {}
    return reply if isinstance(reply, dict) else {}


def complete(reply):
    return reply.get('status') == 'complete' and reply.get('basis_sha256') is not None


def stop_status(reply):
    """How a reply that is not complete is scored: `timeout`, `memory-stop` or `stopped`."""
    error = str(reply.get('error') or '')
    if reply.get('stop_class') == 'timeout' or 'TimeBudgetExceeded' in error:
        return 'timeout'
    if 'TooMany' in error or 'TooLarge' in error:    # a size limit, each derived from the ceiling
        return 'memory-stop'
    return 'stopped'


def decide(alive, static):
    """(the route kept at the probe's end, why): the static choice, or whichever is left."""
    if static not in ENGINES:
        raise ValueError(f'the static choice is {static!r}, not one of {ENGINES}')
    if static in alive:
        return static, 'static'
    if alive:
        return alive[0], 'sole-survivor'
    return None, 'none-left'


def thread_seconds(children):
    return sum(c['workers'] * (c['end_s'] - c['start_s']) for c in children)


def peak_workers(children):
    """The most workers held at once. A child that ends as another starts is counted before it."""
    events = sorted([(c['start_s'], 1, c['workers']) for c in children]
                    + [(c['end_s'], 0, -c['workers']) for c in children])
    held = peak = 0
    for _, _, delta in events:
        held += delta
        peak = max(peak, held)
    return peak


def resident_kb(pids):
    """{pid: resident kB} of the pids given, by pid only."""
    if not pids:
        return {}
    out = subprocess.run(['ps', '-o', 'pid=,rss=', '-p', ','.join(map(str, pids))],
                         capture_output=True, text=True).stdout
    seen = {}
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
            seen[int(parts[0])] = int(parts[1])
    return seen


def install_term_handler():
    """SIGTERM unwinds as an interrupt does, so `race`'s `finally` reaps the children."""
    def stop(_signum, _frame):
        raise SystemExit(143)
    signal.signal(signal.SIGTERM, stop)


MAXRSS_UNIT = 1 if sys.platform == 'darwin' else 1024    # `ru_maxrss`: bytes on macOS, kB on Linux


class _Children:
    """The children of one attempt: spawned, reaped by `wait4`, and killed by pid."""

    def __init__(self, workdir, started, on_spawn):
        self.workdir, self.started, self.on_spawn = pathlib.Path(workdir), started, on_spawn
        self.all, self.handles = [], {}

    def now(self):
        return time.monotonic() - self.started

    def spawn(self, contestant, phase):
        index = len(self.all)
        out = self.workdir / f'{index}-{contestant["name"]}-{phase}.stdout'
        err = self.workdir / f'{index}-{contestant["name"]}-{phase}.stderr'
        cpus = contestant.get('cpus')
        pin = (lambda: os.sched_setaffinity(0, cpus)) if cpus else None
        with open(out, 'w') as o, open(err, 'w') as e:
            start = self.now()
            handle = subprocess.Popen(contestant['argv'], stdout=o, stderr=e, stdin=subprocess.DEVNULL,
                                      preexec_fn=pin)
        child = dict(name=contestant['name'], phase=phase, workers=contestant['workers'], pid=handle.pid,
                     start_s=start, end_s=None, exit=None, signal=None, killed=False, kill_latency_s=None,
                     cpu_s=None, maxrss_bytes=None, reply=None, stdout=str(out))
        self.all.append(child)
        self.handles[handle.pid] = handle
        if self.on_spawn:
            self.on_spawn(child)
        return child

    def _reaped(self, child, status, usage):
        child['end_s'] = self.now()
        code = os.waitstatus_to_exitcode(status)
        child['exit'] = code if code >= 0 else None
        child['signal'] = -code if code < 0 else None
        child['cpu_s'] = usage.ru_utime + usage.ru_stime
        child['maxrss_bytes'] = usage.ru_maxrss * MAXRSS_UNIT
        self.handles[child['pid']].returncode = code     # `Popen` must not wait for it again
        child['reply'] = parse_reply(pathlib.Path(child['stdout']).read_text(errors='replace'))

    def poll(self, child):
        """Whether the child has exited; reaps it if so."""
        if child['end_s'] is not None:
            return True
        pid, status, usage = os.wait4(child['pid'], os.WNOHANG)
        if pid == 0:
            return False
        self._reaped(child, status, usage)
        return True

    def kill(self, child, sig=signal.SIGKILL):
        """Signals a live child and waits for it: the time to its reaping is inside the clock."""
        if self.poll(child):
            return
        sent = self.now()
        os.kill(child['pid'], sig)
        _, status, usage = os.wait4(child['pid'], 0)
        self._reaped(child, status, usage)
        child['killed'], child['kill_latency_s'] = True, child['end_s'] - sent

    def reap_all(self):
        for child in self.all:
            if child['end_s'] is None:
                try:
                    self.kill(child)
                except (ProcessLookupError, ChildProcessError):
                    child['end_s'] = self.now()


def race(contestants, *, probe_s, variant, wall_s, memory_kb, workdir, static=None, restart=None,
         rss=resident_kb, rss_every_s=0.2, poll_s=0.002, on_poll=None, on_spawn=None):
    """One attempt: a race of two contestants, or one contestant alone (`probe_s` None).

    A contestant is `dict(name, argv, workers)`. `static` is called inside the clock and returns
    the route to keep when the probe ends with no finisher; `restart[name]` is the contestant to
    start in its place under `variant` "restart". Every child is reaped before this returns or
    raises."""
    if len(contestants) not in (1, 2) or (len(contestants) == 2) != (probe_s is not None):
        raise ValueError('a race has two contestants and a probe; a solo attempt has one and none')
    if probe_s is not None and variant not in VARIANTS:
        raise ValueError(f'variant {variant!r}')
    started = time.monotonic()
    children = _Children(workdir, started, on_spawn)
    result = dict(status=None, stop_class=None, winner=None, decided_by=None, reply=None,
                  static=None, route_s=0.0, probe_s=probe_s, variant=variant)
    peak_kb, last_rss = 0, -1e9
    try:
        if probe_s is not None:
            result['static'] = static()
            result['route_s'] = children.now()
        live = [children.spawn(c, 'probe') for c in contestants]
        phase, winner = 'probe', None
        while True:
            now = children.now()
            for child in list(live):
                if children.poll(child):
                    live.remove(child)
                    if winner is None and complete(child['reply']):
                        winner = child
            if on_poll:
                on_poll(children.all, now)
            if winner is not None:
                result.update(status='complete', winner=winner['name'], reply=winner['reply'])
                if result['decided_by'] is None:
                    result['decided_by'] = 'solo' if probe_s is None else 'finished-in-probe'
                break
            if not live:
                last = children.all[-1]['reply'] or {}
                result.update(status='stopped', stop_class=stop_status(last))
                break
            if now - last_rss >= rss_every_s:
                last_rss = now
                total = sum(rss([c['pid'] for c in live]).values())
                peak_kb = max(peak_kb, total)
                if total > memory_kb:
                    result.update(status='memory-stop', stop_class='memory-stop')
                    break
            if now >= wall_s:
                result.update(status='timeout', stop_class='timeout')
                break
            if phase == 'probe' and probe_s is not None and now >= probe_s:
                kept, why = decide([c['name'] for c in live], result['static'])
                result['decided_by'] = why
                for child in list(live):
                    if child['name'] != kept or variant == 'restart':
                        children.kill(child)
                        live.remove(child)
                if variant == 'restart':
                    live = [children.spawn(restart[kept], 'restart')]
                phase = 'final'
                continue
            time.sleep(poll_s)
    finally:
        children.reap_all()
    done = children.all
    result.update(elapsed_s=children.now(), children=done, thread_seconds=thread_seconds(done),
                  cpu_seconds=sum(c['cpu_s'] or 0.0 for c in done), peak_workers=peak_workers(done),
                  peak_rss_kb=peak_kb, sum_maxrss_bytes=sum(c['maxrss_bytes'] or 0 for c in done))
    return result


# ---------------------------------------------------------------------------------------------
# The commands.

def solo(matrix, record, rid, engine, *, workers, memory_bytes, wall_s, extra=()):
    argv = [str(matrix), '--catalog', str(record), '--id', rid, '--task', 'gb', '--engine', engine,
            '--workers', str(workers), '--wall-s', str(wall_s), '--memory-ceiling', str(memory_bytes),
            *extra]
    return dict(name=engine, workers=workers, argv=argv)


def split_cpus(cpus):
    """An affinity mask as two halves in CPU order, one a contestant."""
    ordered = sorted(cpus)
    if not ordered or len(ordered) % 2:
        raise ValueError(f'{len(ordered)} CPUs do not split in two')
    return ordered[:len(ordered) // 2], ordered[len(ordered) // 2:]


def commands(matrix, record, rid, *, workers, memory_bytes, wall_s, cpus=None):
    """(the two probe contestants, {route: its restart}): half of each budget, then the whole.
    With `cpus`, each probe contestant is pinned to one half of them."""
    if workers % 2 or memory_bytes % 2:
        raise ValueError('the race splits an even worker count and an even ceiling in two')
    probe = [solo(matrix, record, rid, e, workers=workers // 2, memory_bytes=memory_bytes // 2, wall_s=wall_s)
             for e in ENGINES]
    if cpus is not None:
        for contestant, half in zip(probe, split_cpus(cpus)):
            if len(half) < contestant['workers']:
                raise ValueError(f"{len(half)} CPUs for {contestant['workers']} workers")
            contestant['cpus'] = half
    restart = {e: solo(matrix, record, rid, e, workers=workers, memory_bytes=memory_bytes, wall_s=wall_s)
               for e in ENGINES}
    return probe, restart


def route_engine(route):
    """The forced arm that runs a `--route-only` route."""
    if not isinstance(route, str):
        raise ValueError(f'no route: {route!r}')
    if route.startswith('Signature'):
        return 'sig'
    if route.startswith(('Shipping', 'Conventional')):
        return 'f4'
    raise ValueError(f'unknown route {route!r}')


def static_choice(matrix, record, rid, *, workers, memory_bytes):
    """A callable for `race`: the dispatcher's route at the full count, by `--route-only`."""
    argv = solo(matrix, record, rid, 'adaptive', workers=workers, memory_bytes=memory_bytes,
                wall_s=BUDGET_S, extra=('--route-only',))['argv']

    def read():
        out = subprocess.run(argv, capture_output=True, text=True)
        return route_engine(parse_reply(out.stdout).get('route'))
    return read


def schedule(rows, ks=KS, repetitions=REPETITIONS):
    """Every cell, rows in turn, a row's arms rotated one place per repetition."""
    arms = ['f4', 'sig', 'adaptive'] + [f'race-{v}-k{k}' for k in ks for v in VARIANTS]
    cells = []
    for row in rows:
        for rep in range(repetitions):
            shift = rep % len(arms)
            cells += [dict(row=row, arm=arm, rep=rep) for arm in arms[shift:] + arms[:shift]]
    return cells


def record_path(records, rid):
    return pathlib.Path(records) / f'{rid}.json'


def compiler_running():
    """Whether a `rustc` of any session is running: by exact process name, never by command line."""
    return subprocess.run(['pgrep', '-x', 'rustc'], capture_output=True).returncode == 0


def slim(result):
    """A result as a record: each child's reply kept without its long arrays."""
    out = dict(result)
    out['children'] = [dict(c, reply={k: v for k, v in (c['reply'] or {}).items()
                                      if not isinstance(v, (list, dict)) or k == 'heartbeat'})
                       for c in result['children']]
    reply = result.get('reply') or {}
    out['reply'] = None
    out['basis_sha256'] = reply.get('basis_sha256')
    out['call_ns'] = reply.get('call_ns')
    out['route'] = reply.get('route')
    return out


def attempt(a, cell, workdir):
    """One scheduled cell, as a record."""
    rid, arm = cell['row'], cell['arm']
    record = record_path(a.records, rid)
    budget = dict(workers=WORKERS, memory_bytes=MEMORY_BYTES, wall_s=BUDGET_S)
    load, compiler = os.getloadavg()[0], compiler_running()
    if arm.startswith('race-'):
        _, variant, k = arm.split('-')
        probe, restart = commands(a.matrix, record, rid, **budget)
        result = race(probe, probe_s=int(k[1:]), variant=variant, restart=restart, wall_s=BUDGET_S,
                      memory_kb=MEMORY_BYTES // 1024, workdir=workdir,
                      static=static_choice(a.matrix, record, rid, workers=WORKERS, memory_bytes=MEMORY_BYTES))
    else:
        result = race([solo(a.matrix, record, rid, arm, **budget)], probe_s=None, variant=None,
                      wall_s=BUDGET_S + HARNESS_MARGIN_S, memory_kb=MEMORY_BYTES // 1024, workdir=workdir)
    row = next(r for r in ROWS if r['id'] == rid)
    return dict(slim(result), kind='attempt', row=rid, family=row['family'], role=row['role'], arm=arm,
                rep=cell['rep'], workers=WORKERS, budget_s=BUDGET_S, memory_bytes=MEMORY_BYTES,
                load1=load, compiler_at_start=compiler, compiler_at_end=compiler_running())


def journal_done(path, key):
    if not path.exists():
        return set()
    return {key(json.loads(line)) for line in path.read_text().splitlines() if line.strip()}


def append(path, record):
    with path.open('a') as f:
        f.write(json.dumps(record, sort_keys=True) + '\n')


def cmd_run(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    journal = out / 'attempts.jsonl'
    done = journal_done(journal, lambda r: (r['row'], r['arm'], r['rep']))
    rows = [r['id'] for r in ROWS if a.only is None or a.only in r['id']]
    cells = schedule(rows, repetitions=a.repetitions)
    began = time.monotonic()
    for index, cell in enumerate(cells, 1):
        if (cell['row'], cell['arm'], cell['rep']) in done:
            continue
        workdir = out / 'raw' / f"{cell['row']}-{cell['arm']}-{cell['rep']}"
        workdir.mkdir(parents=True, exist_ok=True)
        waited = time.monotonic()
        while compiler_running() and time.monotonic() - waited < 1800:     # the one start condition
            time.sleep(5)
        waited = round(time.monotonic() - waited, 1)
        record = dict(attempt(a, cell, workdir), waited_s=waited)
        append(journal, record)
        print(f"{index}/{len(cells)} {cell['row']} {cell['arm']} rep {cell['rep']}: {record['status']} "
              f"{record['elapsed_s']:.3f} s, winner {record['winner']} ({record['decided_by']}), "
              f"load {record['load1']:.1f}, total {time.monotonic() - began:.0f} s", flush=True)


# ---------------------------------------------------------------------------------------------
# Step 1: do the stops bind?

def stop_attempt(matrix, record, rid, engine, workers, limit, workdir, grace=None, sig=None):
    """One attempt under `--wall-s limit`, or one signalled from outside at `SIGNAL_AT_S`."""
    extra = () if grace is None else ('--wall-grace-s', str(grace))
    contestant = solo(matrix, record, rid, engine, workers=workers, memory_bytes=MEMORY_BYTES,
                      wall_s=limit, extra=extra)
    started = time.monotonic()
    children = _Children(workdir, started, None)
    seen = dict(rss_at_signal_kb=None, signal=None, signal_latency_s=None, rss_after_kb=None)
    hard = limit + (10 if grace is None else grace) + 180     # the harness-side kill of this probe
    try:
        child = children.spawn(contestant, 'stop')
        while not children.poll(child):
            now = children.now()
            if sig is not None and now >= SIGNAL_AT_S and seen['signal'] is None:
                seen['rss_at_signal_kb'] = resident_kb([child['pid']]).get(child['pid'])
                sent = children.now()
                os.kill(child['pid'], sig)
                _, status, usage = os.wait4(child['pid'], 0)
                children._reaped(child, status, usage)
                seen.update(signal=int(sig), signal_latency_s=child['end_s'] - sent,
                            rss_after_kb=resident_kb([child['pid']]).get(child['pid'], 0))
                break
            if now >= hard:
                children.kill(child)
                break
            time.sleep(0.002)
    finally:
        children.reap_all()
    reply = child['reply'] or {}
    return dict(kind='stop', row=rid, engine=engine, workers=workers, limit_s=limit, grace_s=grace,
                process_wall_s=child['end_s'], overrun_s=child['end_s'] - limit,
                status=reply.get('status'), stopped_by=reply.get('stopped_by'), error=reply.get('error'),
                stop_class=reply.get('stop_class'), call_ns=reply.get('call_ns'),
                exit=child['exit'], exit_signal=child['signal'], harness_killed=child['killed'],
                maxrss_bytes=child['maxrss_bytes'], cpu_s=child['cpu_s'], load1=os.getloadavg()[0],
                compiler=compiler_running(), **seen)


def stop_plan():
    plan = []
    for rid in STOP_ROWS:
        for engine in STOP_ENGINES:
            for workers, limits in STOP_LIMITS.items():
                plan += [dict(row=rid, engine=engine, workers=workers, limit=limit, grace=None, sig=None)
                         for limit in limits]
            plan.append(dict(row=rid, engine=engine, workers=8, limit=5, grace=1, sig=None))
            plan += [dict(row=rid, engine=engine, workers=8, limit=600, grace=None, sig=int(s))
                     for s in (signal.SIGTERM, signal.SIGKILL)]
    return plan


def cmd_stops(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    journal = out / 'stops.jsonl'

    def key(r):
        return (r['row'], r['engine'], r['workers'], r['limit_s'], r['grace_s'], r['signal'])
    done = journal_done(journal, key)
    finishes = {}       # (row, engine, workers) -> a limit it completed under: longer ones are skipped
    for index, cell in enumerate(stop_plan()):
        if a.only is not None and a.only not in f"{cell['row']} {cell['engine']}":
            continue
        if (cell['row'], cell['engine'], cell['workers'], cell['limit'], cell['grace'], cell['sig']) in done:
            continue
        short = finishes.get((cell['row'], cell['engine'], cell['workers']))
        if short is not None and (cell['sig'] is None and cell['limit'] >= short or cell['sig'] is not None):
            append(journal, dict(kind='stop', row=cell['row'], engine=cell['engine'], workers=cell['workers'],
                                 limit_s=cell['limit'], grace_s=cell['grace'], signal=cell['sig'],
                                 status='not-run', reason=f'completes under a {short} s limit'))
            continue
        workdir = out / 'raw-stops' / str(index)
        workdir.mkdir(parents=True, exist_ok=True)
        record = stop_attempt(a.matrix, record_path(a.records, cell['row']), cell['row'], cell['engine'],
                              cell['workers'], cell['limit'], workdir, cell['grace'],
                              None if cell['sig'] is None else signal.Signals(cell['sig']))
        if record['status'] == 'complete':
            for w in (4, 8):        # a row an engine finishes at 8 or 4 is not a stop fixture for it
                finishes.setdefault((cell['row'], cell['engine'], w), cell['limit'])
        append(journal, record)
        print(f"{cell['row']} {cell['engine']} w{cell['workers']} limit {cell['limit']} grace {cell['grace']} "
              f"signal {cell['sig']}: {record['status']} by {record['stopped_by']}, wall "
              f"{record['process_wall_s']:.2f} s, overrun {record['overrun_s']:+.2f} s, "
              f"signal latency {record['signal_latency_s']}", flush=True)


# ---------------------------------------------------------------------------------------------
# What is visible from outside at each probe length.

def cmd_observe(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    journal = out / 'observe.jsonl'
    done = journal_done(journal, lambda r: (r['row'], r['engine']))
    for row in ROWS:
        rid = row['id']
        if a.only is not None and a.only not in rid:
            continue
        for engine in ENGINES:
            if (rid, engine) in done:
                continue
            workdir = out / 'raw-observe' / f'{rid}-{engine}'
            workdir.mkdir(parents=True, exist_ok=True)
            beat = workdir / 'beat.json'
            contestant = solo(a.matrix, record_path(a.records, rid), rid, engine, workers=WORKERS // 2,
                              memory_bytes=MEMORY_BYTES // 2, wall_s=BUDGET_S,
                              extra=('--heartbeat', str(beat), '--heartbeat-s', '1'))
            beats, pending = {}, list(KS)

            def look(children, now):
                while pending and now >= pending[0]:
                    k = pending.pop(0)
                    try:
                        beats[k] = json.loads(beat.read_text())
                    except (OSError, ValueError):
                        beats[k] = None
            result = race([contestant], probe_s=None, variant=None, wall_s=KS[-1] + 0.5,
                          memory_kb=MEMORY_BYTES // 1024, workdir=workdir, on_poll=look)
            append(journal, dict(kind='observe', row=rid, family=row['family'], role=row['role'], engine=engine,
                                 workers=WORKERS // 2, status=result['status'], elapsed_s=result['elapsed_s'],
                                 beats={str(k): v for k, v in beats.items()}))
            print(f"{rid} {engine}: {result['status']} at {result['elapsed_s']:.2f} s, beats at "
                  f"{sorted(k for k, v in beats.items() if v)}", flush=True)


def cmd_half(a):
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    journal = out / 'half.jsonl'
    done = journal_done(journal, lambda r: (r['row'], r['rep']))
    for row in ROWS:
        rid = row['id']
        if row['role'] == 'failure' or (a.only is not None and a.only not in rid):
            continue
        for repetition in range(REPETITIONS):
            if (rid, repetition) in done:
                continue
            workdir = out / 'raw-half' / f'{rid}-{repetition}'
            workdir.mkdir(parents=True, exist_ok=True)
            while compiler_running():
                time.sleep(5)
            load = os.getloadavg()[0]
            contestant = solo(a.matrix, record_path(a.records, rid), rid, 'adaptive', workers=WORKERS // 2,
                              memory_bytes=MEMORY_BYTES // 2, wall_s=BUDGET_S)
            result = race([contestant], probe_s=None, variant=None, wall_s=BUDGET_S + HARNESS_MARGIN_S,
                          memory_kb=MEMORY_BYTES // 2048, workdir=workdir)
            append(journal, dict(slim(result), kind='half', row=rid, family=row['family'], role=row['role'],
                                 arm='adaptive', rep=repetition, workers=WORKERS // 2, budget_s=BUDGET_S,
                                 memory_bytes=MEMORY_BYTES // 2, load1=load))
            print(f"{rid} rep {repetition}: {result['status']} {result['elapsed_s']:.3f} s, load {load:.1f}", flush=True)


# ---------------------------------------------------------------------------------------------
# The inputs.

def load(name, path):
    import importlib.machinery
    import importlib.util
    loader = importlib.machinery.SourceFileLoader(name, str(path))
    module = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, loader))
    loader.exec_module(module)
    return module


def cmd_records(a):
    """One catalog record a row. A campaign row is held to its frozen identity
    (`research/1442-campaign/manifest.json`); a Kipnis-Shamir row to the bytes M43 R read
    (`research/2275-dispatch-rules/rows.py`); a seeded bilinear row to the features #1858 recorded
    for it, where it recorded any."""
    sys.path.insert(0, str(ROOT / 'tools'))
    panel = load('wide_panel', ROOT / 'research/1934-wide-panel/panel.py')
    rules = load('dispatch_rules', ROOT / 'research/2275-dispatch-rules/rows.py')
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    wanted = a.rows or sorted({r['id'] for r in ROWS} | set(STOP_ROWS))
    features, m43 = rules.recorded_features(), rules.m43_hashes()
    (out / 'ks').mkdir(exist_ok=True)
    for rid in wanted:
        path = record_path(out, rid)
        if rid.startswith('bilinear-'):
            name = rid.split('@')[0]
            line = subprocess.run([str(a.exporter), name], check=True, capture_output=True, text=True).stdout
            record = rules.sparse_record(json.loads(line), a.commit)
            path.write_text(json.dumps([record], indent=1) + '\n')
            reply = parse_reply(subprocess.run(
                [str(pathlib.Path(a.bin) / 'm34_matrix'), '--catalog', str(path), '--id', rid, '--workers', '1',
                 '--task', 'gb', '--engine', 'adaptive', '--route-only'], check=True, capture_output=True,
                text=True).stdout)
            read = {k: reply['features'][k] for k in rules.FEATURES}
            if name in features and read != features[name]:
                raise SystemExit(f'{rid}: features {read} are not the recorded {features[name]}')
            check = "features equal #1858's records" if name in features else 'no recorded features'
        elif rid.startswith('minrank-ks-'):
            made, _, _ = rules.kipnis_shamir(rid, out / 'ks', m43)
            path.write_bytes(made.read_bytes())
            check = "bytes equal M43 R's record"
        else:
            record = panel.generate(rid, a.bin, a.commit, air=a.air)
            path.write_text(json.dumps([record]) + '\n')    # compact: the chain row is 130 MB so
            check = 'campaign identity or regenerated'
        print(f'{rid}\t{panel.sha256_file(path)}\t{check}', flush=True)


def cmd_one(a):
    """One race, one reply line: the survivor's reply, `status` the race's, and the footprint."""
    import tempfile
    cpus = sorted(os.sched_getaffinity(0)) if a.split_cpus else None
    budget = dict(workers=a.workers, memory_bytes=a.memory_ceiling, wall_s=a.wall_s)
    probe, restart = commands(a.matrix, a.catalog, a.id, cpus=cpus, **budget)

    def static():
        argv = solo(a.matrix, a.catalog, a.id, 'adaptive', extra=('--route-only',), **budget)['argv']
        return route_engine(parse_reply(subprocess.run(argv, capture_output=True, text=True).stdout).get('route'))
    with tempfile.TemporaryDirectory() as workdir:
        result = race(probe, probe_s=a.k, variant=a.variant, restart=restart, wall_s=a.wall_s,
                      memory_kb=a.memory_ceiling // 1024, workdir=workdir, static=static)
    record = slim(result)
    for child in record['children']:
        child.pop('stdout', None)
    reply = dict(result['reply'] or {}, status=result['status'], race=dict(record, reply=None))
    if result['status'] != 'complete':
        reply['stop_class'] = result['stop_class']
    print(json.dumps(reply, sort_keys=True))


def listing():
    lines = [f'#{ISSUE}: {WORKERS} workers ({WORKERS // 2} + {WORKERS // 2} in the probe), one ceiling of '
             f'{MEMORY_BYTES // GIB} GiB, a wall of {BUDGET_S} s an attempt, k in {KS} s, '
             f'{REPETITIONS} repetitions', f'held out from the choice of k: {", ".join(HELD_OUT)}', '']
    lines += [f"{r['role']:8} {r['family']:20} {r['id']}" for r in ROWS]
    lines += ['', 'step 1 rows: ' + ', '.join(STOP_ROWS)]
    return '\n'.join(lines)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('list')
    r = sub.add_parser('records')
    r.add_argument('--bin', required=True)
    r.add_argument('--exporter', required=True)
    r.add_argument('--commit', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--air')
    r.add_argument('rows', nargs='*')
    for name in ('stops', 'run', 'observe', 'half'):
        s = sub.add_parser(name)
        s.add_argument('--matrix', required=True)
        s.add_argument('--records', required=True)
        s.add_argument('--out', required=True)
        s.add_argument('--only')
        if name == 'run':
            s.add_argument('--repetitions', type=int, default=REPETITIONS)
    o = sub.add_parser('one')
    for flag in ('--matrix', '--catalog', '--id'):
        o.add_argument(flag, required=True)
    for flag in ('--workers', '--memory-ceiling', '--wall-s', '--k'):
        o.add_argument(flag, type=int, required=True)
    o.add_argument('--variant', choices=VARIANTS, required=True)
    o.add_argument('--split-cpus', action='store_true')
    a = p.parse_args()
    install_term_handler()
    if a.command == 'list':
        print(listing())
    else:
        {'records': cmd_records, 'stops': cmd_stops, 'run': cmd_run, 'observe': cmd_observe, 'one': cmd_one, 'half': cmd_half}[a.command](a)


if __name__ == '__main__':
    sys.exit(main())
