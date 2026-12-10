#!/usr/bin/env python3
"""The dispatcher beside its forced routes and team sizes (#1805): run the cells, print the tables.

    count.py run    --binary m34_matrix --rows rows.json --out runs.jsonl [--set guard,...]
                    [--arms adaptive,sig,f4] [--workers 1,8,16,32] [--extra NAME=FLAGS]
    count.py tables runs.jsonl[.gz] [more ...]

`rows.json` lists rows as `{"set", "name", "record", "id", "flags", "workers"?}`. One cell is one
`m34_matrix --catalog RECORD --id ID --workers W --engine ARM` process. With `--first-cpu` it is
held to W adjacent CPUs by `taskset`, with no reservation: these are development reads. A cell under `--repeat-under` seconds is read three times and its median kept.
A forced arm is given a wall of `--forced-factor` times the dispatcher's call at the same count
(at least 60 s): past that it cannot be the fastest forced arm. `--extra rules="--row-sized-team ..."` adds a dispatcher arm named `rules` with those flags.

The regret of a count is the dispatcher's call over the fastest forced arm at a team of at most
that count.
"""
import argparse
import gzip
import json
import os
import shlex
import statistics
import subprocess
import sys
import time
from pathlib import Path

FORCED = ('sig', 'f4')


def cpu_set(text):
    cpus = set()
    for part in text.split(','):
        low, _, high = part.partition('-')
        cpus.update(range(int(low), int(high or low) + 1))
    return cpus


def allowed_cpus():
    for line in Path('/proc/self/status').read_text().splitlines():
        if line.startswith('Cpus_allowed_list:'):
            return line.split(':', 1)[1].strip()
    return ''


def pinning(workers, first_cpu, cpu_list):
    """The CPU list a cell of `workers` is held to: the first `workers` CPUs of `--cpu-list`, or
    `--first-cpu` and the next `workers - 1`. None when neither is given."""
    if cpu_list:
        cpus = sorted(cpu_set(cpu_list))
        if len(cpus) < workers:
            sys.exit(f'count: --cpu-list names {len(cpus)} CPUs, fewer than {workers} workers')
        return ','.join(str(c) for c in cpus[:workers])
    if first_cpu is not None:
        return f'{first_cpu}-{first_cpu + workers - 1}'
    return None


def attempt(binary, row, arm, engine, workers, extra, cpus, wall=None):
    allowed = allowed_cpus()
    # A reservation (`tools/bench-reserve.sh`) can take CPUs out of this session's cpuset mid-run;
    # `taskset` then pins to what is left, and the cell is read on fewer cores than its team.
    if cpus is not None and not cpu_set(cpus) <= cpu_set(allowed):
        print(f'count: CPUs {cpus} are not all in this session\'s cpuset ({allowed}); stopping',
              file=sys.stderr)
        sys.exit(2)
    pin = [] if cpus is None else ['taskset', '-c', cpus]
    flags = list(row['flags'])
    at = flags.index('--wall-s') + 1
    if wall is not None:
        flags[at] = str(min(int(flags[at]), wall))
    wall = int(flags[at])
    argv = pin + [binary, '--catalog', row['record'], '--id', row['id'], '--workers', str(workers),
                  '--engine', engine] + flags + extra
    started = time.time()
    process = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        out, err = process.communicate(timeout=wall + 120)
        killed = False
    except subprocess.TimeoutExpired:
        process.kill()
        out, err = process.communicate()
        killed = True
    reply = None
    for line in out.splitlines():
        if line.startswith('{'):
            reply = json.loads(line)
            reply['seconds'] = reply['call_ns'] / 1e9 if reply.get('call_ns') else None
    return dict(set=row['set'], row=row['name'], id=row['id'], arm=arm, engine=engine,
                workers=workers, extra=extra, cpus=cpus, allowed=allowed, started=round(started),
                process_seconds=round(time.time() - started, 3),
                load1=os.getloadavg()[0], returncode=process.returncode, killed=killed,
                reply=reply, stderr=err[-400:] if reply is None else '')


def run(a):
    rows = [r for r in json.loads(Path(a.rows).read_text()) if not a.set or r['set'] in a.set.split(',')]
    arms = [(name, name, []) for name in a.arms.split(',') if name]
    for spec in a.extra:
        name, flags = spec.split('=', 1)
        name, _, engine = name.partition(':')
        arms.append((name, engine or 'adaptive', shlex.split(flags)))
    counts = [int(w) for w in a.workers.split(',')]
    with open(a.out, 'a') as out:
        for row in rows:
            for workers in [w for w in counts if w in row.get('workers', counts)]:
                dispatched = None
                for arm, engine, extra in arms:
                    if arm in row.get('skip', {}).get(str(workers), []):
                        continue
                    # A forced arm slower than `--forced-factor` times the dispatcher's call at this
                    # count is not the fastest forced arm, and is stopped there.
                    wall = None
                    if arm in FORCED and dispatched is not None:
                        wall = max(60, int(a.forced_factor * dispatched) + 1)
                    repeats = 1
                    done = 0
                    while done < repeats:
                        record = attempt(a.binary, row, arm, engine, workers, extra,
                                         pinning(workers, a.first_cpu, a.cpu_list), wall)
                        out.write(json.dumps(record) + '\n')
                        out.flush()
                        done += 1
                        seconds = (record['reply'] or {}).get('seconds')
                        if done == 1 and seconds is not None and seconds < a.repeat_under:
                            repeats = 3
                        if arm == 'adaptive' and (record['reply'] or {}).get('status') == 'complete':
                            dispatched = seconds
                    print(row['name'], workers, arm, seconds, file=sys.stderr, flush=True)


def load(paths):
    for path in paths:
        opener = gzip.open if str(path).endswith('.gz') else open
        with opener(path, 'rt') as handle:
            for line in handle:
                if line.strip():
                    yield json.loads(line)


def cells(records):
    """(set, row) -> (arm, workers) -> list of replies, in file order."""
    table = {}
    for r in records:
        table.setdefault((r['set'], r['row']), {}).setdefault((r['arm'], r['workers']), []).append(r)
    return table


def seconds(attempts):
    """The median call seconds of a cell's completed attempts; None when none completed."""
    done = [a['reply']['seconds'] for a in attempts
            if a['reply'] and a['reply'].get('status') == 'complete']
    return statistics.median(done) if done else None


def route(attempts):
    reply = attempts[-1]['reply'] or {}
    name = str(reply.get('route') or reply.get('error') or reply.get('status', '?'))
    for long, short in (('Shipping(Fallback(', 'F4 after '), ('Shipping(', 'F4: ')):
        if name.startswith(long):
            name = short + name[len(long):].split(' ')[0].split('{')[0].rstrip(')')
    return name, reply.get('team')


def fastest_forced(row, count):
    best = None
    for (arm, team), attempts in row.items():
        s = seconds(attempts)
        if arm in FORCED and team <= count and s is not None and (best is None or s < best[0]):
            best = (s, arm, team)
    return best


def fmt(value):
    if value is None:
        return '–'
    return f'{value:.2f}' if value < 10 else f'{value:.1f}'


def tables(a):
    table = cells(load(a.records))
    dispatchers = sorted({arm for row in table.values() for arm, _ in row if arm not in FORCED})
    counts = sorted({w for row in table.values() for _, w in row})
    for dispatcher in dispatchers:
        print(f'## Dispatcher arm `{dispatcher}`: call seconds, route and team, beside the forced arms\n')
        print('| Set | Row | Count | Dispatcher | Route | Team | sig | f4 | Fastest forced | Regret |')
        print('|---|---|--:|--:|---|--:|--:|--:|---|--:|')
        worst, over, counted = {}, [], 0
        for (group, name), row in sorted(table.items()):
            for count in counts:
                if (dispatcher, count) not in row:
                    continue
                mine = seconds(row[(dispatcher, count)])
                where, team = route(row[(dispatcher, count)])
                best = fastest_forced(row, count)
                forced = [fmt(seconds(row[(arm, count)])) if (arm, count) in row else '–' for arm in FORCED]
                regret = mine / best[0] if mine and best else None
                # A forced call under the floor is a timer reading, not a route.
                timed = regret is not None and best[0] >= a.floor
                if timed:
                    counted += 1
                    worst[count] = max(worst.get(count, 0), regret)
                    if regret > a.gate:
                        over.append(f'{name} at {count} ({fmt(regret)})')
                best_text = f'{best[1]} at {best[2]}: {fmt(best[0])}' if best else '–'
                print(f'| {group} | {name} | {count} | {fmt(mine)} | {where} | {team if team is not None else "–"} '
                      f'| {forced[0]} | {forced[1]} | {best_text} | {fmt(regret) if timed or regret is None else "(" + fmt(regret) + ")"} |')
        print(f'\nWorst regret by count, over the cells whose fastest forced call is at least {a.floor} s: '
              + ', '.join(f'{c}: {fmt(r)}' for c, r in sorted(worst.items())))
        print(f'\n{len(over)} of {counted} such cells are over {a.gate}: ' + ('; '.join(over) or 'none') + '\n')
    for dispatcher in dispatchers:
        print(f'## Team: `{dispatcher}` at each count over its own fastest call at that count or fewer\n')
        print('| Set | Row | ' + ' | '.join(str(c) for c in counts) + ' | Worst | At |')
        print('|---|---|' + '--:|' * (len(counts) + 2))
        for (group, name), row in sorted(table.items()):
            calls = [seconds(row[(dispatcher, c)]) if (dispatcher, c) in row else None for c in counts]
            worst, at = None, None
            for i, call in enumerate(calls):
                earlier = [x for x in calls[:i + 1] if x is not None]
                if call is not None and earlier and (worst is None or call / min(earlier) > worst):
                    worst, at = call / min(earlier), counts[i]
            print(f'| {group} | {name} | ' + ' | '.join(fmt(c) for c in calls) + f' | {fmt(worst)} | {at} |')
        print()
    if len(dispatchers) > 1:
        print('## Rows whose route or team differs between dispatcher arms\n')
        print('| Set | Row | Count | ' + ' | '.join(dispatchers) + ' |')
        print('|---|---|--:|' + '---|' * len(dispatchers))
        for (group, name), row in sorted(table.items()):
            for count in counts:
                seen = [route(row[(d, count)]) if (d, count) in row else None for d in dispatchers]
                if len({s for s in seen if s is not None}) > 1:
                    text = [f'{s[0]}, team {s[1]}, {fmt(seconds(row[(d, count)]))} s' if s else '–'
                            for s, d in zip(seen, dispatchers)]
                    print(f'| {group} | {name} | {count} | ' + ' | '.join(text) + ' |')
    print('\n## Digests\n')
    mixed = 0
    for (group, name), row in sorted(table.items()):
        digests = {a['reply'].get('basis_sha256') for attempts in row.values() for a in attempts
                   if a['reply'] and a['reply'].get('status') == 'complete'}
        if len(digests) > 1:
            mixed += 1
            print(f'- `{name}`: {len(digests)} digests')
    print(f'{len(table) - mixed} of {len(table)} rows return one basis digest from every completed arm.')


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--binary', required=True)
    r.add_argument('--rows', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--set', default='')
    r.add_argument('--arms', default='adaptive,sig,f4')
    r.add_argument('--workers', default='1,8,16,32')
    r.add_argument('--extra', action='append', default=[])
    r.add_argument('--repeat-under', type=float, default=20.0)
    r.add_argument('--forced-factor', type=float, default=4.0)
    r.add_argument('--first-cpu', type=int, help='taskset each cell to this CPU and the next W - 1')
    r.add_argument('--cpu-list', help='taskset each cell to the first W CPUs of this list instead')
    r.set_defaults(run=run)
    t = sub.add_parser('tables')
    t.add_argument('records', nargs='+')
    t.add_argument('--floor', type=float, default=0.05, help='forced seconds under which a regret is not counted')
    t.add_argument('--gate', type=float, default=1.10)
    t.set_defaults(run=tables)
    a = p.parse_args()
    a.run(a)


if __name__ == '__main__':
    main()
