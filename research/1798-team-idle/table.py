#!/usr/bin/env python3
"""Tables from `m34_matrix --engine sig --team-idle` replies (#1798).

    table.py collect REPLY... > records.jsonl    one line per reply
    table.py table records.jsonl[.gz]            the tables, as Markdown
    table.py cost records.jsonl[.gz]             the instrument's own cost, from the `arm` labels

A reply is the JSON object `m34_matrix` prints. `collect` keeps the fields the tables read and
takes an optional `arm=NAME:` prefix on a path, which labels the reply for `cost`. With several
attempts of one row at one worker count, the tables read the one with the median call.
"""
import gzip
import json
import statistics
import sys

WAITS = ('work', 'barrier', 'announcement', 'final', 'helpers', 'join')
KEPT = ('id', 'engine', 'workers', 'call_ns', 'call_cpu_ns', 'basis_sha256', 'team_idle')
# The go rule of M42 package T (docs/MILESTONE-SOLVING-AT-SCALE.md §6): one term holds at least
# this share of the 32-worker call.
GO_SHARE = 0.20
# The arm `cost` compares the others with: a build without the feature.
BASE_ARM = 'off'


def reply(text):
    """The last JSON object in a reply's text: a wrapper may print lines before it."""
    start = text.rfind('\n{')
    return json.loads(text[start + 1 if start >= 0 else 0:])


def collect(paths):
    lines = []
    for path in paths:
        arm = None
        if path.startswith('arm=') and ':' in path:
            arm, path = path[4:].split(':', 1)
        with open(path) as f:
            full = reply(f.read())
        record = {k: full.get(k) for k in KEPT}
        if arm is not None:
            record['arm'] = arm
        lines.append(json.dumps(record, sort_keys=True))
    return lines


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def cells(records):
    """`{(id, workers): record}`: the median-call attempt of each cell that was read."""
    by = {}
    for r in records:
        if r.get('team_idle'):
            by.setdefault((r['id'], r['workers']), []).append(r)
    out = {}
    for key, attempts in by.items():
        attempts.sort(key=lambda r: r['call_ns'])
        out[key] = attempts[(len(attempts) - 1) // 2]
    return dict(sorted(out.items()))


def empty_ns(stage, workers):
    return stage['wall_ns'] * (workers - 1) - stage['seated_ns']


def s(ns):
    return f'{ns / 1e9:.2f}'


def pct(part, whole):
    return f'{100 * part / whole:.0f}%' if whole else '-'


def term(stage):
    """The term a stage's one-thread seconds count towards: its stage clock where the instrument
    splits one (`select` and `insert` are bookkeeping), and the stage itself otherwise."""
    if stage in ('select', 'insert'):
        return 'bookkeeping'
    for clock in ('symbolic', 'interreduction'):
        if stage.startswith(clock + '_'):
            return clock
    return stage


def causes(stage, workers):
    """A stage's idle thread-nanoseconds by cause. A team of `workers` beside a caller that only
    joins it leaves the empty seats negative by the caller's join wait: the two are netted."""
    empty = empty_ns(stage, workers)
    out = {'empty seats': max(empty, 0)}
    out.update({k: stage[f'{k}_wait_ns'] for k in WAITS})
    out['join'] = max(out['join'] + min(empty, 0), 0)
    return out


def idle_seat_ns(stage, workers):
    """The wall for which the seats beside the calling thread did no work, whatever the cause:
    the stage's idle thread-time over those seats. It is the stage's wall for a one-thread stage."""
    return max(stage['idle_ns'], 0) // max(workers - 1, 1)


def terms(idle, any_cause=False):
    """`[(term, ns)]`, largest first: one-thread seconds, or with `any_cause` idle-seat seconds."""
    out = {}
    for st in idle['stages']:
        ns = idle_seat_ns(st, idle['workers']) if any_cause else st['one_thread_ns']
        out[term(st['stage'])] = out.get(term(st['stage']), 0) + ns
    return sorted(out.items(), key=lambda kv: -kv[1])


def go_rule(read, any_cause=False, workers=32, share=GO_SHARE):
    """`{term: [row, ...]}` for every term holding at least `share` of a row's call at `workers`."""
    held = {}
    for (row, w), r in read.items():
        if w != workers:
            continue
        idle = r['team_idle']
        for name, ns in terms(idle, any_cause):
            if ns >= share * idle['wall_ns']:
                held.setdefault(name, []).append(row)
    return held


def table(records):
    read = cells(records)
    out = ['## 1. The call', '',
           'Thread-seconds are wall seconds times the workers. Busy is what the marks did not count',
           'as idle; CPU is the process CPU clock over the same thread-seconds, which also counts',
           'the waits that spin.', '',
           '| Row | Workers | Call s | Thread-s | Busy | Idle | Busy share | CPU share | (busy + spin) / CPU |',
           '|---|--:|--:|--:|--:|--:|--:|--:|--:|']
    for (row, w), r in read.items():
        idle = r['team_idle']
        available = idle['wall_ns'] * w
        cpu = r.get('call_cpu_ns')
        cpu_share = f"{cpu / (r['call_ns'] * w):.2f}" if cpu else '-'
        against = f"{(idle['busy_ns'] + idle['spinning_ns']) / cpu:.2f}" if cpu else '-'
        out.append(f"| {row} | {w} | {s(r['call_ns'])} | {s(available)} | {s(idle['busy_ns'])} "
                   f"| {s(idle['idle_ns'])} | {idle['busy_ns'] / available:.2f} "
                   f"| {cpu_share} | {against} |")

    kinds = ('empty seats',) + WAITS
    out += ['', '## 2. Idle thread-seconds by cause', '',
            'Share of the call\'s thread-seconds. Empty seats are thread-seconds no thread existed',
            'to use; the rest are waits of threads that did.', '',
            '| Row | Workers | Idle | ' + ' | '.join(k.capitalize() for k in kinds) + ' |',
            '|---|--:|--:|' + '--:|' * len(kinds)]
    for (row, w), r in read.items():
        idle = r['team_idle']
        available = idle['wall_ns'] * w
        by_stage = [causes(st, w) for st in idle['stages']]
        out.append(f"| {row} | {w} | {pct(idle['idle_ns'], available)} | "
                   + ' | '.join(pct(sum(c[k] for c in by_stage), available) for k in kinds) + ' |')

    out += ['', '## 3. The stages', '',
            'Per stage: wall seconds and share of the call; the share of its thread-seconds that',
            'were busy; its idle thread-seconds and their largest cause; the one-thread seconds,',
            'the wall for which the seats beside the calling thread had nothing to do; and the',
            'idle-seat seconds, the wall for which those seats did no work whatever the cause.',
            'Stages under a thousandth of the call are left out.', '']
    for (row, w), r in read.items():
        idle = r['team_idle']
        out += [f'**{row}, {w} workers**', '',
                '| Stage | Wall s | Of call | Busy share | Idle thread-s | Largest cause | One-thread s | Idle-seat s |',
                '|---|--:|--:|--:|--:|---|--:|--:|']
        for st in idle['stages']:
            if st['wall_ns'] < idle['wall_ns'] / 1000:
                continue
            cause, most = max(causes(st, w).items(), key=lambda kv: kv[1])
            largest = f"{cause} ({pct(most, st['idle_ns'])})" if st['idle_ns'] > 0 and most > 0 else '-'
            out.append(f"| {st['stage']} | {s(st['wall_ns'])} | {pct(st['wall_ns'], idle['wall_ns'])} "
                       f"| {st['busy_ns'] / (st['wall_ns'] * w):.2f} | {s(st['idle_ns'])} "
                       f"| {largest} | {s(st['one_thread_ns'])} | {s(idle_seat_ns(st, w))} |")
        out.append('')

    out += ['## 4. The two largest terms', '',
            'Seconds and share of the call, by one-thread seconds and by idle-seat seconds. A term',
            'is a stage clock: `select` and `insert` are `bookkeeping`, the `symbolic_*` stages are',
            '`symbolic`, and the two interreduction stages are `interreduction`.', '',
            '| Row | Workers | All one-thread | First | Second | All idle-seat | First | Second |',
            '|---|--:|--:|---|---|--:|---|---|']
    for (row, w), r in read.items():
        idle = r['team_idle']
        cells_out = []
        for any_cause in (False, True):
            ranked = terms(idle, any_cause)
            cells_out.append(pct(sum(ns for _, ns in ranked), idle['wall_ns']))
            cells_out += [f"{name} {s(ns)} ({pct(ns, idle['wall_ns'])})" for name, ns in ranked[:2]]
        out.append(f"| {row} | {w} | " + ' | '.join(cells_out) + ' |')

    for any_cause, kind in ((False, 'one-thread'), (True, 'idle-seat')):
        held = go_rule(read, any_cause)
        out += ['', f'Terms whose {kind} seconds are at least {GO_SHARE:.0%} of a 32-worker call, '
                    'and the rows they hold it on:', '']
        out += [f'- `{name}`: {", ".join(rows)}' for name, rows in sorted(held.items())] or ['- none']
    return out


def cost(records):
    """Median call by arm for each cell, and each arm against `BASE_ARM` (or the first read)."""
    by = {}
    for r in records:
        if r.get('arm'):
            by.setdefault((r['id'], r['workers']), {}).setdefault(r['arm'], []).append(r['call_ns'])
    out = ['| Row | Workers | Arm | Attempts | Median call s | Against `off` |',
           '|---|--:|---|--:|--:|--:|']
    for (row, w), arms in sorted(by.items()):
        base = None
        for arm, calls in sorted(arms.items(), key=lambda kv: kv[0] != BASE_ARM):
            median = statistics.median(calls)
            base = median if base is None else base
            out.append(f'| {row} | {w} | {arm} | {len(calls)} | {s(median)} | {median / base:.3f} |')
    return out


def main(argv):
    if len(argv) >= 3 and argv[1] == 'collect':
        print('\n'.join(collect(argv[2:])))
    elif len(argv) == 3 and argv[1] == 'table':
        print('\n'.join(table(load(argv[2]))))
    elif len(argv) == 3 and argv[1] == 'cost':
        print('\n'.join(cost(load(argv[2]))))
    else:
        print(__doc__, file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
