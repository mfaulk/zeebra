#!/usr/bin/env python3
"""The tables of the bounded race's laptop read (#1946).

    tables.py tables records.jsonl.gz      the tables in tables.md
    tables.py pack DIR --out records.jsonl.gz   the stops, attempts, observe and half journals of a run
    tables.py --self-test

Exit 0: tables printed. Exit 1: a completed attempt disagrees on a row's basis digest, or an
attempt held more than its budget. Exit 2: the records could not be read.

Scoring is `docs/research/online-dispatch.md`'s, on the one worker count this read has. An
attempt's time is its outer clock (`elapsed_s`: the static choice, the probe, a restart and the
joining of every child). An attempt that does not complete costs twice the wall (PAR-2) or ten
times (PAR-10) and is never dropped. The oracle of a repetition is the faster completed forced
route alone at the full count; regret is an arm's PAR-2 cost over it, cost is the same over the
dispatcher's. A cell's figure is the median over its repetitions, paired by repetition. A family
whose every forced call is under 0.3 s is listed and not scored.

The choice of k (`choose`) reads only the families outside `race.HELD_OUT`, and never the
`fixed` rows:

1. the candidates (k, variant) whose worst failure regret is under 3 and whose worst control cost
   is under 1.10: the smallest k, `continue` before `restart`;
2. if there is none, among those under 3 on the failures, the smallest worst control cost;
3. if there is none, the smallest worst failure regret.

The held-out families are then read once at that candidate.
"""
import argparse
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(HERE))
import online_dispatch  # noqa: E402
import race  # noqa: E402
from research_records import iter_jsonl  # noqa: E402

REGRET_BOUND = 3.0
COST_BOUND = 1.10
SHORT_S = 0.3
SOLO = ('f4', 'sig', 'adaptive')


class Finding(Exception):
    pass


def policy_arms(ks=race.KS):
    return [(k, v, f'race-{v}-k{k}') for k in ks for v in race.VARIANTS]


def cost(record, factor=2):
    return record['elapsed_s'] if record['status'] == 'complete' else factor * record['budget_s']


def index(records):
    """{row: {arm: {rep: record}}} of the attempt records, and the rows' declarations."""
    cells = collections.defaultdict(lambda: collections.defaultdict(dict))
    meta = {}
    for r in records:
        if r.get('kind') != 'attempt':
            continue
        if r['rep'] in cells[r['row']][r['arm']]:
            raise Finding(f"duplicate attempt: {r['row']} {r['arm']} rep {r['rep']}")
        cells[r['row']][r['arm']][r['rep']] = r
        meta[r['row']] = dict(family=r['family'], role=r['role'])
    return cells, meta


def check(cells):
    """One digest a row over everything that completed, and no attempt over its budget."""
    for row, arms in cells.items():
        digests = {r['basis_sha256'] for reps in arms.values() for r in reps.values() if r['status'] == 'complete'}
        if len(digests) > 1:
            raise Finding(f'{row}: {len(digests)} basis digests among completed attempts')
        for arm, reps in arms.items():
            for r in reps.values():
                if r['peak_workers'] > r['workers']:
                    raise Finding(f"{row} {arm} rep {r['rep']}: held {r['peak_workers']} workers of {r['workers']}")
                if r['peak_rss_kb'] * 1024 > r['memory_bytes'] and r['status'] != 'memory-stop':
                    raise Finding(f"{row} {arm} rep {r['rep']}: resident sum over the ceiling")


def oracle(arms, rep):
    times = [arms[e][rep]['elapsed_s'] for e in race.ENGINES
             if rep in arms.get(e, {}) and arms[e][rep]['status'] == 'complete']
    return min(times, default=None)


def paired(arms, arm, reference):
    """Per-repetition `arm ÷ reference`, where `reference(rep)` is a time or None."""
    out = []
    for rep, r in sorted(arms.get(arm, {}).items()):
        base = reference(rep)
        if base:
            out.append(cost(r) / base)
    return out


def dispatcher(arms):
    def at(rep):
        r = arms.get('adaptive', {}).get(rep)
        return cost(r) if r else None
    return at


def short_families(cells, meta):
    """The families whose every forced call finished under 0.3 s."""
    slow = set()
    for row, arms in cells.items():
        for e in race.ENGINES:
            if any(r['status'] != 'complete' or r['elapsed_s'] >= SHORT_S for r in arms.get(e, {}).values()):
                slow.add(meta[row]['family'])
    return {m['family'] for m in meta.values()} - slow


def summary(cells, rows, arm, against):
    """`online_dispatch.regret` over `rows`: the cells' median ratios of `arm` against the oracle
    or the dispatcher, with the PAR means and the stops of the arm's attempts."""
    ratios, attempts = {}, []
    for row in rows:
        arms = cells[row]
        base = (lambda rep, arms=arms: oracle(arms, rep)) if against == 'oracle' else dispatcher(arms)
        values = paired(arms, arm, base)
        if values:
            ratios[row, race.WORKERS] = values
        attempts += list(arms.get(arm, {}).values())
    out = online_dispatch.regret(ratios)
    out.update(stops=sum(r['status'] != 'complete' for r in attempts), attempts=len(attempts),
               par2=statistics.fmean(cost(r, 2) for r in attempts) if attempts else None,
               par10=statistics.fmean(cost(r, 10) for r in attempts) if attempts else None)
    return out


def peak_bytes(record):
    """An upper bound on what an attempt held at once, from each child's own high-water mark: the
    probe's children together, or a restart alone, whichever is larger. The polled sum
    (`peak_rss_kb`) is what the ceiling was enforced on; it misses a child shorter than a poll."""
    probe = sum(c.get('maxrss_bytes') or 0 for c in record['children'] if c.get('phase') != 'restart')
    again = max((c.get('maxrss_bytes') or 0 for c in record['children'] if c.get('phase') == 'restart'), default=0)
    return max(probe, again)


def rows_of(meta, role, held_out=None, skip=()):
    """Rows of a role; `held_out` True keeps only the held-out families, False only the others."""
    return [row for row, m in meta.items()
            if m['role'] == role and m['family'] not in skip
            and (held_out is None or (m['family'] in race.HELD_OUT) == held_out)]


def choose(cells, meta, skip=(), ks=race.KS):
    """((k, variant, arm), the rule that picked it, every candidate's fitted bounds)."""
    failures, controls = rows_of(meta, 'failure', False, skip), rows_of(meta, 'control', False, skip)
    scored = []
    for k, variant, arm in policy_arms(ks):
        regret = summary(cells, failures, arm, 'oracle')['worst']
        price = summary(cells, controls, arm, 'dispatcher')['worst']
        if regret is None or price is None:
            continue
        scored.append((k, race.VARIANTS.index(variant), variant, arm, regret, price))
    if not scored:
        return None, 'no candidate has both a failure row and a control row', []
    table = [(k, v, a, r, p) for k, _, v, a, r, p in scored]
    both = [s for s in scored if s[4] < REGRET_BOUND and s[5] < COST_BOUND]
    if both:
        k, _, v, a, _, _ = min(both)
        return (k, v, a), 'rule 1: both bounds hold on the fitted families', table
    bounded = [s for s in scored if s[4] < REGRET_BOUND]
    if bounded:
        k, _, v, a, _, _ = min(bounded, key=lambda s: (s[5], s[0], s[1]))
        return (k, v, a), 'rule 2: no candidate holds both bounds; the cheapest that bounds the failures', table
    k, _, v, a, _, _ = min(scored, key=lambda s: (s[4], s[0], s[1]))
    return (k, v, a), 'rule 3: no candidate bounds the failures; the smallest worst regret', table


# ---------------------------------------------------------------------------------------------
# Printing.

def num(value, digits=3):
    if value is None:
        return '–'
    if value >= 100:
        return f'{value:.0f}'
    return f'{value:.{digits}f}' if value < 10 else f'{value:.{max(digits - 1, 1)}f}'


def med(values):
    return statistics.median(values) if values else None


def outcome(reps):
    """A cell's median outer clock, or how its attempts ended when not all completed."""
    if not reps:
        return '–'
    done = [r['elapsed_s'] for r in reps.values() if r['status'] == 'complete']
    if len(done) == len(reps):
        return num(med(done))
    kinds = collections.Counter(r['stop_class'] or r['status'] for r in reps.values() if r['status'] != 'complete')
    text = ', '.join(f'{n} {k}' for k, n in sorted(kinds.items()))
    return f'{num(med(done))} ({text})' if done else f'stopped ({text})'


def table(header, rows):
    widths = ['---' if i == 0 else '--:' for i in range(len(header))]
    out = ['| ' + ' | '.join(header) + ' |', '|' + '|'.join(widths) + '|']
    out += ['| ' + ' | '.join(map(str, r)) + ' |' for r in rows]
    return '\n'.join(out)


def ordered(meta):
    position = {r['id']: i for i, r in enumerate(race.ROWS)}
    return sorted(meta, key=lambda row: position.get(row, len(position)))


def stop_section(records):
    stops = [r for r in records if r.get('kind') == 'stop']
    if not stops:
        return []
    lines = ['## 1. Do the stops bind?', '',
             'One attempt a line. The overrun is the process wall, start to exit as the harness saw it, '
             'less the limit; `--wall-grace-s` is 10 s unless stated. `engine` stopped by itself between '
             'batches, `harness` is `m34_matrix`\'s own bound at the wall plus the grace.', '']
    rows, signals, skipped = [], [], []
    for r in stops:
        if r['status'] == 'not-run':
            skipped.append(r)
        elif r.get('signal') is not None:
            signals.append(r)
        else:
            rows.append((f"`{r['row']}`", r['engine'], r['workers'], r['limit_s'],
                         '10' if r['grace_s'] is None else r['grace_s'], r['status'],
                         r['stopped_by'] or ('engine' if r['status'] == 'stopped' else '–'),
                         num(r['process_wall_s'], 2), f"{r['overrun_s']:+.2f}",
                         'yes' if r['harness_killed'] else 'no', num(r['load1'], 1)))
    lines += [table(('Row', 'Engine', 'Workers', 'Limit (s)', 'Grace (s)', 'Status', 'Stopped by',
                     'Process wall (s)', 'Overrun (s)', 'Killed by the probe', 'Load'), rows), '']
    timed = [r for r in stops if r['status'] == 'stopped' and r.get('signal') is None]
    by_engine = collections.defaultdict(list)
    for r in timed:
        by_engine[r['engine']].append(r)
    lines += ['Slack that held, per engine, over every attempt that stopped (overrun less the grace is what '
              'the process took past its last bound):', '']
    lines += [table(('Engine', 'Stopped attempts', 'By the engine', 'By the harness bound', 'Largest overrun (s)',
                     'Largest overrun past limit + grace (s)'),
                    [(e, len(v), sum(r['stopped_by'] != 'harness' for r in v),
                      sum(r['stopped_by'] == 'harness' for r in v), f"{max(r['overrun_s'] for r in v):+.2f}",
                      f"{max(r['overrun_s'] - (10 if r['grace_s'] is None else r['grace_s']) for r in v):+.2f}")
                     for e, v in sorted(by_engine.items())]), '']
    if signals:
        lines += [f'A signal from outside, sent {race.SIGNAL_AT_S} s after the start (8 workers, no wall in reach):', '',
                  table(('Row', 'Engine', 'Signal', 'Resident at the signal (MiB)', 'Signal to reaped (ms)',
                         'Resident after (MiB)', 'Exit'),
                        [(f"`{r['row']}`", r['engine'], {15: 'SIGTERM', 9: 'SIGKILL'}.get(r['signal'], r['signal']),
                          num((r['rss_at_signal_kb'] or 0) / 1024, 0), num(r['signal_latency_s'] * 1000, 1),
                          num((r['rss_after_kb'] or 0) / 1024, 0),
                          f"signal {r['exit_signal']}" if r['exit_signal'] else f"exit {r['exit']}")
                         for r in signals]), '']
    if skipped:
        seen = sorted({(r['row'], r['engine'], r['reason']) for r in skipped})
        lines += ['Not run: ' + '; '.join(f'`{row}` on `{e}` ({why})' for row, e, why in seen) + '.', '']
    return lines


def alone_section(cells, meta, short):
    lines = ['## 2. The routes alone at 8 workers', '',
             f'Median outer clock in seconds over the repetitions; `stopped` with the count by class. The '
             f'wall is {race.BUDGET_S} s an attempt and the ceiling {race.MEMORY_BYTES // race.GIB} GiB.', '']
    rows = []
    for row in ordered(meta):
        arms = cells[row]
        base = lambda rep, arms=arms: oracle(arms, rep)     # noqa: E731
        regret = med(paired(arms, 'adaptive', base))
        routes = sorted({r['route'] for r in arms.get('adaptive', {}).values() if r.get('route')})
        if not routes:      # a stopped call names no route: what `--route-only` told the races
            routes = sorted({f"{r['static']} (`--route-only`)" for arm, reps in arms.items() if arm.startswith('race-')
                             for r in reps.values() if r.get('static')}) or ['–']
        best = [min((e for e in race.ENGINES if rep in arms.get(e, {}) and arms[e][rep]['status'] == 'complete'),
                    key=lambda e, rep=rep: arms[e][rep]['elapsed_s'], default='–')
                for rep in sorted(arms.get('f4', {}))]
        note = ' (not scored: family under 0.3 s)' if meta[row]['family'] in short else ''
        rows.append((f'`{row}`{note}', meta[row]['role'], meta[row]['family'], outcome(arms.get('f4', {})),
                     outcome(arms.get('sig', {})), outcome(arms.get('adaptive', {})), ', '.join(routes),
                     '/'.join(best), num(regret)))
    lines += [table(('Row', 'Role', 'Family', '`f4`', '`sig`', 'Dispatcher', 'Its route', 'Faster forced, by repetition',
                     'Dispatcher ÷ faster forced'), rows), '']
    return lines


def race_section(cells, meta):
    lines = ['## 3. The race, row by row', '',
             'Median outer clock; who won and how, by repetition (`p` finished inside the probe, `s` kept as '
             'the static choice, `v` the sole survivor); regret is the race over the faster forced route, '
             'cost the race over the dispatcher, both paired by repetition. Thread-seconds, CPU-seconds and '
             'the peak are the race\'s over the dispatcher\'s. The peak is each child\'s own high-water mark, '
             'the probe\'s two summed, so an upper bound on the sum held at once.', '']
    short = {'finished-in-probe': 'p', 'static': 's', 'sole-survivor': 'v', 'none-left': 'x', None: '–'}
    rows = []
    for row in ordered(meta):
        arms = cells[row]
        base = lambda rep, arms=arms: oracle(arms, rep)     # noqa: E731
        for k, variant, arm in policy_arms():
            reps = arms.get(arm, {})
            if not reps:
                continue
            won = ' '.join(f"{r['winner'] or 'none'}:{short[r['decided_by']]}" for _, r in sorted(reps.items()))

            def against(field, reps=reps, arms=arms):
                return med([r[field] / arms['adaptive'][rep][field] for rep, r in reps.items()
                            if rep in arms.get('adaptive', {}) and arms['adaptive'][rep][field]])
            rows.append((f'`{row}`', k, variant, outcome(reps), won, num(med(paired(arms, arm, base))),
                         num(med(paired(arms, arm, dispatcher(arms)))), num(against('thread_seconds'), 2),
                         num(against('cpu_seconds'), 2),
                         num(max(map(peak_bytes, reps.values())) / 2**20, 0),
                         num(med([peak_bytes(r) / peak_bytes(arms['adaptive'][rep]) for rep, r in reps.items()
                                  if rep in arms.get('adaptive', {}) and peak_bytes(arms['adaptive'][rep])]), 2)))
    lines += [table(('Row', 'k (s)', 'After the probe', 'Race (s)', 'Winner', 'Regret', 'Cost', 'Thread-s ÷ dispatcher',
                     'CPU-s ÷ dispatcher', 'Peak (MiB)', 'Peak ÷ dispatcher'), rows), '']
    return lines


def k_section(cells, meta, short):
    lines = ['## 4. k against regret and cost', '',
             f'Per candidate, over the scored rows of each group: the worst and the geometric mean of the '
             f'cells\' median ratios, the cells over 1.10 / 2 / 10, the attempts that did not complete and '
             f'the PAR-2 mean in seconds. The hypothesis asks for a worst failure regret under '
             f'{REGRET_BOUND:g} and a worst control cost under {COST_BOUND:.2f}.', '']
    groups = (('failures, fitted', 'failure', False, 'oracle'), ('failures, held out', 'failure', True, 'oracle'),
              ('controls, fitted', 'control', False, 'dispatcher'),
              ('controls, held out', 'control', True, 'dispatcher'),
              ('fixed rows, regret', 'fixed', None, 'oracle'), ('fixed rows, cost', 'fixed', None, 'dispatcher'))
    reference = [('dispatcher', 'adaptive')] + [(f'k = {k}, {v}', arm) for k, v, arm in policy_arms()]
    for label, role, held, against in groups:
        rows = rows_of(meta, role, held, short)
        if not rows:
            continue
        kind = 'regret (÷ faster forced)' if against == 'oracle' else 'cost (÷ dispatcher)'
        body = []
        for name, arm in reference:
            s = summary(cells, rows, arm, against)
            body.append((name, num(s['worst']), num(s['gm']), '/'.join(map(str, s['over'])),
                         f"{s['stops']} of {s['attempts']}", num(s['par2'], 2), num(s['par10'], 2)))
        lines += [f'**{label}** ({len(rows)} rows: {", ".join(f"`{r}`" for r in sorted(rows))}), {kind}:', '',
                  table(('Arm', 'Worst', 'Geometric mean', 'Cells > 1.10 / 2 / 10', 'Stops', 'PAR-2 (s)', 'PAR-10 (s)'),
                        body), '']
    lines += ['Footprint, the race over the dispatcher, geometric mean over the scored rows of each role '
              '(thread-seconds / CPU-seconds):', '']
    body = []
    for k, variant, arm in policy_arms():
        cell = [f'k = {k}, {variant}']
        for role in ('failure', 'control', 'fixed'):
            parts = []
            for field in ('thread_seconds', 'cpu_seconds'):
                ratios = []
                for row in rows_of(meta, role, None, short):
                    arms = cells[row]
                    values = [r[field] / arms['adaptive'][rep][field] for rep, r in arms.get(arm, {}).items()
                              if rep in arms.get('adaptive', {}) and arms['adaptive'][rep][field]]
                    if values:
                        ratios.append(statistics.median(values))
                parts.append(num(statistics.geometric_mean(ratios), 2) if ratios else '–')
            cell.append(' / '.join(parts))
        body.append(cell)
    lines += [table(('Candidate', 'Failures', 'Controls', 'Fixed rows'), body), '']
    return lines


def choice_section(cells, meta, short):
    lines = ['## 5. The choice of k, and the held-out families', '']
    picked, rule, candidates = choose(cells, meta, short)
    lines += [f'Held out before any race ran: {", ".join(f"`{f}`" for f in race.HELD_OUT)} '
              '(`race.HELD_OUT`). On the other families:', '',
              table(('k (s)', 'After the probe', 'Worst failure regret', 'Worst control cost', 'Both bounds'),
                    [(k, v, num(r), num(p), 'yes' if r < REGRET_BOUND and p < COST_BOUND else 'no')
                     for k, v, _, r, p in candidates]), '']
    if picked is None:
        return lines + [f'No choice: {rule}.', '']
    k, variant, arm = picked
    lines += [f'Chosen by {rule}: **k = {k} s, {variant}**.', '']
    regret = summary(cells, rows_of(meta, 'failure', True, short), arm, 'oracle')
    price = summary(cells, rows_of(meta, 'control', True, short), arm, 'dispatcher')
    fitted_r = summary(cells, rows_of(meta, 'failure', False, short), arm, 'oracle')['worst']
    fitted_p = summary(cells, rows_of(meta, 'control', False, short), arm, 'dispatcher')['worst']
    lines += [table(('Read', 'Worst failure regret', 'Worst control cost'),
                    [('fitted families', num(fitted_r), num(fitted_p)),
                     ('held-out families', num(regret['worst']), num(price['worst']))]), '']
    held = (regret['worst'] is not None and price['worst'] is not None
            and regret['worst'] < REGRET_BOUND and price['worst'] < COST_BOUND)
    fitted = fitted_r < REGRET_BOUND and fitted_p < COST_BOUND
    any_k = [(k, v) for k, v, _, r, p in candidates if r < REGRET_BOUND and p < COST_BOUND]
    lines += [f'- Candidates holding both bounds on the fitted families: '
              f'{", ".join(f"k = {k} {v}" for k, v in any_k) if any_k else "none"}.',
              f'- The hypothesis at the chosen candidate: {"met" if fitted else "not met"} on the fitted '
              f'families, {"met" if held else "not met"} on the held-out families.', '']
    return lines


def half_section(records, cells, meta):
    """The cost of a race divided: the halving alone, and the rival beside it."""
    half = collections.defaultdict(list)
    for r in records:
        if r.get('kind') == 'half' and r['status'] == 'complete':
            half[r['row']].append(r['elapsed_s'])
    if not half:
        return []
    lines = ['## 7. What the halving costs without a rival', '',
             'The dispatcher alone at 4 workers under half the ceiling, a pass run after the race and outside '
             'its rotation, so these are ratios of medians and not paired. `Halving` is that call over the '
             'dispatcher at 8; `rival` is the race at k = 3, `continue`, over the call at 4 alone: what the '
             'second route\'s four threads and the harness add.', '']
    rows = []
    for row in ordered(meta):
        if row not in half:
            continue
        arms = cells[row]
        full = med([r['elapsed_s'] for r in arms.get('adaptive', {}).values() if r['status'] == 'complete'])
        raced = med([r['elapsed_s'] for r in arms.get('race-continue-k3', {}).values() if r['status'] == 'complete'])
        alone = med(half[row])
        rows.append((f'`{row}`', meta[row]['role'], num(full), num(alone), num(raced),
                     num(alone / full if full else None), num(raced / alone if raced else None),
                     num(raced / full if raced and full else None)))
    lines += [table(('Row', 'Role', 'Dispatcher at 8 (s)', 'Dispatcher at 4, alone (s)', 'Race, k = 3 continue (s)',
                     'Halving', 'Rival', 'Race ÷ dispatcher at 8'), rows), '']
    return lines


def observe_section(records):
    seen = [r for r in records if r.get('kind') == 'observe']
    if not seen:
        return []
    lines = ['## 6. What the stage heartbeat shows at each probe length', '',
             'Each route alone at 4 workers under half the ceiling with `--heartbeat-s 1`, the beat file read '
             'at each k. A signature beat carries `degree` and `pending`; a conventional F4 beat carries '
             'neither. `b` batches, `d` degree, `e` basis elements, `p` pending, `r` the largest matrix\'s '
             'rows; `done` when the route had finished, `stopped` when it had given up at a limit, `–` when '
             'no beat with counts had been written.', '']

    def beat(record, k):
        if record['status'] == 'complete' and record['elapsed_s'] <= k:
            return f"done at {record['elapsed_s']:.2f} s"
        if record['elapsed_s'] < k:
            return f"stopped at {record['elapsed_s']:.2f} s"
        b = (record['beats'] or {}).get(str(k))
        if not b or not b.get('counts'):
            return '–'
        c = b['counts']
        parts = [f"b {c['batches']}"]
        parts += [f'd {c["degree"]}'] if 'degree' in c else []
        parts += [f"e {c['basis_elements']}"]
        parts += [f'p {c["pending"]}'] if 'pending' in c else []
        parts += [f'r {c["max_matrix_rows"]}'] if 'max_matrix_rows' in c else []
        return ', '.join(parts)
    position = {r['id']: i for i, r in enumerate(race.ROWS)}
    rows = [(f"`{r['row']}`", r['engine']) + tuple(beat(r, k) for k in race.KS)
            for r in sorted(seen, key=lambda r: (position.get(r['row'], 99), r['engine']))]
    lines += [table(('Row', 'Route') + tuple(f'at {k} s' for k in race.KS), rows), '']
    return lines


def ledger(records, cells, meta, short):
    attempts = [r for reps in cells.values() for arm in reps.values() for r in arm.values()]
    lines = ['# #1946 tables: a bounded race of two routes, the laptop read at 8 workers', '',
             'Generated by `tables.py tables records.jsonl.gz`. Development figures: unpinned, on a laptop '
             'another session was using.', '']
    if not attempts:
        return lines
    status = collections.Counter(r['status'] for r in attempts)
    loads = sorted(r['load1'] for r in attempts)
    beside = sum(bool(r.get('compiler_at_start') or r.get('compiler_at_end')) for r in attempts)
    children = sum(len(r['children']) for r in attempts)
    routes = [r['route_s'] for r in attempts if r['arm'].startswith('race-')]
    lines += ['## Ledger', '',
              f'- {len(attempts)} attempts over {len(cells)} rows, {children} child processes; '
              + ', '.join(f'{n} {s}' for s, n in sorted(status.items())) + '.',
              f'- Outer-clock seconds in all: {sum(r["elapsed_s"] for r in attempts):.0f}.',
              f'- One-minute load at an attempt\'s start: {loads[0]:.1f} to {loads[-1]:.1f}, median '
              f'{statistics.median(loads):.1f}. A `rustc` was running at the start or the end of {beside} attempts.',
              f'- Every completed attempt of a row returned one `reduced-basis-v1` digest ({len(cells)} rows).',
              '- The static choice (`--route-only`, inside a race\'s clock): '
              + (f'median {1000 * statistics.median(routes):.0f} ms, largest {1000 * max(routes):.0f} ms'
                 if routes else 'no race') + '.',
              '- Not scored, every forced call under 0.3 s: '
              + (', '.join(f'`{f}`' for f in sorted(short)) if short else 'no family') + '.', '']
    return lines


def render(records):
    cells, meta = index(records)
    check(cells)
    short = short_families(cells, meta)
    lines = ledger(records, cells, meta, short) + stop_section(records)
    if cells:
        lines += alone_section(cells, meta, short) + race_section(cells, meta) + k_section(cells, meta, short)
        lines += choice_section(cells, meta, short)
    lines += observe_section(records)
    if cells:
        lines += half_section(records, cells, meta)
    return '\n'.join(lines).rstrip() + '\n'


def pack(directory, out):
    records = []
    for name in ('stops.jsonl', 'attempts.jsonl', 'observe.jsonl', 'half.jsonl'):
        path = pathlib.Path(directory) / name
        if path.exists():
            for r in iter_jsonl(path):
                for child in r.get('children', ()):
                    child.pop('stdout', None)       # a scratch path
                records.append(r)
    with gzip.GzipFile(out, 'wb', mtime=0) as raw:
        for r in records:
            raw.write((json.dumps(r, sort_keys=True) + '\n').encode())
    return len(records)


def self_test():
    def attempt(row, family, role, arm, rep, seconds, status='complete', digest='a' * 64, decided=None, winner=None):
        return dict(kind='attempt', row=row, family=family, role=role, arm=arm, rep=rep, elapsed_s=seconds,
                    status=status, stop_class=None if status == 'complete' else status, basis_sha256=digest,
                    budget_s=60, memory_bytes=16 << 30, workers=8, peak_workers=8, peak_rss_kb=1000,
                    thread_seconds=8 * seconds, cpu_seconds=6 * seconds, load1=3.0, route_s=0.004,
                    children=[dict(phase='probe', maxrss_bytes=1 << 20)],
                    decided_by=decided, winner=winner, route='Signature')

    def row(name, family, role, f4, sig, adaptive, races):
        out = []
        for rep in range(3):
            out += [attempt(name, family, role, 'f4', rep, f4), attempt(name, family, role, 'adaptive', rep, adaptive)]
            out.append(attempt(name, family, role, 'sig', rep, sig) if sig is not None
                       else attempt(name, family, role, 'sig', rep, 70.0, status='timeout'))
            out += [attempt(name, family, role, arm, rep, t, decided='static', winner='f4') for arm, t in races.items()]
        return out
    flat = {arm: 2.0 for _, _, arm in policy_arms()}
    records = (row('bl', 'bilinear-sparse', 'failure', 1.0, 20.0, 20.0, dict(flat, **{'race-continue-k1': 25.0}))
               + row('ks', 'minrank-ks', 'failure', 1.0, None, 20.0, {arm: 2.5 for arm in flat})
               + row('ka', 'katsura', 'control', 4.2, 4.0, 4.0, {arm: 4.2 for arm in flat})
               + row('ch', 'chandrasekhar-h', 'control', 4.2, 4.0, 4.0, {arm: 6.0 for arm in flat})
               + row('ec', 'eco', 'control', 0.2, 0.2, 0.2, {arm: 0.9 for arm in flat}))
    cells, meta = index(records)
    check(cells)
    assert short_families(cells, meta) == {'eco'}
    assert oracle(cells['bl'], 0) == 1.0 and oracle(cells['ks'], 0) == 1.0     # a stopped route is no oracle
    assert cost(cells['ks']['sig'][0]) == 120 and cost(cells['ks']['sig'][0], 10) == 600
    s = summary(cells, ['bl', 'ks'], 'adaptive', 'oracle')
    assert (s['worst'], s['over'], s['stops']) == (20.0, [2, 2, 2], 0), s
    s = summary(cells, ['ks'], 'sig', 'oracle')
    assert (s['worst'], s['stops'], s['par2'], s['par10']) == (120.0, 3, 120, 600), s
    assert summary(cells, ['bl'], 'race-continue-k1', 'oracle')['worst'] == 25.0
    assert abs(summary(cells, ['ka'], 'race-restart-k3', 'dispatcher')['worst'] - 1.05) < 1e-9
    short = short_families(cells, meta)
    picked, rule, candidates = choose(cells, meta, short)
    # k = 1 continue fails the failure bound, so the smallest k with both bounds is k = 1 restart.
    assert picked == (1, 'restart', 'race-restart-k1') and rule.startswith('rule 1'), (picked, rule)
    assert len(candidates) == len(policy_arms())
    assert rows_of(meta, 'failure', True, short) == ['ks'] and rows_of(meta, 'control', False, short) == ['ka']
    dear = [dict(r, elapsed_s=6.0) if r['row'] == 'ka' and r['arm'].startswith('race') else r for r in records]
    picked, rule, _ = choose(*index(dear), short)
    assert rule.startswith('rule 2') and picked[0] == 1, (picked, rule)
    lost = [dict(r, elapsed_s=30.0) if r['row'] == 'bl' and r['arm'].startswith('race') else r for r in dear]
    assert choose(*index(lost), short)[1].startswith('rule 3')
    text = render(records)
    assert 'Chosen by rule 1' in text and 'not met on the held-out families' in text, text
    assert '`eco`' in text and 'stopped (3 timeout)' in text
    try:
        check(index(records + [attempt('bl', 'bilinear-sparse', 'failure', 'f4', 3, 1.0, digest='b' * 64)])[0])
        raise AssertionError('two digests on one row passed')
    except Finding:
        pass
    try:
        index(records + records[:1])
        raise AssertionError('a duplicate attempt passed')
    except Finding:
        pass
    over = dict(attempt('bl', 'bilinear-sparse', 'failure', 'f4', 4, 1.0), peak_workers=9)
    try:
        check(index(records + [over])[0])
        raise AssertionError('nine workers of eight passed')
    except Finding:
        pass
    stops = [dict(kind='stop', row='r', engine='sig', workers=8, limit_s=5, grace_s=None, status='stopped',
                  stopped_by='harness', process_wall_s=15.3, overrun_s=10.3, harness_killed=False, load1=2.0,
                  signal=None),
             dict(kind='stop', row='r', engine='sig', workers=8, limit_s=600, grace_s=None, status=None,
                  stopped_by=None, process_wall_s=5.0, overrun_s=-595, harness_killed=False, load1=2.0, signal=9,
                  rss_at_signal_kb=2048, signal_latency_s=0.004, rss_after_kb=0, exit_signal=9, exit=None),
             dict(kind='stop', row='r', engine='f4', workers=8, limit_s=15, grace_s=None, signal=None,
                  status='not-run', reason='completes under a 5 s limit')]
    text = render(stops)
    assert '+10.30' in text and '+0.30' in text and 'SIGKILL' in text and 'completes under a 5 s limit' in text, text
    seen = [dict(kind='observe', row='bl', engine='sig', status='timeout', elapsed_s=30.5,
                 beats={'1': None, '3': dict(counts=dict(batches=2, degree=4, basis_elements=30, pending=9))}),
            dict(kind='observe', row='bl', engine='f4', status='complete', elapsed_s=0.4, beats={})]
    text = render(seen)
    assert 'b 2, d 4, e 30, p 9' in text and 'done at 0.40 s' in text, text
    halves = [dict(kind='half', row='ka', status='complete', elapsed_s=4.1, rep=i) for i in range(3)]
    text = render(records + halves)
    assert '| `ka` | control | 4.000 | 4.100 | 4.200 | 1.025 | 1.024 | 1.050 |' in text, text
    print('tables.py: self-test passed')


def main():
    if sys.argv[1:] == ['--self-test']:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    k = sub.add_parser('pack')
    k.add_argument('directory')
    k.add_argument('--out', required=True)
    a = p.parse_args()
    try:
        if a.command == 'pack':
            print(f'{pack(a.directory, a.out)} records', file=sys.stderr)
            return 0
        sys.stdout.write(render(list(iter_jsonl(a.records))))
    except Finding as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, EOFError, ValueError, KeyError, TypeError) as error:
        print(f'unreadable records: {error!r}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
