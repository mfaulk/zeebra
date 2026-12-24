#!/usr/bin/env python3
"""#2275's records and tables: each rule beside every forced route, and the guard gate.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's. A ratio is paired by repetition inside one job on the engine's `call_ns`
(`tools/bench_stats.py`); jobs pool, and a pair never crosses a job. Only complete, unflagged
attempts are timed. An attempt that stopped at its 120 s wall is an outcome: it has no time, it
enters no ratio, and it counts as slower than any completed attempt of its cell.

A rule **fires** on a cell when `routes.tsv` reads another route for its arm than for `off`. The **faster forced
route** of a cell is the one of `f4` and `off` (the signature route, plan.py) with the lower
median. **Regret** is the rule's arm over that route, paired. The gate: regret at most 1.10 on
every cell the rule fires on, and no guard cell over 1.02 on `both ÷ off` or `both ÷ z0`.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))

spec = importlib.util.spec_from_file_location('t2242', HERE.parent / '2242-default-flips' / 'tables.py')
t2242 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2242)
REGRET_BOUND, GUARD_BOUND, PEAK_BOUND, GAIN, BUDGET_HOURS = 1.10, 1.02, 1.10, 1.05, 4.3
RULES = (('R1', 'r1', '`bilinear_conventional`'), ('R2', 'r2', '`sparse_bilinear_conventional`'))


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['rep'] = f"{r['job']}:{r['rep']}"
    return records


def seconds(ns):
    return f'{ns / 1e9:.4f}' if ns < 1e9 else f'{ns / 1e9:.2f}'


def ledger(records):
    print('## Ledger\n')
    print('| Job | Label | Attempts | Complete | Stopped at the wall | Other | Flagged | Child wall (h) |')
    print('|---|---|--:|--:|--:|--:|--:|--:|')
    jobs = collections.defaultdict(list)
    for r in records:
        jobs[(r['job'], r['label'])].append(r)
    total = 0
    for (job, label), rs in jobs.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 3.6e12
        total += wall
        stopped = sum(not r['complete'] and timed_out(r) for r in rs)
        other = sum(not r['complete'] and not timed_out(r) for r in rs)
        print(f'| `{job}` | {label} | {len(rs)} | {sum(r["complete"] for r in rs)} | {stopped} | {other} | '
              f'{sum(r["flagged"] for r in rs)} | {wall:.3f} |')
    print(f'\n**{total:.2f} h of child wall of the {BUDGET_HOURS} h budget**, every attempt counted.\n')


def timed_out(r):
    text = ' '.join(str(r.get(k)) for k in ('status', 'stop', 'error')).lower()
    return 'timeout' in text or 'timebudget' in text or r.get('status') == 'stopped'


def guards(by):
    worst = {}
    for title, num, den in (('`both ÷ off`, one binary', 'both', 'off'), ('`both ÷ z0`', 'both', 'z0'),
                            ('`off ÷ z0`: the S tree itself, no rule', 'off', 'z0')):
        print(f'## Guards: {title}\n')
        print('| Row | Workers | Pairs | Denominator (s) | Numerator (s) | Call ratio [95%] | Peak ratio (median / worst) |')
        print('|---|--:|--:|--:|--:|--:|--:|')
        cells = []
        for (inst, w), arms in sorted(by.items()):
            if 'z0' not in arms:
                continue
            t = t2242.ratio(arms, t2242.call, num, den, f'{inst} {w} {num} {den}')
            if t is None:
                continue
            p = t2242.ratio(arms, t2242.peak, num, den, f'{inst} {w} {num} {den} peak')
            pm = f'{p["ci"].median:.3f} / {p["worst"]:.3f}' if p else '-'
            print(f'| `{inst}` | {w} | {t["n"]} | {seconds(t["den"])} | {seconds(t["num"])} | {t2242.fmt(t["ci"])} | {pm} |')
            cells.append((t['ci'].median, inst, w, p['ci'].median if p else None, t['n']))
        if not cells:
            print('\nNot read.\n')
            continue
        top = max(cells)
        over = [f'`{i}` at {w} ({m:.3f})' for m, i, w, _, _ in sorted(cells, reverse=True) if m > GUARD_BOUND]
        peaks = [f'`{i}` at {w} ({p:.3f})' for _, i, w, p, _ in cells if p and p > PEAK_BOUND]
        worst[(num, den)] = dict(cells=len(cells), worst=top, over=over, peaks=peaks,
                                 fewest=min(c[4] for c in cells))
        print(f'\n{len(cells)} cells, worst `{top[1]}` at {top[2]}: {top[0]:.3f}. Over {GUARD_BOUND}: '
              f'{", ".join(over) if over else "none"}. Median peak over {PEAK_BOUND}: '
              f'{", ".join(peaks) if peaks else "none"}.\n')
    return worst


def routes_census():
    """(instance, workers, arm) -> route, from `routes.tsv`: what `--route-only` read before the jobs."""
    out = {}
    lines = (HERE / 'routes.tsv').read_text().splitlines()
    for line in lines[1:]:
        _, row, workers, arm, route = line.split('\t')[:5]
        stem, field = row.split('@')
        out[(f'{field}/{stem}', int(workers), arm)] = route
    return out


def summary(arms, name):
    """(median ns or None, clean completions, wall stops) of one arm of a cell."""
    rs = arms.get(name, [])
    done = [t2242.call(r) for r in rs if r['complete'] and not r['flagged'] and t2242.call(r)]
    stops = sum(not r['complete'] and timed_out(r) for r in rs)
    median = statistics.median(done) if done and len(done) > stops else None
    return median, len(done), stops


def shown(median, done, stops):
    if median is None:
        return f'stopped at 120 s ({stops} of {done + stops})' if stops else '-'
    return seconds(median) + (f' ({stops} stopped)' if stops else '')


def rule_tables(every, by):
    verdicts, census = {}, routes_census()
    for tag, arm, option in RULES:
        print(f'## {tag} {option}: the rule beside every forced route\n')
        print('| Row | Workers | Fires | `f4` (s) | `off`, no rule (s) | Rule (s) | Faster forced | '
              'Regret [95%] | Pairs | `off ÷ rule` |')
        print('|---|--:|---|--:|--:|--:|---|--:|--:|--:|')
        fired = within = 0
        losses, gains, unread, quiet = [], [], [], []
        for (inst, w), arms in sorted(every.items()):
            if arm not in arms or 'z0' in arms:
                continue
            fires = census[(inst, w, arm)] != census[(inst, w, 'off')]
            f4, off, rule = summary(arms, 'f4'), summary(arms, 'off'), summary(arms, arm)
            forced = {k: v[0] for k, v in (('f4', f4), ('off', off)) if v[0] is not None}
            best = min(forced, key=forced.get) if forced else None
            clean = by.get((inst, w), {})
            regret = t2242.ratio(clean, t2242.call, arm, best, f'{inst} {w} {arm} {best}') if best and rule[0] else None
            gain = t2242.ratio(clean, t2242.call, 'off', arm, f'{inst} {w} off {arm}') if off[0] and rule[0] else None
            if gain:
                gain_text = f'{gain["ci"].median:.3f}'
            elif rule[0] and off[2]:
                gain_text = f'over {120e9 / rule[0]:.0f} (`off` stopped)'
            else:
                gain_text = '-'
            if regret:
                regret_text, pairs = t2242.fmt(regret['ci']), regret['n']
            elif best and rule[0] is None and rule[2]:
                regret_text, pairs = ('unbounded: the rule stopped' if fires else
                                      'unbounded: the signature route stopped'), 0
            else:
                regret_text, pairs = 'unread', 0
            print(f'| `{inst}` | {w} | {"yes" if fires else "no"} | {shown(*f4)} | {shown(*off)} | {shown(*rule)} | '
                  f'{"`" + best + "`" if best else "neither finished"} | {regret_text} | {pairs} | {gain_text} |')
            if not fires:
                if regret:
                    quiet.append((regret['ci'].median, inst, w))
                continue
            fired += 1
            if regret is None:
                (unread if best is None else losses).append((float('inf'), inst, w, rule[0]))
                continue
            value = regret['ci'].median
            if value <= REGRET_BOUND:
                within += 1
            else:
                losses.append((value, inst, w, rule[0]))
            if gain_text.startswith('over') or (gain and gain['ci'].median >= GAIN):
                gains.append((gain['ci'].median if gain else float('inf'), inst, w))
        verdicts[tag] = dict(option=option, fired=fired, within=within, losses=sorted(losses, reverse=True),
                             gains=len(gains), unread=unread, quiet=sorted(quiet, reverse=True))
        worst_quiet = f'{quiet and max(quiet)[0]:.3f}' if quiet else '-'
        print(f'\nFires on {fired} cells; regret within {REGRET_BOUND} on {within}; a gain of {GAIN} or more over '
              f'`off` on {len(gains)}; unread (no forced route finished) {len(unread)}. On the cells it does '
              f'not fire on, the worst rule ÷ faster forced route is {worst_quiet}.\n')
        if losses:
            print('Fired cells outside the bound:\n')
            for value, inst, w, t in sorted(losses, reverse=True):
                print(f'- `{inst}` at {w}: {"the rule stopped" if value == float("inf") else f"{value:.3f}"}'
                      + (f', a {seconds(t)} s call' if t else ''))
            print()
    return verdicts


def verdict_table(verdicts, guard):
    print('## Verdicts\n')
    on_off, on_z0 = guard.get(('both', 'off')), guard.get(('both', 'z0'))
    if on_off and on_z0:
        guard_text = (f'worst `both ÷ off` {on_off["worst"][0]:.3f} (`{on_off["worst"][1]}` at {on_off["worst"][2]}), '
                      f'worst `both ÷ z0` {on_z0["worst"][0]:.3f} (`{on_z0["worst"][1]}` at {on_z0["worst"][2]})')
        guard_ok = not on_off['over'] and not on_z0['over']
    else:
        guard_text, guard_ok = 'not read', False
    print('| Rule | Fired cells | Within 1.10 | Worst fired cell | Cells gaining 1.05 | Guards (shared `both` arm) | Reads as |')
    print('|---|--:|--:|---|--:|---|---|')
    for tag, v in verdicts.items():
        if v['losses']:
            value, inst, w, _ = v['losses'][0]
            worst = f'`{inst}` at {w}: ' + ('stopped' if value == float('inf') else f'{value:.3f}')
        else:
            worst = 'none over the bound'
        if not v['gains']:
            reads = 'removed: no cell gains 1.05'
        elif v['losses'] or v['unread'] or not guard_ok:
            reads = 'kept opt-in'
        else:
            reads = 'default'
        print(f'| {tag} {v["option"]} | {v["fired"]} | {v["within"]} | {worst} | {v["gains"]} | {guard_text} | {reads} |')
    print()


def tables(a):
    records = load(a.records)
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# #2275 tables: the dispatch rules\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged.\n')
    ledger(records)
    every = collections.defaultdict(lambda: collections.defaultdict(list))
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    routes = collections.defaultdict(set)
    for r in records:
        every[(r['instance'], r['workers'])][r['arm']].append(r)
    for r in clean:
        by[(r['instance'], r['workers'])][r['arm']].append(r)
        digests[r['instance']][r['arm']].add(r.get('digest'))
        routes[(r['instance'], r['workers'], r['arm'])].add(r.get('route'))
    guard = guards(by)
    verdicts = rule_tables(every, by)
    verdict_table(verdicts, guard)
    print('## Routes taken\n')
    print('| Arm | Route | Clean attempts |\n|---|---|--:|')
    for (arm, route), n in sorted(collections.Counter((r['arm'], str(r.get('route'))) for r in clean).items()):
        print(f'| `{arm}` | {route} | {n} |')
    fell = collections.Counter(
        (r['instance'], r['arm'], r['workers'], str(r.get('route')).split('(')[2].split(' ')[0].rstrip(')'))
        for r in records if 'Fallback' in str(r.get('route')))
    if fell:
        print('\n## Cells where the signature route gave up and the call fell back to conventional F4\n')
        print('The time of such an attempt is the signature attempt up to its budget plus the fallback.\n')
        for (inst, arm, w, why), n in sorted(fell.items()):
            print(f'- `{inst}` `{arm}` at {w}: {why}' + (f' ({n} attempts)' if n > 1 else ''))
    print('\n## Verification\n')
    divergent = [i for i, arms in digests.items() if len(set().union(*arms.values())) != 1]
    print(f'{len(digests)} rows completed an attempt; {len(digests) - len(divergent)} returned one basis digest '
          f'from every arm at every count' + (f'; DIVERGENT: {", ".join(sorted(divergent))}.' if divergent else '.'))
    bad = [r for r in records if not r['complete'] or r['flagged']]
    if bad:
        print('\n## Not timed\n')
        groups = collections.Counter(
            (r['instance'], r['arm'], r['workers'],
             'stopped at the 120 s wall' if not r['complete'] and timed_out(r)
             else f'{r["status"]}' if not r['complete'] else f'flagged {r["reasons"]}') for r in bad)
        for (inst, arm, w, why), n in sorted(groups.items()):
            print(f'- `{inst}` `{arm}` at {w}: {why}' + (f' ({n} attempts)' if n > 1 else ''))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    t2242.t2018.extract(a) if a.cmd == 'extract' else tables(a)


if __name__ == '__main__':
    main()
