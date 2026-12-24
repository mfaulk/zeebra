#!/usr/bin/env python3
"""#2274's records, ledger and gate tables from its six jobs.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...                  # child wall spent, in whole seconds
    tables.py tables records.jsonl.gz > tables.md

`extract` is #2018's. Arms pair per repetition, within a job, on the engine's `call_ns` and on the
solver's peak resident size (`tools/bench_stats.py`). A guard cell passes when the median paired
call ratio is at most 1.02 both on / off and on / Z0, the median peak ratio is at most 1.10 and no
pair's is above 1.25 (plan section 4). A claimed row gains when on / off is at most 1 / 1.05.
`bench_stats`' regression verdict is printed where a cell has nine pairs; below nine it reads
`stopped`, and the figure is descriptive.
"""
import argparse
import collections
import gzip
import importlib.util
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'tools'))
import bench_stats as bs  # noqa: E402

spec = importlib.util.spec_from_file_location('t2242', HERE.parent / '2242-default-flips' / 'tables.py')
t2242 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t2242)
TIME_BOUND, PEAK_BOUND, PEAK_WORST, GAIN, CLAIM_N = 1.02, 1.10, 1.25, 1 / 1.05, 9
PREFIX = 'm45-s-conventional-'
SWITCHES = {
    'f1': 'F1 `support_term_sort`', 'f2': 'F2 `dense_quadratic_fewest_fl`', 'f3': 'F3 `promote_first`',
    'f4': 'F4 `uncounted_forward`', 'f5': 'F5 `prime31_lane` + `prime64_lane`',
}
# switch arm -> the jobs whose rows it claims; F3-F5 also claim `named`'s Katsura-11 at one worker.
CLAIMED = {'f1': ['wide'], 'f2': ['serial', 'wide'], 'f3': ['serial'], 'f4': ['serial'], 'f5': ['serial']}


def load(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    for r in records:
        r['job'] = (r.get('label') or '').replace(PREFIX, '')
        r['rep'] = f"{r['job']}:{r['rep']}"
        r['arm'] = r['arm'].split('-')[-1]  # `wide`'s air-off, mq-off: the row sets are disjoint
    return records


def cell(cells, num, den, label):
    """One paired comparison: call ratio, peak ratio and the verdict at the guard bound."""
    t = t2242.ratio(cells, t2242.call, num, den, label)
    if t is None:
        return None
    p = t2242.ratio(cells, t2242.peak, num, den, label + ' peak')
    verdict = bs.regression_verdict(t['ci'], TIME_BOUND).outcome if t['n'] >= CLAIM_N else f'n = {t["n"]}'
    return dict(t, peak=p['ci'].median if p else None, peak_worst=p['worst'] if p else None, verdict=verdict)


def guard_table(by, job, on, summary):
    """`on` / off and `on` / z0 on every cell of `job`; returns the cells that fail a gate."""
    print('| Row | Workers | Pairs | Off (s) | On (s) | On ÷ off [95%] | At 1.02 | On ÷ Z0 [95%] | Off ÷ Z0 | Peak on ÷ off (median / worst) |')
    print('|---|--:|--:|--:|--:|--:|---|--:|--:|--:|')
    fails = []
    for (j, inst, w), cells in sorted(by.items()):
        if j != job:
            continue
        a = cell(cells, on, 'off', f'{inst} {w} {on} off')
        z = cell(cells, on, 'z0', f'{inst} {w} {on} z0')
        base = cell(cells, 'off', 'z0', f'{inst} {w} off z0')
        if a is None or z is None:
            fails.append(f'`{inst}` at {w} (no clean pair)')
            continue
        why = []
        if a['ci'].median > TIME_BOUND:
            why.append(f'on ÷ off {a["ci"].median:.3f}')
        if z['ci'].median > TIME_BOUND:
            why.append(f'on ÷ Z0 {z["ci"].median:.3f}')
        for c, name in ((a, 'off'), (z, 'Z0')):
            if c['peak'] and (c['peak'] > PEAK_BOUND or c['peak_worst'] > PEAK_WORST):
                why.append(f'peak ÷ {name} {c["peak"]:.3f} / {c["peak_worst"]:.3f}')
        if why:
            fails.append(f'`{inst}` at {w} ({", ".join(why)})')
        print(f'| `{inst}` | {w} | {a["n"]} | {a["den"] / 1e9:.3f} | {a["num"] / 1e9:.3f} | {t2242.fmt(a["ci"])} | '
              f'{a["verdict"]} | {t2242.fmt(z["ci"])} | {base["ci"].median:.3f} | '
              f'{a["peak"]:.3f} / {a["peak_worst"]:.3f} |')
        summary[on]['guards'].append((job, inst, w, a, z, base))
    print(f'\n**Gate:** {"PASS" if not fails else "FAIL: " + "; ".join(fails)}\n')
    summary[on]['fails'] += [(job, f) for f in fails]


def claimed_table(by, job, on, summary):
    rows = [(k, v) for k, v in sorted(by.items()) if k[0] == job and on in v]
    if not rows:
        return
    print(f'**`{job}`**\n')
    print('| Row | Workers | Pairs | Z0 (s) | Off (s) | On (s) | On ÷ off [95%] | On ÷ Z0 [95%] | Peak on ÷ off (median / worst) | Gains 1.05× |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|--:|---|')
    for (j, inst, w), cells in rows:
        a = cell(cells, on, 'off', f'{inst} {w} {on} off')
        z = cell(cells, on, 'z0', f'{inst} {w} {on} z0')
        if a is None or z is None:
            print(f'| `{inst}` | {w} | 0 | – | – | – | – | – | – | no clean pair |')
            continue
        gains = 'yes' if a['ci'].median <= GAIN else 'slower' if a['ci'].median > TIME_BOUND else 'no'
        print(f'| `{inst}` | {w} | {a["n"]} | {z["den"] / 1e9:.3f} | {a["den"] / 1e9:.3f} | {a["num"] / 1e9:.3f} | '
              f'{t2242.fmt(a["ci"])} | {t2242.fmt(z["ci"])} | {a["peak"]:.3f} / {a["peak_worst"]:.3f} | {gains} |')
        summary[on]['claimed'].append((job, inst, w, a, z))
    print()


def tables(a):
    records = load(a.records)
    clean = [r for r in records if r['complete'] and not r['flagged']]
    print('# #2274 tables: conventional F4\'s switches, on ÷ off and on ÷ Z0\n')
    print(f'{len(records)} attempts, {len(clean)} complete and unflagged, '
          f'{sum(r["flagged"] for r in records)} flagged, '
          f'{sum((r["process_wall_ns"] or 0) for r in records) / 3.6e12:.2f} h of child wall. '
          'Times are medians of the engine\'s `call_ns` over the paired repetitions; a ratio is the '
          'median of per-repetition ratios with a 95% bootstrap interval.\n')
    print('| Job | Attempts | Complete | Flagged | Child wall (s) |\n|---|--:|--:|--:|--:|')
    for job in sorted({r['job'] for r in records}):
        rs = [r for r in records if r['job'] == job]
        print(f'| `{job}` | {len(rs)} | {sum(r["complete"] for r in rs)} | {sum(r["flagged"] for r in rs)} | '
              f'{sum((r["process_wall_ns"] or 0) for r in rs) / 1e9:,.0f} |')
    print()
    by = collections.defaultdict(lambda: collections.defaultdict(list))
    digests = collections.defaultdict(lambda: collections.defaultdict(set))
    routes = collections.defaultdict(set)
    for r in clean:
        by[(r['job'], r['instance'], r['workers'])][r['arm']].append(r)
        digests[r['instance']][r['arm']].add(r.get('digest'))
        routes[(r['job'], r['instance'])].add(str(r.get('route') or 'forced conventional F4'))
    summary = collections.defaultdict(lambda: dict(guards=[], fails=[], claimed=[]))

    print('## 1. Guards on conventional F4 (`named`, #2018\'s rows), one arm a switch\n')
    for on, title in SWITCHES.items():
        print(f'### {title}\n')
        guard_table(by, 'named', on, summary)
    print('## 2. The shared all-on arm on M40\'s guard rows (`m40`, the signature route)\n')
    guard_table(by, 'm40', 'all', summary)
    print('## 3. The shared all-on arm on Poseidon2 R_P = 3 (`poseidon`, the shipped conventional route)\n')
    guard_table(by, 'poseidon', 'all', summary)
    print('### The bisection (`bisect`): the same row, one arm a switch, two repetitions\n')
    print('`f2` has no arm: its rule refuses input with a generator of degree other than two.\n')
    for on, title in SWITCHES.items():
        if any(k[0] == 'bisect' and on in v for k, v in by.items()):
            print(f'**{title}**\n')
            guard_table(by, 'bisect', on, summary)
    print('## 4. Claimed rows\n')
    for on, title in SWITCHES.items():
        print(f'### {title}\n')
        for job in CLAIMED[on]:
            claimed_table(by, job, on, summary)

    print('## 5. Summary a switch\n')
    print('| Switch | Guard cells failing (`named`, `bisect`) | Worst guard on ÷ off | Worst guard on ÷ Z0 | Worst guard peak | '
          'Best claimed on ÷ off | Claimed cells gaining 1.05× | Claimed cells past 1.02 | Worst claimed peak attempt |')
    print('|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for on, title in SWITCHES.items():
        s = summary[on]
        g = s['guards']
        if not g:
            print(f'| {title} | not read | | | | | | |')
            continue
        wa = max(g, key=lambda x: x[3]['ci'].median)
        wz = max(g, key=lambda x: x[4]['ci'].median)
        wp = max(g, key=lambda x: x[3]['peak_worst'] or 0)
        c = s['claimed'] + ([x[:5] for x in g if x[1] == 'm31/katsura-11' and x[2] == 1] if on in ('f3', 'f4', 'f5') else [])
        best = min(c, key=lambda x: x[3]['ci'].median) if c else None
        cp = max(c, key=lambda x: x[3]['peak_worst'] or 0) if c else None
        print(f'| {title} | {len(s["fails"])} of {len(g)} | {wa[3]["ci"].median:.3f} (`{wa[1]}` at {wa[2]}) | '
              f'{wz[4]["ci"].median:.3f} (`{wz[1]}` at {wz[2]}) | {wp[3]["peak_worst"]:.3f} (`{wp[1]}` at {wp[2]}) | '
              + (f'{best[3]["ci"].median:.3f} (`{best[1]}` at {best[2]})' if best else '–')
              + f' | {sum(x[3]["ci"].median <= GAIN for x in c)} of {len(c)} | '
              f'{sum(x[3]["ci"].median > TIME_BOUND for x in c)} of {len(c)} | '
              + (f'{cp[3]["peak_worst"]:.3f} (`{cp[1]}` at {cp[2]}) |' if c else '– |'))
    s = summary['all']
    print(f'\nThe shared `all` arm: {len(s["fails"])} of {len(s["guards"])} cells fail a gate'
          + (': ' + '; '.join(f'{j}: {f}' for j, f in s['fails']) if s['fails'] else '') + '.\n')

    print('## 6. Verification\n')
    print('| Row | Basis digests across arms and clean attempts | Route |\n|---|---|---|')
    route_of = collections.defaultdict(set)
    for (job, inst), rs in routes.items():
        route_of[inst] |= rs
    for inst, arms in sorted(digests.items()):
        every = set().union(*arms.values())
        print(f'| `{inst}` | {"one digest" if len(every) == 1 else "DIVERGENT " + str(len(every))} '
              f'({len(arms)} arms) | {", ".join(sorted(route_of[inst]))} |')
    bad = [r for r in records if not r['complete'] or r['flagged']]
    if bad:
        print('\n**Not timed:**\n')
        for r in bad:
            print(f'- {r["instance"]} {r["arm"]} w{r["workers"]} rep {r["rep"]}: '
                  f'{r["status"]}{", flagged " + str(r["reasons"]) if r["flagged"] else ""}')


def extract(a):
    """#2018's extract, then each reply's `route` (the dispatcher's choice) from the journal's blob."""
    t2242.t2018.extract(a)
    routes = {}
    for job_dir in a.job_dirs:
        tries = collections.Counter()
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') != 'exit':
                continue
            attempt = f"{job_dir.name}:{line['index']}:{tries[line['index']]}"
            tries[line['index']] += 1
            blob = job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz"
            try:
                reply = gzip.open(blob, 'rt').read()
                routes[attempt] = json.loads(reply[reply.index('{'):reply.rindex('}') + 1]).get('route')
            except (OSError, ValueError):
                routes[attempt] = None
    records = [json.loads(line) for line in gzip.open(a.out, 'rt')]
    with gzip.open(a.out, 'wt') as f:
        for r in records:
            f.write(json.dumps(dict(r, route=routes.get(r['attempt'])), sort_keys=True) + '\n')


def ledger(a):
    total = 0
    for job_dir in a.job_dirs:
        for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
            line = json.loads(text)
            if line.get('kind') == 'exit':
                total += (line.get('metadata') or {}).get('process_wall_ns') or 0
    print(round(total / 1e9))


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', required=True)
    g = sub.add_parser('ledger')
    g.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    t = sub.add_parser('tables')
    t.add_argument('records')
    a = p.parse_args()
    {'extract': extract, 'ledger': ledger, 'tables': tables}[a.cmd](a)


if __name__ == '__main__':
    main()
