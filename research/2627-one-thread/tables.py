#!/usr/bin/env python3
"""#2627: records, ledger and tables of the one-thread census.

    tables.py extract JOB_DIR... --out records.jsonl.gz
    tables.py ledger JOB_DIR...                 # child wall spent, in seconds
    tables.py tables records.jsonl.gz > tables.md
    tables.py json records.jsonl.gz             # the per-cell means the tables print

A record is one attempt, as `research/2443-census/tables.py` writes it (its `attempts` and
`ledger` are used here). A `levels` reply carries `team_idle.stages[].levels_ns`: the stage's wall
with exactly k threads computing at index k, a thread computing while it is alive and in no
wait. A cell's figure is the mean over its clean attempts.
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
_spec = importlib.util.spec_from_file_location('census_2443', HERE.parent / '2443-census' / 'tables.py')
census = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(census)
# The engine's own clocks of the calling thread's parts (#1907), read beside the sweep.
census.KEEP = census.KEEP + ('remainder_stages',)
REMAINDER = ('selection_ns', 'criteria_ns', 'pairs_ns', 'pairs_team_ns', 'elimination_setup_ns',
             'elimination_settle_ns', 'extraction_ns', 'update_ns')

WAITS = ('work', 'barrier', 'announcement', 'final', 'helpers', 'join')
# The issue's stages, each a list of the recording's.
GROUPS = [
    ('select', ['select']),
    ('symbolic', ['symbolic_rest', 'symbolic_scan', 'symbolic_merge', 'symbolic_fix', 'symbolic_search',
                  'symbolic_order']),
    ('setup', ['setup']),
    ('phase A', ['phase_a']),
    ('ranked pass', ['cascade']),
    ('promotion', ['promoted', 'prereduce']),
    # The rest of `eliminate`: on a ranked batch, settling the rows in signature order, the
    # batch's new elements as terms, and dropping the batch's block.
    ('serial pass', ['serial_pass']),
    ('settle', ['settle']),
    ('insert', ['insert']),
    ('interreduction, rest', ['interreduction_rest']),
    ('interreduction, sweep', ['interreduction_sweep']),
    ('conventional F4', ['f4_setup', 'f4_select', 'f4_criteria', 'f4_update', 'f4_pairs', 'f4_symbolic',
                         'f4_construction', 'f4_elimination', 'f4_backward', 'f4_extraction', 'f4_interreduction']),
    ('other', ['other']),
]
SUMS = ('wall_ns', 'alone_root_ns', 'alone_tail_ns', 'alone_guarded_ns', 'tail_only_ns', 'tail_compute_ns',
        'guarded_ns', 'busy_ns')


def read(path):
    with gzip.open(path, 'rt') as f:
        return [json.loads(line) for line in f]


def cells(records, arm):
    """(row, workers) -> clean, complete attempts of one arm, in repetition order."""
    out = collections.defaultdict(list)
    for r in records:
        reply = r.get('reply') or {}
        if r['arm'].split('-', 1)[1] == arm and not r['flagged'] and reply.get('status') == 'complete':
            out[(r['instance'], r['workers'])].append(r)
    return out


def stage_sums(reply):
    """One attempt's stages, grouped: sums of the nanosecond fields, the level histogram, the waits."""
    workers = reply['team_idle']['workers']
    by_name = {s['stage']: s for s in reply['team_idle']['stages']}
    out = {}
    for group, names in GROUPS:
        g = dict.fromkeys(SUMS, 0)
        g['levels'] = [0] * (workers + 2)
        g['alone_waits'] = dict.fromkeys(WAITS, 0)
        g['computing_ns'] = 0
        for name in names:
            s = by_name.get(name)
            if s is None:
                continue
            for key in SUMS:
                g[key] += s[key]
            for k, ns in enumerate(s['levels_ns']):
                g['levels'][k] += ns
                g['computing_ns'] += k * ns
            for wait, ns in zip(WAITS, s['alone_waits_ns']):
                g['alone_waits'][wait] += ns
        if g['wall_ns']:
            out[group] = g
    return out


def mean_cell(attempts):
    """The mean of a cell's attempts, field by field, in seconds."""
    per = [stage_sums(r['reply']) for r in attempts]
    out = {}
    for group, _ in GROUPS:
        have = [p[group] for p in per if group in p]
        if not have:
            continue
        n = len(per)
        g = {key[:-3]: sum(h[key] for h in have) / n / 1e9 for key in SUMS + ('computing_ns',)}
        width = len(have[0]['levels'])
        g['levels'] = [sum(h['levels'][k] for h in have) / n / 1e9 for k in range(width)]
        g['alone_waits'] = {w: sum(h['alone_waits'][w] for h in have) / n / 1e9 for w in WAITS}
        out[group] = g
    call = statistics.mean(r['reply']['call_ns'] for r in attempts) / 1e9
    return dict(call=call, attempts=len(attempts), stages=out,
                counters={k: statistics.mean(r['reply']['counters'].get(k, 0) for r in attempts)
                          for k in ('claim_announcement_waits', 'claim_final_waits', 'claim_head_pivots',
                                    'claim_promotion_fallbacks', 'batches', 'targets')
                          if k in attempts[0]['reply'].get('counters', {})})


def summary(records):
    out = {}
    for key, attempts in sorted(cells(records, 'levels').items()):
        out[f'{key[0]}@{key[1]}'] = mean_cell(attempts)
    return out


def ratio(records, top, bottom):
    """Per cell: the paired ratios top / bottom of `call_ns`, by repetition."""
    out = {}
    a, b = cells(records, top), cells(records, bottom)
    for key in sorted(a):
        pairs = []
        for x in a[key]:
            for y in b.get(key, []):
                if x['rep'] == y['rep'] and x['job'] == y['job']:
                    pairs.append(x['reply']['call_ns'] / y['reply']['call_ns'])
        out[key] = pairs
    return out


def fmt(x, digits=2):
    return f'{x:.{digits}f}'


def tables(records):
    lines = []
    put = lines.append
    base, levels = cells(records, 'base'), cells(records, 'levels')
    idle_base, levels_base = ratio(records, 'idle', 'base'), ratio(records, 'levels', 'base')
    base_z0, z0 = ratio(records, 'base', 'z0'), cells(records, 'z0')
    put('## Calls\n')
    put('| Row | Workers | Z0 call (s), median | `base` call (s), median | Attempts | `base` ÷ Z0 | `idle` ÷ `base` |'
        ' `levels` ÷ `base` | Digests |')
    put('|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for key in sorted(set(base) | set(levels)):
        digests = {r['reply'].get('basis_sha256') for r in records
                   if (r['instance'], r['workers']) == key and (r.get('reply') or {}).get('status') == 'complete'}
        med = lambda pairs: f'{statistics.median(pairs):.3f} ({len(pairs)})' if pairs else '–'
        walls = [r['reply']['call_ns'] / 1e9 for r in base.get(key, [])]
        zw = [r['reply']['call_ns'] / 1e9 for r in z0.get(key, [])]
        put(f"| {key[0]} | {key[1]} | {fmt(statistics.median(zw)) if zw else '–'} | "
            f"{fmt(statistics.median(walls)) if walls else '–'} | {len(walls)} | {med(base_z0.get(key, []))} | "
            f"{med(idle_base.get(key, []))} | {med(levels_base.get(key, []))} | "
            f"{'one' if len(digests) == 1 else len(digests)} |")
    put('\n## Engine clocks, `base` arm, mean (s)\n')
    put('| Row | Workers | ' + ' | '.join(f'`{k[:-3]}`' for k in REMAINDER) + ' |')
    put('|---|--:|' + '--:|' * len(REMAINDER))
    for key in sorted(base):
        have = [r['reply']['remainder_stages'] for r in base[key] if r['reply'].get('remainder_stages')]
        if have:
            put(f'| {key[0]} | {key[1]} | '
                + ' | '.join(fmt(statistics.mean(h.get(k, 0) for h in have) / 1e9) for k in REMAINDER) + ' |')
    for name, cell in summary(records).items():
        workers = int(name.rsplit('@', 1)[1])
        call = cell['call']
        put(f"\n## {name.replace('@', ' at ')} workers: {fmt(call)} s a call, {cell['attempts']} attempts\n")
        put('| Stage | Wall (s) | Share of call | Computing, mean | None computing (s) | Exactly one computing (s) |'
            ' of it the calling thread | One-thread share of call |')
        put('|---|--:|--:|--:|--:|--:|--:|--:|')
        total = collections.Counter()
        for group, _ in GROUPS:
            g = cell['stages'].get(group)
            if not g:
                continue
            zero, one = g['levels'][0], g['levels'][1]
            total.update(wall=g['wall'], zero=zero, one=one, root=g['alone_root'], computing=g['computing'])
            put(f"| {group} | {fmt(g['wall'])} | {100 * g['wall'] / call:.1f}% | {fmt(g['computing'] / g['wall'])} | "
                f"{fmt(zero)} | {fmt(one)} | {fmt(g['alone_root'])} | {100 * one / call:.1f}% |")
        put(f"| **call** | {fmt(total['wall'])} | | {fmt(total['computing'] / total['wall'])} | {fmt(total['zero'])} | "
            f"**{fmt(total['one'])}** | {fmt(total['root'])} | {100 * total['one'] / call:.1f}% |")
        c = cell['stages'].get('ranked pass')
        if c:
            lv = c['levels']
            mid = sum(lv[3:9]) if workers > 8 else sum(lv[3:workers])
            high = sum(lv[9:workers]) if workers > 8 else 0
            put(f"\nRanked pass, {fmt(c['wall'])} s: computing threads 0 / 1 / 2 / 3–{min(8, workers - 1)} / "
                f"{'9–' + str(workers - 1) + ' / ' if workers > 8 else ''}all = {fmt(lv[0])} / {fmt(lv[1])} / "
                f"{fmt(lv[2])} / {fmt(mid)} / {(fmt(high) + ' / ') if workers > 8 else ''}{fmt(sum(lv[workers:]))} s. "
                f"Compute {fmt(c['computing'])} thread-s, in tails {fmt(c['tail_compute'])}; tail-only wall "
                f"{fmt(c['tail_only'])} s. With one thread computing ({fmt(lv[1])} s): it is in a tail for "
                f"{fmt(c['alone_tail'])} s; the others' thread-s are frontier waits "
                f"{fmt(c['alone_waits']['announcement'])}, finished-row waits {fmt(c['alone_waits']['final'])} "
                f"(behind a head that does not serve them {fmt(c['alone_guarded'])}), no row to take "
                f"{fmt(c['alone_waits']['work'])}. Counters: "
                + ', '.join(f'{k} {v:,.0f}' for k, v in cell['counters'].items()) + '.')
    return '\n'.join(lines) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='command', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+')
    e.add_argument('--out', required=True)
    e.add_argument('--exclude', action='append', help='START,END: flag every attempt overlapping the window')
    e.add_argument('--exclude-reason', default='another session ran on the bench CPUs')
    led = sub.add_parser('ledger')
    led.add_argument('job_dirs', nargs='*')
    for name in ('tables', 'json'):
        t = sub.add_parser(name)
        t.add_argument('records')
    a = p.parse_args()
    if a.command == 'extract':
        census.extract(a)
    elif a.command == 'ledger':
        census.ledger(a)
    elif a.command == 'tables':
        sys.stdout.write(tables(read(a.records)))
    else:
        print(json.dumps(summary(read(a.records)), indent=1))


if __name__ == '__main__':
    main()
