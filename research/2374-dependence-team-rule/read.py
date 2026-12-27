#!/usr/bin/env python3
"""#2374: the dependence team's size rule, its census and its development A/B.

    read.py census --cand BIN > census.tsv              # the rule's own reply at 1, 8, 32; owed to #2459
    read.py ab GROUP --base BIN --cand BIN >> ab.jsonl  # interleaved attempts, arms rotated
    read.py tables routes-main.tsv ab.jsonl.gz [--first ab-first.jsonl.gz] > tables.md

`--base` is `m34_matrix` built from `main`, `--cand` the same example built from this branch.
Rows are the committed inputs of #2277's guards, #2279's panel and #2276's point read, from the
pinned store. Development mode: `taskset` on the first w of CPUs 8-39, no reservation. The read
asks `tools/bench-job quiet-needed` every 30 s, between attempts, and exits 75 if a publication job is live.
"""
import argparse
import collections
import concurrent.futures
import csv
import datetime
import gzip
import importlib.util
import json
import pathlib
import statistics
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIMITS = ['--engine', 'adaptive', '--live-budget-mb', '68720', '--matrix-side', '100000000',
          '--conversion-mb', '68720', '--conversion-dimension', '40000']
WALK = ['--conversion', 'classical', '--border-ceiling', '64G']
RULE, TEAM = ['--sized-dependence-team'], ['--dependence-workers', '16']
KB = ['pt-poseidon2-rf2-rp2-s0@koalabear', 'pt-poseidon2-rf2-rp2-s1@koalabear']
K13 = 'conv-katsura-13@wide64'

# group: task, rows, workers, pairs, extra argv of every arm, arms (name, binary, argv).
FOUR = [('base', 'base', []), ('off', 'cand', []), ('rule', 'cand', RULE), ('team16', 'cand', TEAM)]
THREE = [('off', 'cand', []), ('rule', 'cand', RULE), ('team16', 'cand', TEAM)]
GROUPS = {
    # The rows that blocked P5 as a global default, on #2277's command line.
    'blocking': dict(task='point', rows=KB, workers=[8, 32], pairs=9, extra=[], arms=FOUR),
    # P5's claimed row, the forced walk, and its default route, which is Wiedemann's.
    'k13walk': dict(task='lex', rows=[K13], workers=[16, 32], pairs=3, extra=WALK, arms=THREE[:2]),
    'k13': dict(task='lex', rows=[K13], workers=[16], pairs=3, extra=[], arms=THREE[:2]),
    # Forced walks either side of the rule's two dimensions, over 64-bit and 31-bit primes.
    'wide': dict(task='lex', rows=['eco-12@w59', 'katsura-12@w59'], workers=[16], pairs=5,
                 extra=WALK, arms=THREE),
    'narrow': dict(task='lex', rows=['eco-12@babybear', 'katsura-12@babybear', 'katsura-13@babybear'],
                   workers=[16], pairs=5, extra=WALK, arms=THREE),
    # The one completed census row besides the blocking two whose default route is the walk at
    # D > 1: D = 1,820 over BabyBear, under the narrow dimension, so the rule keeps one thread.
    'held': dict(task='lex', rows=['bilinear-4x12-s1@babybear'], workers=[8], pairs=3, extra=[], arms=THREE),
}


def load(issue_dir):
    spec = importlib.util.spec_from_file_location('plan_' + issue_dir[:4], ROOT / 'research' / issue_dir / 'plan.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def rows():
    """set, id -> record path, in census order."""
    sys.path.insert(0, str(ROOT / 'research' / '2277-combined'))
    out = collections.OrderedDict()
    for i in load('2277-combined').DISPATCH.guard_rows():
        out[i['params']['id']] = ('guard', i['inputs']['record']['path'])
    for v in json.loads((ROOT / 'research/2279-panel/inputs.json').read_text()).values():
        out.setdefault(v['id'], ('panel', v['path']))
    for rid, v in json.loads((ROOT / 'research/2276-point-switches/inputs.json').read_text()).items():
        out.setdefault(rid, ('point', v['path']))
    return out


CHECKED = [0.0]


def quiet():
    """Exit 75 if a publication job or a whole-box window is live: this read must not run beside one.

    The check takes about 13 s of one core, so it is made at most once every 30 s, off the clock."""
    if time.monotonic() - CHECKED[0] < 30:
        return
    if subprocess.run([str(ROOT / 'tools' / 'bench-job'), 'quiet-needed'], capture_output=True).returncode != 1:
        sys.exit(75)
    CHECKED[0] = time.monotonic()


def attempt(binary, path, rid, workers, task, argv, wall, first=8):
    quiet()
    cpus = f'{first}-{first + workers - 1}'
    done = subprocess.run(
        ['taskset', '-c', cpus, binary, '--catalog', path, '--id', rid, '--workers', str(workers),
         '--task', task, '--wall-s', str(wall), '--stages'] + LIMITS + argv,
        capture_output=True, text=True)
    try:
        return json.loads(done.stdout)
    except json.JSONDecodeError:
        return dict(status=f'exit {done.returncode}', call_ns=None)


def census(args):
    """`--task lex` under the rule, at 1, 8 and 32 workers. The decision is the reply's.

    Nothing is timed, so a row's three attempts run at once, on CPUs 8, 9-16 and 17-48."""
    print('\t'.join(['set', 'row', 'workers', 'status', 'stopped_at', 'route', 'fallback', 'dimension', 'modulus',
                     'team', 'fires']))
    for rid, (kind, path) in rows().items():
        if args.only and rid not in args.only:
            continue
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            replies = list(pool.map(
                lambda cell: attempt(args.cand, path, rid, cell[0], 'lex', RULE, args.wall, cell[1]),
                [(1, 8), (8, 9), (32, 17)]))
        for workers, r in zip((1, 8, 32), replies):
            f = r.get('fglm') or {}
            narrow = int(r.get('characteristic') or 0) < 1 << 32
            team = f.get('dependence_team')
            print('\t'.join(str(v) for v in (
                kind, rid, workers, r.get('status'), f.get('stopped_at'), f.get('route'), f.get('wiedemann_fallback'),
                f.get('quotient_dimension'), 'narrow' if narrow else 'wide', team, team is not None and team > 1)),
                flush=True)


def ab(args):
    group = GROUPS[args.group]
    table = rows()
    for rid in (args.rows or group['rows']):
        for workers in group['workers']:
            for rep in range(args.pairs or group['pairs']):
                arms = group['arms']
                for k in range(len(arms)):
                    name, which, argv = arms[(k + rep) % len(arms)]
                    started = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
                    r = attempt(getattr(args, which), table[rid][1], rid, workers, group['task'],
                                group['extra'] + argv, 1740)
                    f = r.get('fglm') or {}
                    stages = r.get('point_stages') or {}
                    print(json.dumps(dict(
                        started=started, group=args.group, row=rid, workers=workers, rep=rep, arm=name, status=r.get('status'),
                        call_ns=r.get('call_ns'), fglm_ns=r.get('fglm_ns'),
                        dependence_ns=f.get('dependence_ns', stages.get('dependence_ns')),
                        route=f.get('route'), dimension=f.get('quotient_dimension'), team=f.get('dependence_team'),
                        digest=r.get('basis_sha256') or r.get('lex_sha256'), point=r.get('point'),
                        coordinates=r.get('coordinates'), peak_rss_bytes=r.get('peak_rss_bytes'))), flush=True)


def ratio(cells, arm, against, field):
    pairs = [cells[arm][rep][field] / cells[against][rep][field]
             for rep in sorted(cells[arm]) if rep in cells[against]
             and cells[arm][rep][field] and cells[against][rep][field]]
    if not pairs:
        return '—'
    return f'{statistics.median(pairs):.3f} [{min(pairs):.3f}, {max(pairs):.3f}] ({len(pairs)})'


def tables(args):
    print('# #2374: tables\n\nWritten by `read.py tables`. Development figures.\n\n## 1. Routes on `main`, and the '
          'rule\'s decision derived from them\n\n`routes-main.tsv`: `--task lex --stages` on the `base` binary at 8 '
          'workers, 150 s wall, untimed. `fires` is derived: the conversion reached the classical walk at a '
          'dimension of the rule. `unknown`: stopped before a route was known.\n')
    cells = list(csv.DictReader(open(args.census), delimiter='\t'))
    print('| Set | Row | Status | Route (fallback) | D | Modulus | Fires |')
    print('|---|---|---|---|--:|---|---|')
    for c in cells:
        status = c['status'] if c['stop'] == 'None' else f"{c['status']}: {c['stop']}"
        route = c['route'] if c['fallback'] == 'None' else f"{c['route']} ({c['fallback']})"
        print(f"| {c['set']} | `{c['row']}` | {status} | {route} | {c['dimension']} | {c['modulus']} | "
              f"{'**yes**' if c['fires'] == 'yes' else c['fires']} |")
    count = collections.Counter(c['fires'] for c in cells)
    print(f"\n{len(cells)} rows: {count['no']} no, {count['yes']} yes "
          f"({', '.join(c['row'] for c in cells if c['fires'] == 'yes')}), {count['unknown']} unknown.\n")

    print('## 2. A/B\n\nMedian seconds of the call (and of the dependence stage), then median paired ratios of the '
          'call with [least, greatest] and (pairs). `team` is the lex reply\'s `fglm.dependence_team` by arm.\n')
    ab_table(args.records)
    if args.first:
        print('\n## 3. The first read, at `11eecaf2`: the narrow dimension was 4,096\n\nThe same arms on the first '
              'candidate binary, whose rule differs only in `DEPENDENCE_TEAM_NARROW_DIMENSION`. Its `team16` '
              'columns are what moved that dimension to 2,048.\n')
        ab_table(args.first)


def ab_table(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    grouped = collections.OrderedDict()
    for r in records:
        grouped.setdefault((r['group'], r['row'], r['workers']), collections.defaultdict(dict))[r['arm']][r['rep']] = r
    print('| Group | Row | Workers | D, route; team | Arm: call s (dependence s) | rule ÷ off | team16 ÷ off | off ÷ base | rule ÷ base | Answers |')
    print('|---|---|--:|---|---|---|---|---|---|---|')
    for (group, rid, workers), arms in grouped.items():
        def median(arm, field):
            values = [a[field] for a in arms[arm].values() if a[field]]
            return statistics.median(values) / 1e9 if values else float('nan')
        shown = '; '.join(f"`{arm}` {median(arm, 'call_ns'):.3f} ({median(arm, 'dependence_ns'):.3f})" for arm in arms)
        some = next(iter(next(iter(arms.values())).values()))
        answers = {json.dumps([a['digest'], a['point'], a['coordinates']]) for arm in arms.values() for a in arm.values()}
        complete = all(a['status'] == 'complete' for arm in arms.values() for a in arm.values())
        teams = ', '.join(f"`{arm}` {next(iter(arms[arm].values()))['team']}" for arm in arms)
        where = f"{some['dimension']}, {some['route']}; {teams}" if some['dimension'] else 'point task'
        print(f"| {group} | `{rid}` | {workers} | {where} | {shown} | "
              f"{ratio(arms, 'rule', 'off', 'call_ns')} | {ratio(arms, 'team16', 'off', 'call_ns')} | "
              f"{ratio(arms, 'off', 'base', 'call_ns')} | {ratio(arms, 'rule', 'base', 'call_ns')} | "
              f"{'one' if len(answers) == 1 and complete else '**DIFFER**'} |")


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest='command', required=True)
    c = sub.add_parser('census')
    c.add_argument('--cand', required=True)
    c.add_argument('--wall', type=int, default=150)
    c.add_argument('--only', nargs='*')
    a = sub.add_parser('ab')
    a.add_argument('group', choices=sorted(GROUPS))
    a.add_argument('--base', required=True)
    a.add_argument('--cand', required=True)
    a.add_argument('--rows', nargs='*')
    a.add_argument('--pairs', type=int)
    t = sub.add_parser('tables')
    t.add_argument('census')
    t.add_argument('records')
    t.add_argument('--first')
    args = parser.parse_args()
    dict(census=census, ab=ab, tables=tables)[args.command](args)


if __name__ == '__main__':
    main()
