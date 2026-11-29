#!/usr/bin/env python3
"""#1248 item 1: every signature-routed row of the M35 panel under both rewrite orders, counted.

    panel.py rows                                     # the rows and why each is in
    panel.py run --study BIN --catalog CATALOG [--out runs.jsonl] [--ids a,b]
    panel.py table [runs.jsonl.gz] > table.md

A row is signature-routed when `GradedEngine::Adaptive` took the signature route on it in #1200's
publication records (`research/1200-m35-publication/records.jsonl.gz`, arm `adaptive`). Each row
runs three fresh processes, one worker: shipping F4 (the reference digest), then the signature
engine under Schreyer / `⊴_rat` and Schreyer / `⊴_add`. Counts are deterministic, so one solve
per cell is the record; the clocks are for scale only.
"""
import argparse
import gzip
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PANEL = ROOT / 'research/1162-m35-baseline/panel.json'
ROUTES = ROOT / 'research/1200-m35-publication/records.jsonl.gz'
# The panel's field suffixes, as `sig_f4_study --field` names them.
FIELD = {'m31': 'm31', 'p31': 'm31', 'w59': 'w59', 'p64': 'w59', 'gf32003': 'gf32003',
         'gf2': 'gf2', 'babybear': 'babybear', 'koalabear': 'koalabear'}
CELLS = [('f4', None), ('sigf4', 'ratio'), ('sigf4', 'newest')]
LIVE_GIB = '6'
WALL_S = '900'


def panel_ids():
    """Every declared row, as `research/1162-m35-baseline/catalog.py` enumerates them."""
    panel = json.loads(PANEL.read_text())
    ids = []
    for family in panel['families']:
        for row in family['rows'] + family.get('frontier', []):
            ids += [f'{row}@{f}' for f in family['fields']]
        ladder = family.get('ladder')
        if ladder:
            ids += [f'{ladder["row"]}@{f}' for f in ladder['fields'] if f not in family['fields']]
    return ids


def routes():
    out = {}
    with gzip.open(ROUTES, 'rt') as f:
        for line in f:
            r = json.loads(line)
            if r.get('arm') == 'adaptive' and r.get('route'):
                out.setdefault(r['id'], set()).add(r['route'])
    return out


def signature_rows():
    seen = routes()
    rows, other = [], []
    for i in dict.fromkeys(panel_ids()):
        (rows if seen.get(i) == {'Signature'} else other).append((i, sorted(seen.get(i, {'unread'}))))
    return rows, other


def run(args):
    rows = [i for i, _ in signature_rows()[0]]
    if args.ids:
        wanted = args.ids.split(',')
        rows = [i for i in rows if i in wanted]
    with open(args.out, 'a') as out:
        for i in rows:
            field = FIELD[i.rsplit('@', 1)[1]]
            for engine, rewrite in CELLS:
                argv = [args.study, '--field', field, '--catalog', args.catalog, '--name', i,
                        '--engine', engine, '--workers', '1', '--wall-s', WALL_S, '--digest-only']
                if engine == 'sigf4':
                    argv += ['--module', 'schreyer', '--rewrite', rewrite, '--live-gib', LIVE_GIB]
                done = subprocess.run(argv, capture_output=True, text=True)
                line = done.stdout.strip().splitlines()[-1] if done.stdout.strip() else ''
                try:
                    record = json.loads(line)
                except json.JSONDecodeError:
                    record = {'name': i, 'engine': engine, 'rewrite': rewrite or 'ratio',
                              'status': 'process-failed', 'rc': done.returncode,
                              'stderr': done.stderr[-2000:]}
                out.write(json.dumps(record, sort_keys=True) + '\n')
                out.flush()
                s = record.get('statistics') or {}
                print(i, engine, rewrite, record.get('status'), s.get('coefficient_products'),
                      file=sys.stderr, flush=True)


def load(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def table(args):
    records = load(args.runs)
    by = {(r['name'], r['engine'], r.get('rewrite') if r['engine'] == 'sigf4' else None): r
          for r in records}
    fmt = '{:,}'.format
    print('| row | products ⊴_rat | products ⊴_add | add / rat | reducer rows rat → add | '
          'singular rows rat → add | elements rat → add | digests |')
    print('|---|---:|---:|---:|---:|---:|---:|---|')
    rises = []
    for i, _ in signature_rows()[0]:
        f4 = by.get((i, 'f4', None))
        rat, add = by.get((i, 'sigf4', 'ratio')), by.get((i, 'sigf4', 'newest'))
        if not all(r and r.get('status') == 'complete' for r in (rat, add)):
            print(f'| `{i}` | {rat and rat.get("status")} | {add and add.get("status")} | | | | | |')
            continue
        a, b = rat['statistics'], add['statistics']
        same = rat['basis_m33'] == add['basis_m33']
        ref = f4 and f4.get('status') == 'complete' and f4['basis_m33'] == rat['basis_m33']
        digest = ('equal' if same else 'DIFFER') + (', = F4' if ref else ', F4 not matched')
        ratio = b['coefficient_products'] / a['coefficient_products']
        if b['coefficient_products'] > a['coefficient_products']:
            rises.append(i)
        print(f'| `{i}` | {fmt(a["coefficient_products"])} | {fmt(b["coefficient_products"])} | '
              f'{ratio:.3f} | {fmt(a["reducer_rows"])} → {fmt(b["reducer_rows"])} | '
              f'{fmt(a["singular_rows"])} → {fmt(b["singular_rows"])} | '
              f'{fmt(a["elements_added"])} → {fmt(b["elements_added"])} | {digest} |')
    print()
    print('Rows whose products rise under ⊴_add: ' + (', '.join(f'`{i}`' for i in rises) or 'none'))


def rows(_args):
    sig, other = signature_rows()
    print(f'{len(sig)} signature-routed rows:')
    for i, _ in sig:
        print(' ', i)
    print(f'{len(other)} other declared rows:')
    for i, r in other:
        print(' ', i, '; '.join(r))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('rows')
    r = sub.add_parser('run')
    r.add_argument('--study', required=True)
    r.add_argument('--catalog', required=True)
    r.add_argument('--out', default=str(HERE / 'runs.jsonl'))
    r.add_argument('--ids')
    t = sub.add_parser('table')
    t.add_argument('runs', nargs='?', default=str(HERE / 'runs.jsonl.gz'))
    args = p.parse_args()
    {'rows': rows, 'run': run, 'table': table}[args.command](args)


if __name__ == '__main__':
    main()
