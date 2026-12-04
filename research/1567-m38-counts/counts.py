#!/usr/bin/env python3
"""#1567: deterministic work counts of Zeebra and grobx 0.202.1 on the development rows at 2^31 - 1.

    counts.py run   --catalog CATALOG --matrix M34_MATRIX --driver GROBX_DRIVER --out RECORDS
    counts.py table RECORDS > tables.md
    counts.py scrub RECORDS OUT        # strip times and memory figures (`run` already does)

`run` makes three attempts a row, each a fresh process at one worker or thread:

- `zeebra-sig`: `m34_matrix --engine sig --stages --lane-census arms`, built with
  `--features research-sigf4-split,research-lane-census`. Its `counters` carry the engine's totals
  and `split_batches`, one entry a batch; `lane_census` the lane kernel's work by arm.
- `zeebra-adaptive`: `m34_matrix --engine adaptive`, the scored dispatcher, to confirm that it takes
  the signature route with the same basis.
- `grobx-exact` and `grobx-default`: `tools/external/grobx-driver` with and without
  `exact_reduction`, digest only. grobx's counts are its call report's `run`, `round`, `inter` and
  `ran` lines; `table` parses them.

Only counts are read, and `run` writes no time or memory figure (`scrub`).
"""
import argparse
import gzip
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROWS = ('gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-12', 'gen-chandrasekhar-h-13', 'katsura-12',
        'katsura-13', 'eco-12', 'eco-13', 'mq-full-11-s0', 'mq-full-12-s0', 'noon-9', 'noon-10')
FIELD = 'm31'
WALL_S = 1800

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))


def grobx_request(record, exact):
    import m34_public_corpus as public  # noqa: E402
    request = dict(variables=record['variables'], modulus=int(record['field']['characteristic']),
                   order='grevlex', workers=1, generators=public.generator_texts(record),
                   mode='raw', digest_only=True, wall_ns=WALL_S * 10**9)
    if exact:
        request['exact_reduction'] = True
    return request


def run(a):
    records = {r['id']: r for r in json.loads(Path(a.catalog).read_text())}
    scratch = Path(a.out).with_suffix('.requests')
    scratch.mkdir(exist_ok=True)
    with open(a.out, 'a') as out:
        for row in ROWS:
            rid = f'{row}@{FIELD}'
            matrix = [a.matrix, '--catalog', a.catalog, '--id', rid, '--workers', '1',
                      '--wall-s', str(WALL_S)]
            arms = [('zeebra-sig', matrix + ['--engine', 'sig', '--stages', '--lane-census', 'arms']),
                    ('zeebra-adaptive', matrix + ['--engine', 'adaptive'])]
            for name, exact in (('grobx-exact', True), ('grobx-default', False)):
                path = scratch / f'{row}-{name}.json'
                path.write_text(json.dumps(grobx_request(records[rid], exact)))
                arms.append((name, [a.driver, str(path)]))
            for arm, argv in arms:
                print(rid, arm, file=sys.stderr, flush=True)
                reply = json.loads(subprocess.run(argv, capture_output=True, text=True, check=True).stdout)
                out.write(json.dumps(scrub(dict(reply, arm=arm, row=rid)), sort_keys=True) + '\n')
                out.flush()


TIMED = re.compile(r'(_ns|_ticks|ticks|rss_bytes|live_bytes)$')
SECONDS = re.compile(r'^\d+\.\d{6}$')


def scrub(reply):
    """The reply without its times and memory figures, which a laptop read does not publish: every
    `*_ns`, tick, RSS and live-byte field, the inputs echoed back, and in grobx's report each line's
    timestamp and every field whose value is a duration."""
    def clean(x):
        if isinstance(x, dict):
            return {k: clean(v) for k, v in x.items() if not TIMED.search(k)}
        return x
    reply = clean(reply)
    for key in ('generator_echoes', 'input_text', 'input', 'build_metadata'):
        reply.pop(key, None)
    if reply.get('report'):
        lines = []
        for line in reply['report'].splitlines():
            words = line.split()
            if SECONDS.match(words[0]):
                words = words[1:]
            lines.append(' '.join(w for w in words if not SECONDS.match(w.partition('=')[2])
                                  and 'rss' not in w.partition('=')[0]))
        reply['report'] = '\n'.join(lines)
    return reply


def scrub_file(a):
    with open(a.out, 'w') as out:
        for reply in load(a.records):
            out.write(json.dumps(scrub(reply), sort_keys=True) + '\n')


def load(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def fields(line):
    """The kind and the key=value fields of a grobx report line, with or without its timestamp."""
    words = line.split()
    if SECONDS.match(words[0]):
        words = words[1:]
    return words[0], {k: v for k, _, v in (w.partition('=') for w in words[1:]) if _}


def grobx_counts(reply):
    """Per run: its engine and reduce mode, and its rounds; the final interreduction; the outcome."""
    runs, inter, ran = [], None, None
    for line in reply['report'].splitlines():
        kind, f = fields(line)
        if kind == 'run':
            runs.append(dict(engine=f['engine'], reduce=f.get('reduce'), why=f.get('why'), rounds=[]))
        elif kind == 'round':
            runs[-1]['rounds'].append({k: f[k] for k in (
                'number', 'degree', 'rows', 'given', 'kept', 'columns', 'entries', 'index', 'pivots',
                'zero', 'zero-rows', 'reductions', 'subtracted', 'added', 'bands') if k in f})
        elif kind == 'inter':
            inter = {k: f[k] for k in ('rows', 'given', 'columns', 'entries', 'subtracted', 'elements')}
        elif kind == 'ran':
            ran = f
    return runs, inter, ran


def num(x):
    return int(x) if x not in (None, '') else 0


def millions(x):
    return f'{x / 1e6:,.1f}'


def table(a):
    replies = load(a.records)
    by = {(r['row'], r['arm']): r for r in replies}
    arms = ('zeebra-sig', 'zeebra-adaptive', 'grobx-exact', 'grobx-default')
    rows = [f'{r}@{FIELD}' for r in ROWS if all((f'{r}@{FIELD}', arm) in by for arm in arms)]
    out = []
    w = out.append

    # Checks: same basis on every arm; the dispatcher on the signature route with the same work; the
    # per-batch log sums to the engine's totals.
    for rid in rows:
        z, d = by[(rid, 'zeebra-sig')], by[(rid, 'zeebra-adaptive')]
        digests = {z['basis_sha256'], d['basis_sha256'], by[(rid, 'grobx-exact')]['basis_reduced_v1'],
                   by[(rid, 'grobx-default')]['basis_reduced_v1']}
        assert len(digests) == 1, (rid, digests)
        assert d['route'] == 'Signature', (rid, d['route'])
        c = z['counters']
        batches = c['split_batches']
        assert len(batches) == c['batches'], rid
        assert sum(b['products'] for b in batches) == c['coefficient_products'], rid
        assert sum(b['targets'] for b in batches) == c['targets'], rid
        assert sum(b['zero_rows'] for b in batches) == c['zero_rows'], rid
        assert sum(b['elements'] for b in batches) == c['elements_added'], rid
        lc = z['lane_census']
        assert lc['lane_products'] + lc['field_products'] == c['coefficient_products'], rid

    w('# #1567 count tables\n')
    w('Generated by `counts.py table` from `records.jsonl.gz`. Every figure is a count; no time is '
      'read. Products and charges in millions.\n')

    w('## 1. Whole call, Zeebra (signature engine, serial cascade) against grobx `exact_reduction`\n')
    w('A grobx charge is a pivot row\'s whole length, its leading entry included, once per row it is '
      'subtracted from; a Zeebra product is one entry of a pivot\'s tail. So Z products + Z '
      'applications (every pivot consultation that subtracted, from the lane census) is the figure '
      'on grobx\'s footing.\n')
    w('| Row | Z batches | g rounds | Z rows reduced | g rows reduced | Z zero rows | g zero rows '
      '| Z elements | g pivots made | Z products | Z products + applications | g charges '
      '| (Z products + applications) ÷ g | Z largest matrix | g largest matrix |')
    w('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|---|')
    summary = {}
    for rid in rows:
        c = by[(rid, 'zeebra-sig')]['counters']
        runs, inter, ran = grobx_counts(by[(rid, 'grobx-exact')])
        rounds = [r for run in runs for r in run['rounds']]
        g_red = sum(num(r['reductions']) for r in rounds)
        g_zero = sum(num(r['zero']) for r in rounds)
        g_piv = sum(num(r['pivots']) for r in rounds)
        g_sub = sum(num(r['subtracted']) for r in rounds)
        g_add = sum(num(r['added']) for r in rounds)
        big = max(rounds, key=lambda r: num(r['rows']) * num(r['columns']))
        zbig = max(((b['targets'] + b['reducers'], b['columns']) for b in c['split_batches']),
                   key=lambda t: t[0] * t[1])
        summary[rid] = dict(g_sub=g_sub, g_add=g_add, runs=runs, inter=inter)
        lc = by[(rid, 'zeebra-sig')]['lane_census']
        apps = lc['dense_applications'] + lc['sparse_applications'] + lc['field_pivot_applications']
        footing = c['coefficient_products'] + apps
        w(f"| `{rid}` | {c['batches']} | {len(rounds)} | {c['targets']:,} | {g_red:,} | "
          f"{c['zero_rows']:,} | {g_zero:,} | {c['elements_added']:,} | {g_piv:,} | "
          f"{millions(c['coefficient_products'])} | {millions(footing)} | {millions(g_sub)} | "
          f"{footing / g_sub:.3f} | "
          f"{zbig[0]:,} × {zbig[1]:,} | "
          f"{num(big['rows']):,} × {num(big['columns']):,} |")
    w('')
    w('The largest matrix is the batch or round with the most rows × columns. (Zeebra\'s '
      '`max_matrix_rows` and `max_matrix_columns` are separate maxima and may come from two '
      'batches.)\n')
    w('grobx\'s `added` (row loads charged as additions) is '
      + ', '.join(f"{summary[r]['g_add']:,}" for r in rows) + ' on these rows, in order.\n')

    w('## 2. grobx\'s runs and reduce modes\n')
    w('| Row | `exact_reduction` | charges in band rounds | default | charges in band rounds |')
    w('|---|---|--:|---|--:|')
    for rid in rows:
        cells = []
        for arm in ('grobx-exact', 'grobx-default'):
            runs, _, _ = grobx_counts(by[(rid, arm)])
            cells.append('; '.join(
                f"{r['engine']} ({r['reduce']}) {len(r['rounds'])} rounds"
                + (f", bands in {sum(x['bands'] == 'yes' for x in r['rounds'])}"
                   if any(x['bands'] == 'yes' for x in r['rounds']) else '')
                for r in runs))
            rounds = [x for r in runs for x in r['rounds']]
            banded = sum(num(x['subtracted']) for x in rounds if x['bands'] == 'yes')
            cells.append(f"{banded / max(1, sum(num(x['subtracted']) for x in rounds)):.1%}")
        w(f'| `{rid}` | ' + ' | '.join(cells) + ' |')
    w('')
    w('A round reduces in bands of four rows where its matrix holds 64 entries a row or more in the '
      'mean. "In band rounds" is the share of the run\'s charges spent in such rounds; inside one, a '
      'pivot that only one band row needs takes the one-row step.\n')

    w('## 3. grobx default against `exact_reduction`\n')
    w('| Row | exact: rows reduced | zero | charges | default: rows reduced | zero by reduction '
      '| zero rows (incl. ruled by tests) | charges | default ÷ exact charges |')
    w('|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for rid in rows:
        figs = []
        for arm in ('grobx-exact', 'grobx-default'):
            runs, _, _ = grobx_counts(by[(rid, arm)])
            rounds = [r for run in runs for r in run['rounds']]
            figs.append((sum(num(r['reductions']) for r in rounds), sum(num(r['zero']) for r in rounds),
                         sum(num(r.get('zero-rows')) for r in rounds),
                         sum(num(r['subtracted']) for r in rounds)))
        (er, ez, _, es), (dr, dz, dzr, ds) = figs
        w(f'| `{rid}` | {er:,} | {ez:,} | {millions(es)} | {dr:,} | {dz:,} | {dzr:,} | {millions(ds)} '
          f'| {ds / es:.2f} |')
    w('')

    w('## 3b. Symbolic preprocessing and pair bookkeeping: volumes\n')
    w('Matrix rows and entries summed over Zeebra\'s batches and grobx\'s rounds (the output of '
      'symbolic preprocessing). grobx\'s `kept` rows are reducer rows a round took from the matrix '
      'before instead of building them. Pairs: Zeebra\'s `pairs_created`, against grobx\'s '
      '`considered` and `queued` from its `ran` line; the two engines\' criteria differ, so these '
      'are volumes, not like-for-like counts.\n')
    w('| Row | Z matrix rows | g matrix rows | g kept | Z entries (M) | g entries (M) | Z ÷ g entries '
      '| Z pairs created | g pairs considered | g queued |')
    w('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for rid in rows:
        c = by[(rid, 'zeebra-sig')]['counters']
        zr = sum(b['targets'] + b['reducers'] for b in c['split_batches'])
        ze = sum(b['entries'] for b in c['split_batches'])
        runs, _, _ = grobx_counts(by[(rid, 'grobx-exact')])
        rounds = [x for r in runs for x in r['rounds']]
        gr, gk, ge = (sum(num(x[k]) for x in rounds) for k in ('rows', 'kept', 'entries'))
        rans = [fields(line)[1] for line in by[(rid, 'grobx-exact')]['report'].splitlines()
                if fields(line)[0] == 'ran']
        considered = sum(num(f.get('considered')) for f in rans)
        queued = sum(num(f.get('queued')) for f in rans)
        w(f"| `{rid}` | {zr:,} | {gr:,} | {gk:,} | {millions(ze)} | {millions(ge)} | {ze / ge:.2f} | "
          f"{c['pairs_created']:,} | {considered:,} | {queued:,} |")
    w('')

    w('## 4. Final interreduction\n')
    w('| Row | Z rows | Z columns | Z nonzeros | Z products | g rows | g columns | g entries | g charges |')
    w('|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for rid in rows:
        c = by[(rid, 'zeebra-sig')]['counters']
        i = summary[rid]['inter'] or {}
        w(f"| `{rid}` | {c['interreduction_rows']:,} | {c['interreduction_columns']:,} | "
          f"{c['interreduction_nonzeros']:,} | {millions(c['interreduction_products'])} | "
          f"{num(i.get('rows')):,} | {num(i.get('columns')):,} | {num(i.get('entries')):,} | "
          f"{millions(num(i.get('subtracted')))} |")
    w('')

    w('## 5. Zeebra\'s lane kernel by arm\n')
    w('| Row | lane batches | field-row batches | dense applications | sparse applications '
      '| field-row applications | dense products | sparse products | field-row products '
      '| sparse share of products | products ÷ application |')
    w('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for rid in rows:
        lc = by[(rid, 'zeebra-sig')]['lane_census']
        apps = lc['dense_applications'] + lc['sparse_applications'] + lc['field_pivot_applications']
        prods = lc['dense_products'] + lc['sparse_products'] + lc['field_pivot_products']
        w(f"| `{rid}` | {lc['lane_batches']} | {lc['field_batches']} | {lc['dense_applications']:,} | "
          f"{lc['sparse_applications']:,} | {lc['field_pivot_applications']:,} | "
          f"{millions(lc['dense_products'])} | {millions(lc['sparse_products'])} | "
          f"{millions(lc['field_pivot_products'])} | {lc['sparse_products'] / prods:.1%} | "
          f"{prods / apps:.1f} |")
    w('')

    w('## 6. By degree\n')
    w('Zeebra\'s batches and grobx\'s rounds summed per degree (signature degree for Zeebra, the '
      'round\'s degree for grobx). Rows = rows reduced; matrix = the largest batch or round of the '
      'degree, rows × columns.\n')
    for rid in rows:
        c = by[(rid, 'zeebra-sig')]['counters']
        z = defaultdict(lambda: dict(n=0, rows=0, zero=0, products=0, big=(0, 0)))
        for b in c['split_batches']:
            s = z[b['degree']]
            s['n'] += 1
            s['rows'] += b['targets']
            s['zero'] += b['zero_rows']
            s['products'] += b['products']
            shape = (b['targets'] + b['reducers'], b['columns'])
            s['big'] = max(s['big'], shape, key=lambda t: t[0] * t[1])
        g = defaultdict(lambda: dict(n=0, rows=0, zero=0, products=0, big=(0, 0)))
        runs, _, _ = grobx_counts(by[(rid, 'grobx-exact')])
        for run in runs:
            for r in run['rounds']:
                s = g[num(r['degree'])]
                s['n'] += 1
                s['rows'] += num(r['reductions'])
                s['zero'] += num(r['zero'])
                s['products'] += num(r['subtracted'])
                shape = (num(r['rows']), num(r['columns']))
                s['big'] = max(s['big'], shape, key=lambda t: t[0] * t[1])
        w(f'### `{rid}`\n')
        w('| Degree | Z batches | Z rows | Z zero | Z products | Z largest | g rounds | g rows | g zero '
          '| g charges | g largest | Z ÷ g |')
        w('|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|---|--:|')
        for deg in sorted(set(z) | set(g)):
            zs, gs = z.get(deg), g.get(deg)

            def cells(s):
                if s is None:
                    return ['—'] * 5
                return [str(s['n']), f"{s['rows']:,}", f"{s['zero']:,}", millions(s['products']),
                        f"{s['big'][0]:,} × {s['big'][1]:,}"]
            ratio = (f"{zs['products'] / gs['products']:.2f}" if zs and gs and gs['products'] else '—')
            w(f'| {deg} | ' + ' | '.join(cells(zs) + cells(gs)) + f' | {ratio} |')
        w('')
    print('\n'.join(out))


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    for name in ('catalog', 'matrix', 'driver', 'out'):
        r.add_argument(f'--{name}', required=True)
    t = sub.add_parser('table')
    t.add_argument('records')
    s = sub.add_parser('scrub')
    s.add_argument('records')
    s.add_argument('out')
    a = p.parse_args()
    {'run': run, 'table': table, 'scrub': scrub_file}[a.cmd](a)


if __name__ == '__main__':
    main()
