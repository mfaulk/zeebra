#!/usr/bin/env python3
"""#1333: the M36 panel (plan §5) as `corpus-instance-v1` records, the split, and the counts that
choose its MQ rungs and its application family.

    catalog.py build     --qualify BIN --out CATALOG          # every declared and candidate row
    catalog.py rows                                           # panel.json's scoreboard rows, checked
    catalog.py counts    --catalog CATALOG --study BIN --out RECORDS [--ids ID,...]
    catalog.py reference --catalog CATALOG --matrix BIN --out RECORDS [--ids ID,...]
    catalog.py grobx     --catalog CATALOG --driver BIN --out RECORDS [--ids ID,...]
    catalog.py table     RECORDS ...                          # counts.md

`--panel-dir DIR`, before the subcommand, reads another panel's `panel.json` and writes its
`catalog-digests.json` there: M37's is `research/1424-m37-panel` (#1424). Such a panel may name
several untouched supports, a `lineage_label`, and `reported_fields` whose rows are run but not scored.

Generators, as M35 used them: Chandrasekhar-H by `m34_public_corpus.reduce_record` from its exact M34
input; Katsura, Eco, Noon and dense MQ by `m33_qualify --input-only`, and Eco-14 by #1163's transcription
of `benchmark_systems::eco`. Dense MQ is `mq-full-N-s0`, which is the frozen wide-corpus `mq-random-N`
(`research/wide-corpus/cases.json`), held to it wherever the corpus has the row: `mq-full-11-s0`
at Goldilocks is the MQ11 every earlier note means. `counts`, `reference` and
`grobx` refuse an untouched row: nothing in this directory reads one.
"""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'tools'))
sys.path.insert(0, str(ROOT / 'research' / '1163-m35-confirmation'))
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402

CAP_S = 300


M36_LABEL = 'm36-panel-v1 (#1333)'


def panel(directory=HERE):
    return json.loads((Path(directory) / 'panel.json').read_text())


def bits(p):
    return 31 if p < 2**32 else 64


def expand(declared):
    """(family, row, field) for every row of every family, frontier rows included."""
    for family in declared['families']:
        for row in family['rows'] + family.get('frontier', []):
            for field in family['fields']:
                yield family, row, field


def split_of(declared, family, row, field):
    rid = f'{row}@{field}'
    rule = declared['split']
    support = rule['untouched_support']
    if field in ([support] if isinstance(support, str) else support) or rid in rule['untouched_rows']:
        return 'untouched'
    return 'development'


def finish(rec, family, split, generator, label=M36_LABEL):
    rec = dict(rec, generator=generator)
    rec['lineage'] = dict(rec.get('lineage') or {}, family_id=family['lineage'],
                          formulation_id=rec.get('lineage', {}).get('formulation_id') or f'{family["lineage"]}/{rec["id"].split("@")[0]}',
                          split=split, regime=family['regime'], panel=label)
    rec['lineage']['support_id'] = corpus_lineage.support_digest(rec)
    rec['normalized_input_digest'] = corpus_lineage.input_digest(rec)
    return rec


def equations_mod(texts, names, p):
    out = []
    for text in texts:
        terms = {k: c % p for k, c in public.parse_integer_polynomial(text, names).items() if c % p}
        out.append([{'exponents': list(k), 'coefficient': [str(c)]} for k, c in sorted(terms.items())])
    return out


def base_record(rid, p, names, equations):
    return {'schema': 'corpus-instance-v1', 'id': rid,
            'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
            'variables': names, 'order': 'grevlex', 'task': 'T-GB', 'equations': equations}


def chandrasekhar(row, field, p):
    """Chandrasekhar-H n at p: the M34 public problem, re-parameterized as #1163 did for n = 14."""
    m34 = json.loads(public.PANEL.read_text())
    entries = json.loads(public.INPUTS.read_text())
    n = int(row.rsplit('-', 1)[1])
    base = next(q for q in m34['problems'] if q['id'] == 'gen-chandrasekhar-h-13')
    problem = json.loads(json.dumps(base))
    problem.update(id=row, formulation_id=f'chandrasekhar-h/n={n},c=51/50', family_parameters=dict(n=n))
    problem['generator_parameters']['n'] = n
    entry = public.problem_entry(problem, m34, entries)
    return public.reduce_record(problem, entry, field, p)


def qualify(binary, field, row):
    argv = [binary, '--field', field, '--name', row, '--input-only']
    return argv, json.loads(subprocess.check_output(argv, text=True))


def eco14(binary, field, p):
    """#1163's Eco-14: `confirm.eco_equations`, checked against `m33_qualify`'s Eco-13 first."""
    import confirm  # noqa: E402
    _, template = qualify(binary, field, 'eco-13')
    assert template['variables'] == [f'x{i}' for i in range(1, 14)], template['variables']
    theirs = equations_mod(template['generators'], template['variables'], p)
    mine = confirm.eco_equations(13, p)
    assert sorted(map(json.dumps, mine)) == sorted(map(json.dumps, theirs)), 'eco_equations(13) disagrees'
    return [f'x{i}' for i in range(1, 15)], confirm.eco_equations(14, p)


def wide_case(field, row):
    cases = json.loads((ROOT / 'research/wide-corpus/cases.json').read_text())
    return next((c for c in cases if c['field'] == field and c['name'] == row), None)


def record(declared, family, row, field, binary):
    p = int(declared['fields'][field]['characteristic'])
    rid = f'{row}@{field}'
    split = split_of(declared, family, row, field)
    kind = family['generator']
    label = declared.get('lineage_label', M36_LABEL)
    if kind == 'chandrasekhar-h':
        rec = chandrasekhar(row, field, p)
        return finish(rec, family, split, {'call': ['m34_public_corpus.reduce_record', row, field, str(p)]}, label)
    if row == 'eco-14':
        names, equations = eco14(binary, field, p)
        rec = base_record(rid, p, names, equations)
        return finish(rec, family, split, {'call': ['confirm.py', 'eco_equations', '14', str(p)]}, label)
    argv, case = qualify(binary, field, row)
    assert int(case['modulus']) == p, rid
    rec = base_record(rid, p, case['variables'], equations_mod(case['generators'], case['variables'], p))
    if row.startswith('mq-full-') and row.endswith('-s0'):
        # `mq-full-N-s0` is the frozen wide-corpus `mq-random-N` (m33_qualify's own test); hold it to it.
        frozen = wide_case(field, f"mq-random-{row[len('mq-full-'):-len('-s0')]}")
        if frozen is not None:
            same = equations_mod(frozen['generators'], frozen['variables'], p)
            assert same == rec['equations'], f'{rid} is not the frozen wide-corpus row'
    return finish(rec, family, split, {'call': [Path(argv[0]).name, *argv[1:]],
                                       'zeebra_input_digest': case['digest']}, label)


def build(a):
    declared = panel(a.panel_dir)
    out = []
    for family, row, field in expand(declared):
        rec = record(declared, family, row, field, a.qualify)
        out.append(rec)
        print(rec['id'], len(rec['variables']), len(rec['equations']), rec['lineage']['split'], file=sys.stderr)
    ids = [r['id'] for r in out]
    assert len(ids) == len(set(ids)), 'duplicate record ids'
    text = '[\n' + ',\n'.join(json.dumps(r, sort_keys=True) for r in out) + '\n]\n'
    Path(a.out).write_text(text)
    # The catalog is rebuilt, not committed; its digests are, so a rebuild is checkable.
    digests = {'catalog_sha256': hashlib.sha256(text.encode()).hexdigest(),
               'records': {r['id']: r['normalized_input_digest'] for r in out}}
    (Path(a.panel_dir) / 'catalog-digests.json').write_text(json.dumps(digests, indent=1, sort_keys=True) + '\n')


def scoreboard_rows(declared):
    """The scoreboard's rows (no candidates), in `research/m36-scoreboard`'s panel shape. A row at
    a reported field is run and carries `scored: false`; a reader's scores leave it out."""
    reported = declared.get('reported_fields', [])
    rows = []
    for family in declared['families']:
        for row in family['rows']:
            for field in family['fields']:
                p = int(declared['fields'][field]['characteristic'])
                rows.append(dict(id=f'{row}@{field}', regime=family['regime'], lineage=family['lineage'],
                                 bits=bits(p), split=split_of(declared, family, row, field),
                                 **({'scored': False} if field in reported else {})))
    return rows


def rows(a):
    declared = panel(a.panel_dir)
    want = scoreboard_rows(declared)
    if declared.get('rows') != want:
        raise SystemExit('panel.json rows differ from its families; rerun with --write')
    unscored = sum(r.get('scored') is False for r in want)
    print(f'{len(want)} rows: ' + ', '.join(f'{s} {sum(r["split"] == s for r in want)}'
                                            for s in ('development', 'untouched'))
          + (f'; {unscored} reported, not scored' if unscored else ''))


def write_rows(directory=HERE):
    declared = panel(directory)
    declared['rows'] = scoreboard_rows(declared)
    (Path(directory) / 'panel.json').write_text(json.dumps(declared, indent=1, ensure_ascii=False) + '\n')


def catalog_records(path, ids):
    records = {r['id']: r for r in json.loads(Path(path).read_text())}
    chosen = [records[i] for i in ids] if ids else list(records.values())
    touched = [r['id'] for r in chosen if r['lineage']['split'] == 'untouched']
    if touched:
        raise SystemExit(f'refusing untouched rows: {touched}')
    return chosen


def label(record):
    return record['id'].split('@')[1]


def run(argv, timeout):
    start = time.monotonic_ns()
    try:
        done = subprocess.run(argv, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, time.monotonic_ns() - start, 'timeout'
    wall = time.monotonic_ns() - start
    try:
        return json.loads(done.stdout.decode().strip().splitlines()[-1]), wall, None
    except (ValueError, IndexError):
        return None, wall, f'exit {done.returncode}: {done.stderr.decode(errors="replace")[-300:]}'


def append(path, rec):
    with open(path, 'a') as f:
        f.write(json.dumps(rec, sort_keys=True) + '\n')


COUNT_KEYS = ('reducer_rows', 'max_matrix_rows', 'max_matrix_columns', 'coefficient_products',
              'products_on_zero_rows', 'zero_rows', 'interreduction_peak_nonzeros', 'signature_basis_terms',
              'reduced_basis_elements', 'batches')


def counts(a):
    for rec in catalog_records(a.catalog, a.ids):
        out, wall, error = run([a.study, '--catalog', a.catalog, '--field', label(rec), '--name', rec['id'],
                                '--engine', 'sigf4', '--digest-only', '--wall-s', str(CAP_S)], CAP_S + 30)
        stats = (out or {}).get('statistics') or {}
        append(a.out, dict(id=rec['id'], kind='counts', status=(out or {}).get('status', error),
                           call_ns=(out or {}).get('call_ns'), process_wall_ns=wall,
                           basis_m33=(out or {}).get('basis_m33'),
                           **{k: stats.get(k) for k in COUNT_KEYS}))
        print(rec['id'], (out or {}).get('status', error), file=sys.stderr)


def reference(a):
    for rec in catalog_records(a.catalog, a.ids):
        out, wall, error = run([a.matrix, '--catalog', a.catalog, '--id', rec['id'], '--engine', 'adaptive',
                                '--workers', '1', '--wall-s', str(CAP_S)], CAP_S + 30)
        out = out or {}
        append(a.out, dict(id=rec['id'], kind='reference', status=out.get('status', error),
                           basis_sha256=out.get('basis_sha256') if out.get('status') == 'complete' else None,
                           route=out.get('route'), call_ns=out.get('call_ns'),
                           call_peak_rss_bytes=out.get('call_peak_rss_bytes'), process_wall_ns=wall))
        print(rec['id'], out.get('status', error), out.get('route'), file=sys.stderr)


def grobx(a):
    for rec in catalog_records(a.catalog, a.ids):
        request = dict(variables=rec['variables'], modulus=int(rec['field']['characteristic']), order='grevlex',
                       workers=1, mode='raw', digest_only=True, wall_ns=CAP_S * 10**9, rss_bytes=16 << 30,
                       generators=public.generator_texts(rec))
        with tempfile.NamedTemporaryFile('w', suffix='.json') as f:
            json.dump(request, f)
            f.flush()
            out, wall, error = run([a.driver, f.name], CAP_S + 30)
        out = out or {}
        status = error or ('stopped' if out.get('stopped') else 'complete')
        append(a.out, dict(id=rec['id'], kind='grobx', status=status, solve_ns=out.get('solve_ns'),
                           basis_m33=out.get('basis_m33'), process_wall_ns=wall))
        print(rec['id'], status, file=sys.stderr)


def read(paths):
    out = []
    for path in paths:
        opener = gzip.open if str(path).endswith('.gz') else open
        with opener(path, 'rt') as f:
            out += [json.loads(line) for line in f if line.strip()]
    return out


HEADER = [
    '# #1333: counts, band check and reference digests (development rows only)',
    '',
    '**Measured at:** `a99610ad` for `m34_matrix` and `m33_qualify` (release, thin LTO, #1359); '
    '`9dbe9a7c` for `sig_f4_study` (release, fat LTO). The only library change between them is '
    "#1337's opt-in false-zero injection, off unless `SigF4Options::false_zero` is set, so the counts "
    'hold at `a99610ad`. grobx is 0.155.1 (`8005a2a`), the M33 pin, through the normal driver.',
    '',
    '**Across profiles:** Zeebra times are from the thin-LTO release build and counts from the fat one. '
    'Counts do not depend on the profile; the times are a band check, not a ratio.',
    '',
    'One worker, macOS aarch64, three streams at once, 300 s cap. Laptop times decide nothing; they '
    'check that a row completes within 150 s on both sides (README.md). A count on a stopped row is '
    'the count at the stop. Regenerate with `catalog.py table records/*.jsonl.gz`.',
    '',
]


def short(status):
    """A status for a table cell: the live-entry stop by name, a panic by its message, one line."""
    if 'live entries were needed' in status:
        return 'stopped: live-entry budget (512 MB)'
    if 'panicked' in status:
        return 'not run: ' + status.strip().splitlines()[-2].strip()
    return status.splitlines()[0]


def table(a):
    declared = panel(a.panel_dir)
    by = {}
    for r in read(a.records):
        by.setdefault(r['id'], {})[r['kind']] = r
    lines = list(HEADER)
    for family in declared['families']:
        if 'frontier' not in family:
            continue
        lines += ['', f'### {family["regime"]}: {family["lineage"]}', '',
                  '| Row | Status | Reducer rows | Largest matrix | Products (G) | On zero rows | Peak nonzeros '
                  '| Zeebra exact (s) | grobx (s) |', '|---|---|--:|---|--:|--:|--:|--:|--:|']
        for row in family['rows'] + family['frontier']:
            for field in family['fields']:
                rid = f'{row}@{field}'
                if split_of(declared, family, row, field) == 'untouched':
                    continue
                c, ref, g = (by.get(rid, {}).get(k) or {} for k in ('counts', 'reference', 'grobx'))
                if c.get('status'):
                    c = dict(c, status=short(c['status']))
                chosen = '' if row in family['rows'] else ' (frontier)'
                def s(ns):
                    return f'{ns / 1e9:.2f}' if ns else '—'
                prod = c.get('coefficient_products')
                zero = c.get('products_on_zero_rows')
                lines.append(
                    f'| `{rid}`{chosen} | {c.get("status", "—")} | {c.get("reducer_rows") or "—"} '
                    f'| {c.get("max_matrix_rows") or "—"} × {c.get("max_matrix_columns") or "—"} '
                    f'| {prod / 1e9:.2f} | {zero / prod:.0%} | {c.get("interreduction_peak_nonzeros") or "—"} '
                    if prod else
                    f'| `{rid}`{chosen} | {c.get("status", "—")} | — | — | — | — | — ')
                lines[-1] += (f'| {s(ref.get("call_ns")) if ref.get("status") == "complete" else ref.get("status", "—")} '
                              f'| {s(g.get("solve_ns")) if g.get("status") == "complete" else g.get("status", "—")} |')
    lines += ['', '### Exact reference digests (development rows)', '',
              '| Row | Scored | Status | Route | Zeebra exact (s) | `reduced-basis-v1` |', '|---|---|---|---|--:|---|']
    for family, row, field in expand(declared):
        if split_of(declared, family, row, field) == 'untouched':
            continue
        rid = f'{row}@{field}'
        ref = by.get(rid, {}).get('reference') or {}
        status, route = ref.get('status', '—'), ref.get('route') or '—'
        if 'TooManyLiveBytes' in route:
            route = 'shipping fallback: live-entry budget (512 MB)'
        seconds = f'{ref["call_ns"] / 1e9:.2f}' if ref.get('status') == 'complete' else '—'
        lines.append(f'| `{rid}` | {"yes" if row in family["rows"] else "frontier"} | {status} '
                     f'| {route} | {seconds} | `{ref.get("basis_sha256") or "—"}` |')
    print('\n'.join(lines).lstrip('\n'))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--panel-dir', type=Path, default=HERE,
                   help='the directory holding panel.json and catalog-digests.json (default: M36\'s)')
    sub = p.add_subparsers(dest='cmd', required=True)
    b = sub.add_parser('build')
    b.add_argument('--qualify', required=True)
    b.add_argument('--out', required=True)
    r = sub.add_parser('rows')
    r.add_argument('--write', action='store_true')
    for name, flag in (('counts', '--study'), ('reference', '--matrix'), ('grobx', '--driver')):
        c = sub.add_parser(name)
        c.add_argument('--catalog', required=True)
        c.add_argument(flag, required=True)
        c.add_argument('--out', required=True)
        c.add_argument('--ids', type=lambda s: s.split(','))
    t = sub.add_parser('table')
    t.add_argument('records', nargs='+')
    a = p.parse_args()
    if a.cmd == 'rows' and a.write:
        write_rows(a.panel_dir)
    {'build': build, 'rows': rows, 'counts': counts, 'reference': reference, 'grobx': grobx,
     'table': table}[a.cmd](a)


if __name__ == '__main__':
    main()
