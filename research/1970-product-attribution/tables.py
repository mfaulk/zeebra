#!/usr/bin/env python3
"""M48 P, the attribution (#1970): records and tables of the jobs `plan.py` declares.

    tables.py extract JOB_DIR... --out records.jsonl.gz   # replies, msolve TIMINGS, perf profiles
    tables.py tables records.jsonl.gz > tables.md

`extract` keeps, per attempt, the harness's metadata (status, contamination, wall, perf cycles),
the parts of Z0's reply the note reads, msolve's `TIMINGS` block from the work directory
`comparand_arm` kept, and for a `perf record` attempt the flat profile (`perf report --sort
dso,sym`) with each symbol's samples and its class (`CLASSES`). Products come from the count arms
(`count-stop`, `count-sig`) and, by round, from #2458's records, whose matrices the staged replies
are checked against.
"""
import argparse
import collections
import gzip
import json
import pathlib
import re
import statistics
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = pathlib.Path('/buildcache/bench-jobs/work-1970')
M46F = ROOT / 'research/2458-msolve-f4-products/records'
ROWS = {'m31/mq-dense-20-s20': 'mq-dense-20-s20@m31', 'gf31/mq-dense-20-s20': 'mq-dense-20-s20@gf31',
        'babybear/bilinear-4x12-s1': 'bilinear-4x12-s1@babybear'}
LABEL = {'m31/mq-dense-20-s20': 'planted MQ-20, 2³¹ − 1', 'gf31/mq-dense-20-s20': 'planted MQ-20, GF(31)',
         'babybear/bilinear-4x12-s1': 'bilinear 4×12, BabyBear'}
REPLY = ('status', 'route', 'engine', 'team', 'coprime_stop', 'call_ns', 'call_cpu_ns', 'basis_sha256',
         'basis_elements', 'stages', 'remainder_stages', 'rules', 'error')
COUNTERS = ('coefficient_products', 'coprime_stop', 'coprime_stop_products', 'coprime_stop_checks',
            'products_on_zero_rows', 'elimination_ns', 'elimination_setup_ns', 'elimination_settle_ns',
            'symbolic_ns', 'bookkeeping_ns', 'interreduction_ns', 'interreduction_products', 'total_ns',
            'claim_phase_a_ns', 'claim_cascade_ns', 'band_rows', 'lane_batches', 'batches')
BATCH = ('degree', 'rows', 'columns', 'reducer_rows', 'matrix_entries', 'zero_rows', 'selected',
         'bookkeeping_ns', 'symbolic_ns', 'elimination_ns', 'wall_ns')
TIMINGS = re.compile(r'^(overall\(elapsed\)|overall\(cpu\)|select|symbolic prep\.|update|convert|linear algebra|'
                     r'reduce gb)\s+([0-9.]+) sec')

# Symbol classes, first match wins. Zeebra's names are its crate paths; msolve's are its C functions
# (`src/neogb/`). `kernel` is the elimination's inner loops: a pivot row applied to a row.
CLASSES = [
    ('spin', r'gomp_(team_)?barrier|gomp_(simple_)?barrier|do_spin|do_wait|gomp_sem_wait|futex|'
             r'team_idle|::park|spin_loop|crossbeam.*Backoff|rayon_core::sleep|rayon_core::registry::WorkerThread::wait'),
    ('kernel', r'linalg::lane|::lane::|lane31|lane64|axpy|subtract_(field|shared)|reduce_(field|pivots)|reduce_dense_row|reduce_row|eliminat|sparse_reduce|'
               r'dense_row_by|_by_known_pivots|_by_dense_new_pivots|_by_all_pivots|echelon|band|'
               r'normalize_.*row|make_.*monic|copy_sparse_to_dense|add_dense|probabilistic_sparse|'
               r'exact_sparse|interreduce_matrix|modular_.*_reduce|reduction_kernel'),
    ('symbolic', r'symbolic|insert_in_hash|insert_multiplied|multiplied_poly|find_multiplied|hash_table|'
                 r'monomial|exponent|divisor|divides|div_mask|divmask|lcm|term_table|::table::'),
    ('sort', r'sort|qsort|cmp_|compare|::cmp|partial_cmp|merge'),
    ('alloc', r'malloc|free|realloc|calloc|memcpy|memmove|memset|__memcpy|__memmove|__memset|'
              r'alloc::|RawVec|dealloc|_int_free|_int_malloc|mmap|munmap|brk'),
    ('pairs', r'pair|criteri|syzyg|rewrite|koszul|update_basis|update_lm|select_spairs|gebauer|signature'),
    ('convert', r'convert|to_basis|extract|interreduc'),
]
CLASS_RE = [(name, re.compile(pattern, re.I)) for name, pattern in CLASSES]


def classify(dso, sym):
    for name, rx in CLASS_RE:
        if rx.search(sym):
            return name
    return 'other'


def journal(job_dir):
    """(cell, exit metadata, stdout text, verdict status) per attempt, in journal order."""
    verdicts, exits = {}, []
    tries = collections.Counter()
    for text in (job_dir / 'journal' / 'journal.jsonl').read_text().splitlines():
        line = json.loads(text)
        if line.get('kind') == 'verdict':
            verdicts[line['details']['attempt_id']] = line['status']
        elif line.get('kind') == 'exit':
            index = int(line['index'])
            attempt = f'{job_dir.name}:{index}:{tries[index]}'
            tries[index] += 1
            blob = job_dir / 'journal' / 'blobs' / f"{line['stdout']}.gz"
            out = gzip.open(blob).read().decode(errors='replace') if blob.exists() else ''
            exits.append((attempt, line['cell'], line['metadata'], out))
    for attempt, cell, meta, out in exits:
        yield attempt, cell, meta, out, verdicts.get(attempt)


def last_json(text):
    for line in reversed(text.strip().splitlines()):
        try:
            return json.loads(line)
        except ValueError:
            continue
    return {}


def zeebra_fields(reply):
    out = {k: reply.get(k) for k in REPLY}
    counters = reply.get('counters') or {}
    out['counters'] = {k: counters.get(k) for k in COUNTERS if k in counters}
    batches = (reply.get('signature_attempt') or {}).get('batches') or reply.get('signature_batches') or []
    out['batches'] = [{k: b.get(k) for k in BATCH} for b in batches]
    return out


def msolve_timings(path):
    out = {}
    if path.exists():
        for line in path.read_text(errors='replace').splitlines():
            m = TIMINGS.match(line.strip())
            if m:
                out[m.group(1)] = float(m.group(2))
    return out


def profile(path):
    """Flat profile of one perf.data: total cycles and (dso, symbol, samples, share, class) rows."""
    if not path.exists():
        return None
    text = subprocess.run(['perf', 'report', '-i', str(path), '--stdio', '--no-children', '--sort', 'dso,sym',
                           '-F', 'overhead,sample,dso,sym', '--percent-limit', '0.01', '--header'],
                          capture_output=True, text=True).stdout
    total = samples = None
    rows = []
    for line in text.splitlines():
        m = re.search(r'# Event count \(approx\.\): (\d+)', line)
        if m:
            total = int(m.group(1))
        m = re.search(r'# Samples: (\d+)([KM]?)', line)
        if m and samples is None:
            samples = int(m.group(1)) * {'': 1, 'K': 1000, 'M': 1000000}[m.group(2)]
        m = re.match(r'\s+([0-9.]+)%\s+(\d+)\s+(\S+)\s+\[\.\]\s+(.*)$', line)
        if m:
            share, n, dso, sym = float(m.group(1)), int(m.group(2)), m.group(3), m.group(4).strip()
            rows.append(dict(dso=dso, sym=sym[:200], samples=n, share=share, cls=classify(dso, sym)))
    return dict(cycles=total, samples=samples, symbols=rows)


def extract(job_dirs, out):
    with gzip.open(out, 'wt') as f:
        for job_dir in job_dirs:
            manifest = json.loads((job_dir / 'manifest.json').read_text())
            label = manifest['context']['job'].removeprefix('m48-p-attribution-')
            for attempt, cell, meta, text, verdict in journal(job_dir):
                contamination = meta.get('contamination') or {}
                cv = contamination.get('verdict') or {}
                perf = meta.get('perf') or {}
                r = dict(job=job_dir.name, label=label, attempt=attempt, arm=cell['arm'], instance=cell['instance'],
                         workers=cell['workers'], rep=cell['rep'], status=verdict,
                         flagged=bool(cv.get('contaminated')), reasons=cv.get('reasons') or [],
                         process_wall_ns=meta.get('process_wall_ns'), cycles=perf.get('cycles'),
                         task_clock_ms=perf.get('task_clock_ms'), khz=perf.get('effective_khz'),
                         peak=meta.get('solver_peak_rss_bytes'))
                slug = cell['instance'].replace('/', '__')
                if cell['arm'] == 'msolve-f4':
                    reply = last_json(text)
                    r['reply'] = {k: reply.get(k) for k in ('outcome', 'wall_ns', 'basis_sha256', 'digest',
                                                            'solve_ns', 'limit') if k in reply}
                    r['reply']['keys'] = sorted(reply)
                    kept = WORK / 'kept/clock/msolve-f4' / f"{slug}-{cell['workers']}-{cell['rep']}"
                    r['timings'] = msolve_timings(kept / 'comparand.log')
                elif cell['arm'].startswith('prof-'):
                    r['profile'] = profile(WORK / 'profile' / cell['arm'] / f"{slug}-{cell['workers']}.perf.data")
                    if cell['arm'] == 'prof-msolve-f4':
                        r['timings'] = msolve_timings_from_text(text)
                    else:
                        r['reply'] = zeebra_fields(last_json(text))
                else:
                    r['reply'] = zeebra_fields(last_json(text))
                f.write(json.dumps(r, sort_keys=True) + '\n')


def msolve_timings_from_text(text):
    out = {}
    for line in text.splitlines():
        m = TIMINGS.match(line.strip())
        if m:
            out[m.group(1)] = float(m.group(2))
    return out


def m46f(instance):
    """#2458's counts: Zeebra's shipped products by degree (stop on for planted rows), msolve's
    F4 total, and the batches whose matrices the staged replies are compared with."""
    d = json.loads((M46F / f'{ROWS[instance]}.json').read_text())
    z = d.get('zeebra_coprime_stop') or d['zeebra']
    m = d['msolve_f4']
    calls = m['rounds'] + ([m['input_echelon']] if m['input_echelon'] else [])
    return dict(batches=z['batches'], zeebra=sum(b['coefficient_products'] for b in z['batches']),
                msolve=sum(c['forward_products'] + c['newpiv_products'] for c in calls),
                msolve_dense=sum(c['dense_products'] for c in calls))


def med(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def fmt(x, digits=2):
    return '–' if x is None else f'{x:.{digits}f}'


def clean(records):
    return [r for r in records if r['status'] == 'ok' and not r['flagged']]


def zeebra_ok(r):
    return (r.get('reply') or {}).get('status') == 'complete'


def stage_split(r):
    """Z0's staged call in seconds: the named stages and the passes, in msolve's six terms."""
    rep = r['reply']
    s, q = rep.get('stages') or {}, rep.get('remainder_stages') or {}
    ns = lambda d, k: (d.get(k) or 0) / 1e9  # noqa: E731
    setup, settle = ns(q, 'elimination_setup_ns'), ns(q, 'elimination_settle_ns')
    passes = ns(s, 'elimination_ns') - setup - settle
    out = dict(select=ns(q, 'selection_ns'), symbolic=ns(s, 'symbolic_ns'),
               update=ns(q, 'pairs_ns') + ns(q, 'criteria_ns') + ns(q, 'update_ns'),
               convert=setup + settle + ns(q, 'extraction_ns'), passes=passes,
               interreduction=ns(s, 'interreduction_ns'), other=ns(q, 'other_ns'), call=rep['call_ns'] / 1e9)
    out['outside'] = out['call'] - sum(v for k, v in out.items() if k != 'call')
    return out


MS_TERMS = [('select', 'select'), ('symbolic', 'symbolic prep.'), ('update', 'update'), ('convert', 'convert'),
            ('passes', 'linear algebra'), ('interreduction', 'reduce gb')]


def tables(path):
    records = [json.loads(line) for line in gzip.open(path, 'rt')]
    ok = clean(records)
    cells = collections.defaultdict(list)
    for r in ok:
        cells[(r['arm'], r['instance'], r['workers'])].append(r)
    print('# M48 P, the attribution: tables (#1970)\n')
    print('Generated by `tables.py tables` from `records.jsonl.gz`; the note is '
          '[`docs/research/1970-product-attribution.md`](../../docs/research/1970-product-attribution.md). '
          'Z0 is `v0.12.0` (`8c8b6836`) with no flag; msolve is 0.12.0 `--signature-f4 0`. A cell is the '
          'median over the attempts that completed unflagged.\n')
    print('## 0. Ledger\n\n| Job | Id | Attempts | ok and unflagged | Flagged | Child wall (s) |\n|---|---|--:|--:|--:|--:|')
    by_job = collections.defaultdict(list)
    for r in records:
        by_job[(r['label'], r['job'])].append(r)
    for (label, job), rs in by_job.items():
        wall = sum(r['process_wall_ns'] or 0 for r in rs) / 1e9
        print(f"| `{label}` | `{job}` | {len(rs)} | {sum(r in ok for r in rs)} | "
              f"{sum(bool(r['flagged']) for r in rs)} | {wall:.0f} |")
    not_ok = [r for r in records if r not in ok or (r['arm'].startswith('z0') and not zeebra_ok(r))]
    if not_ok:
        print('\nNot used: ' + '; '.join(
            f"`{r['attempt']}` {r['arm']} {r['instance']} w{r['workers']}: {r['status']}"
            f"{' flagged ' + ','.join(r['reasons']) if r['flagged'] else ''}"
            f"{' ' + str((r.get('reply') or {}).get('error'))[:60] if (r.get('reply') or {}).get('error') else ''}"
            for r in not_ok) + '.')

    print('\n## 1. The call\n\nZ0 is `call_ns` of the unstaged arm; msolve is its own `overall(elapsed)`. '
          'The ratio pairs the two arms\' attempts of one repetition.\n')
    print('| Row | Workers | Z0 (s) | range | msolve F4 (s) | range | Z0 ÷ msolve | staged ÷ unstaged | Z0 digest |\n'
          '|---|--:|--:|---|--:|---|--:|--:|---|')
    for inst in ROWS:
        for w in (1, 8, 32):
            z = [r for r in cells[('z0', inst, w)] if zeebra_ok(r)]
            s = [r for r in cells[('z0-stages', inst, w)] if zeebra_ok(r)]
            m = cells[('msolve-f4', inst, w)]
            if not z:
                continue
            zt = sorted(r['reply']['call_ns'] / 1e9 for r in z)
            mt = sorted(r['timings'].get('overall(elapsed)') for r in m if r['timings'].get('overall(elapsed)'))
            zrep = {r['rep']: r['reply']['call_ns'] / 1e9 for r in z}
            mrep = {r['rep']: r['timings'].get('overall(elapsed)') for r in m}
            pairs = [zrep[k] / mrep[k] for k in zrep if mrep.get(k)]
            st = med([r['reply']['call_ns'] / 1e9 for r in s])
            digests = {r['reply']['basis_sha256'] for r in z + s}
            dg = f"`{next(iter(digests))[:12]}`" if len(digests) == 1 else f'**{len(digests)} digests**'
            print(f"| {LABEL[inst]} | {w} | {fmt(med(zt))} | {fmt(zt[0])}–{fmt(zt[-1])} | {fmt(med(mt))} | "
                  f"{fmt(mt[0]) if mt else '–'}–{fmt(mt[-1]) if mt else '–'} | {fmt(med(pairs), 3)} | "
                  f"{fmt(st / med(zt) if st else None, 3)} | {dg} |")

    print('\n## 2. The call by stage, beside msolve\'s TIMINGS\n\nZ0\'s staged arm (`--stages`), in msolve\'s '
          'six terms: *select* is `selection_ns`; *symbolic* `symbolic_ns`; *update* the pair loop, criteria '
          'and update (`pairs_ns`, `criteria_ns`, `update_ns`); *convert* the elimination\'s setup and settle '
          'and the extraction; *passes* `elimination_ns` less setup and settle; *reduce gb* the final '
          'interreduction. *Outside* is the staged call less every named term (dispatch, `other_ns`, the '
          'stage clocks themselves). Seconds, medians; Z0 then msolve.\n')
    print('| Row | Workers | select | symbolic | update | convert | passes ÷ linear algebra | reduce gb | outside | '
          'call |\n|---|--:|---|---|---|---|---|---|---|---|')
    for inst in ROWS:
        for w in (1, 8, 32):
            s = [stage_split(r) for r in cells[('z0-stages', inst, w)] if zeebra_ok(r)]
            m = cells[('msolve-f4', inst, w)]
            if not s:
                continue
            row = []
            for k, mk in MS_TERMS:
                row.append(f"{fmt(med([x[k] for x in s]))} / {fmt(med([r['timings'].get(mk) for r in m]))}")
            row.append(fmt(med([x['outside'] + x['other'] for x in s])))
            row.append(f"{fmt(med([x['call'] for x in s]))} / {fmt(med([r['timings'].get('overall(elapsed)') for r in m]))}")
            print(f"| {LABEL[inst]} | {w} | " + ' | '.join(row) + ' |')

    print('\n## 3. Per product\n\nProducts are #2458\'s counts (convention of #2257): Zeebra\'s shipped route '
          '(the coprime stop on the planted rows), msolve\'s F4 forward and new-pivot products. Zeebra\'s '
          'products are the one-worker count; on bilinear above one worker the ranked cascade makes them '
          'depend on the schedule (#2518), so its figures there are per one-worker product. *Wall* is the '
          'passes\' (Zeebra) or linear algebra\'s (msolve) wall over the products; *core* multiplies by the '
          'workers. *Cycles* and *core ns* from the profile are the `kernel` class\'s user cycles over the '
          'products (§5).\n')
    print('| Row | Workers | Zeebra products | msolve products | Zeebra wall ns/product | msolve | ratio | '
          'Zeebra core ns/product | msolve | Zeebra kernel cycles/product | msolve | ratio |\n'
          '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
    for inst in ROWS:
        counts = m46f(inst)
        for w in (1, 8, 32):
            s = [stage_split(r) for r in cells[('z0-stages', inst, w)] if zeebra_ok(r)]
            m = cells[('msolve-f4', inst, w)]
            if not s:
                continue
            zp, mp = med([x['passes'] for x in s]), med([r['timings'].get('linear algebra') for r in m])
            zn, mn = zp * 1e9 / counts['zeebra'], (mp or 0) * 1e9 / counts['msolve']
            zc, mc = kernel_cycles(cells, 'prof-z0', inst, w), kernel_cycles(cells, 'prof-msolve-f4', inst, w)
            zcp = zc / counts['zeebra'] if zc else None
            mcp = mc / counts['msolve'] if mc else None
            print(f"| {LABEL[inst]} | {w} | {counts['zeebra'] / 1e9:.1f} × 10⁹ | {counts['msolve'] / 1e9:.1f} × 10⁹ | "
                  f"{zn:.3f} | {mn:.3f} | {fmt(zn / mn if mn else None)} | {zn * w:.3f} | {mn * w:.3f} | "
                  f"{fmt(zcp)} | {fmt(mcp)} | {fmt(zcp / mcp if zcp and mcp else None)} |")

    print('\n## 4. Zeebra by degree\n\nThe staged arm\'s `signature_attempt.batches`, medians: a batch\'s wall, its '
          'elimination clock (setup, passes and settle), symbolic and bookkeeping clocks, and the share of the '
          'wall that is not elimination. Products by degree are #2458\'s; the matrix is checked against its '
          'record (rows, columns, reducer rows, entries, zero rows) and a mismatch is marked.\n')
    for inst in ROWS:
        counts = m46f(inst)
        by_degree = by_deg(counts['batches'])
        for w in (1, 8, 32):
            s = [r for r in cells[('z0-stages', inst, w)] if zeebra_ok(r)]
            if not s:
                continue
            print(f"\n**{LABEL[inst]}, {w} worker{'s' if w > 1 else ''}**\n\n| Degree | Matrix | match | products | "
                  "wall (s) | elimination (s) | symbolic (s) | bookkeeping (s) | not elimination | "
                  "elimination ns/product |\n|--:|---|---|--:|--:|--:|--:|--:|--:|--:|")
            degrees = sorted({b['degree'] for r in s for b in r['reply']['batches']})
            for d in degrees:
                bs = [by_deg(r['reply']['batches'])[d] for r in s if d in by_deg(r['reply']['batches'])]
                ref = by_degree.get(d)
                keys = ('rows', 'columns', 'reducer_rows', 'matrix_entries', 'zero_rows')
                match = ref is not None and all(all(b[k] == ref[k] for k in keys) for b in bs)
                wall, elim = med([b['wall_ns'] for b in bs]) / 1e9, med([b['elimination_ns'] for b in bs]) / 1e9
                sym, book = med([b['symbolic_ns'] for b in bs]) / 1e9, med([b['bookkeeping_ns'] for b in bs]) / 1e9
                prod = ref['coefficient_products'] if ref else None
                if wall < 0.005 and not prod:
                    continue
                print(f"| {d} | {bs[0]['rows']} × {bs[0]['columns']} | {'yes' if match else '**no**'} | "
                      f"{prod / 1e9 if prod else 0:.2f} × 10⁹ | {wall:.3f} | {elim:.3f} | {sym:.3f} | {book:.3f} | "
                      f"{100 * (1 - elim / wall) if wall else 0:.1f}% | "
                      f"{fmt(elim * 1e9 / prod if prod else None, 3)} |")

    print('\n## 5. Profiles\n\nOne `perf record -e cycles:u -F 1999` a cell, flat. A symbol\'s class is `CLASSES` in '
          '`tables.py`, first match. Share of the profile\'s user cycles, then the profile\'s total user cycles.\n')
    names = [c for c, _ in CLASSES] + ['other']
    print('| Row | Workers | Engine | ' + ' | '.join(names) + ' | cycles (10⁹) |\n|---|--:|---|'
          + '--:|' * (len(names) + 1))
    for inst in ROWS:
        for w in (1, 8, 32):
            for arm, eng in (('prof-z0', 'Z0'), ('prof-msolve-f4', 'msolve')):
                p = profile_of(cells, arm, inst, w)
                if not p:
                    continue
                share = class_shares(p)
                print(f"| {LABEL[inst]} | {w} | {eng} | " + ' | '.join(f"{share.get(n, 0):.1f}%" for n in names)
                      + f" | {p['cycles'] / 1e9:.1f} |")
    print('\n### Leading symbols\n\nThe ten largest symbols of the 8-worker profiles.\n')
    for inst in ROWS:
        for arm, eng in (('prof-z0', 'Z0'), ('prof-msolve-f4', 'msolve')):
            p = profile_of(cells, arm, inst, 8)
            if not p:
                continue
            print(f"\n**{LABEL[inst]}, {eng}**\n\n| Share | Class | DSO | Symbol |\n|--:|---|---|---|")
            for s in sorted(p['symbols'], key=lambda s: -s['share'])[:10]:
                sym = s['sym'].replace('|', '\\|')
                print(f"| {s['share']:.2f}% | {s['cls']} | {s['dso']} | `{sym[:110]}` |")


def by_deg(batches):
    """Batches summed by degree: a degree may hold an empty batch beside its matrix."""
    out = {}
    for b in batches:
        slot = out.setdefault(b['degree'], {})
        for k, v in b.items():
            if k == 'degree':
                slot[k] = v
            elif isinstance(v, (int, float)) and not isinstance(v, bool):
                slot[k] = slot.get(k, 0) + v
            else:
                slot.setdefault(k, v)
    return out


def profile_of(cells, arm, inst, w):
    rs = cells.get((arm, inst, w)) or []
    return rs[0]['profile'] if rs and rs[0].get('profile') and rs[0]['profile'].get('cycles') else None


def class_shares(p):
    total = sum(s['share'] for s in p['symbols']) or 1
    out = collections.Counter()
    for s in p['symbols']:
        out[s['cls']] += s['share']
    # the shares are of all samples; symbols under the percent limit are counted as other
    out['other'] += max(0.0, 100.0 - total)
    return out


def kernel_cycles(cells, arm, inst, w):
    p = profile_of(cells, arm, inst, w)
    return p['cycles'] * class_shares(p)['kernel'] / 100 if p else None


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = p.add_subparsers(dest='cmd', required=True)
    e = sub.add_parser('extract')
    e.add_argument('job_dirs', nargs='+', type=pathlib.Path)
    e.add_argument('--out', type=pathlib.Path, required=True)
    t = sub.add_parser('tables')
    t.add_argument('records', type=pathlib.Path)
    a = p.parse_args()
    if a.cmd == 'extract':
        extract(a.job_dirs, a.out)
    else:
        tables(a.records)
