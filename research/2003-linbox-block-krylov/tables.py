#!/usr/bin/env python3
"""#2003, laptop stage: the tables of `records.jsonl.gz`, and the D = 16,807 estimate.

    tables.py tables records.jsonl.gz     # writes tables.md on stdout
    tables.py --self-test

Every figure in `tables.md` is computed here from the records, except the quoted ones in QUOTED,
each of which names the note it is quoted from. A cell is the median of its repetitions with the
minimum and maximum in brackets.

Exit 0: written; a record whose check failed is listed under "Failed checks" and is evidence, not
an error of this script. 2: the records could not be read.
"""
import gzip
import json
import math
import statistics
import sys

# Figures of other notes, quoted and not re-measured. All are the bench host's (Threadripper PRO
# 5975WX), pinned, on `pt-poseidon2-rf2-rp3-s0@goldilocks` unless the key says otherwise.
QUOTED = dict(
    d=16807,
    cells=27_059_270,            # the operator's stored cells; 1964-block-wiedemann.md §3
    products=33_613,             # 2D - 1 transpose products; the same
    one_member=dict(conversion=2090.8, sequence=1545.4, certificate=542.3),
    # ^ the held-out seed s1, one member, `49757a2a`; 1964-block-wiedemann.md §2 (m42-s-adoption.md §1)
    team32=dict(conversion=196.75, sequence=127.17, certificate=66.58),
    # ^ 32 workers, `9b61b171`; 1964-block-wiedemann.md §2 (research/1845-v-adoption/tables.md §1)
    reconstruction=0.9,          # m43-v-adoption.md §2.1, as 1964-block-wiedemann.md §2 quotes it
    model32=(120.9, 123.0),      # #1964's modelled block conversion at 32 workers, §5
    zeebra_generator={4: (2.57, 1.31), 8: (4.83, 4.08)},
    # ^ #1964's laptop generator at D = 16,807, one thread: (quadratic, divided) seconds, §4
)


def load(path):
    opener = gzip.open if str(path).endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def middle(values):
    return statistics.median(values)


def digits(x):
    """Three significant figures, without an exponent."""
    if x == 0:
        return '0'
    places = max(0, 2 - int(math.floor(math.log10(abs(x)))))
    return f'{x:,.{places}f}'


def cell(values, scale=1.0):
    """`median [min–max]` of a cell's repetitions; a dash for none."""
    values = [v * scale for v in values if v is not None]
    if not values:
        return '–'
    if len(values) == 1 or min(values) == max(values):
        return digits(middle(values))
    return f'{digits(middle(values))} [{digits(min(values))}–{digits(max(values))}]'


def table(header, rows, right=()):
    out = ['| ' + ' | '.join(header) + ' |',
           '|' + '|'.join('--:' if i in right else '---' for i in range(len(header))) + '|']
    out += ['| ' + ' | '.join(str(c) for c in row) + ' |' for row in rows]
    return out


def of(records, kind, **where):
    return [r for r in records if r['kind'] == kind
            and all(r.get(k) == v for k, v in where.items())]


def rows_of(records):
    return [r['row'] for r in of(records, 'export')]


def short(row):
    return f'`{row}`'


def attempts(records, row, arm):
    return [r for r in of(records, 'attempt', row=row, arm=arm) if r.get('reply')]


def linbox_results(attempt, method=None, rule=None):
    """The entries of a block attempt's only width: generator results, or a rule's sequence."""
    out = []
    for block in attempt['reply']['blocks']:
        for result in block['results']:
            if result.get('method') == method and (rule is None or result['length_rule'] == rule):
                out.append(result)
    return out


def section_header(records):
    head = of(records, 'header')[0]
    driver = head['driver']
    loads = [r['load1'] for r in records if 'load1' in r]
    return [
        '# #2003, laptop stage: tables', '',
        f"Written by `tables.py tables records.jsonl.gz`. Zeebra `{head['commit']}`; "
        f"LinBox {driver['linbox']}, Givaro {driver['givaro']}, FFLAS-FFPACK "
        f"{driver['fflas_ffpack']} (OpenMP in the build: "
        f"{'yes' if driver['fflas_ffpack_openmp'] else 'no'}); {driver['compiler_version']}, "
        f"`{driver['flags'].split(' -I')[0]}`; {head['rustc']}; {head['uname']}.", '',
        f"**Development figures, unpinned, laptop.** One-minute load before a cell: "
        f"{min(loads):.1f}–{max(loads):.1f}. A cell is the median of {head['repetitions']} fresh "
        'processes with the minimum and maximum in brackets; LinBox is one thread everywhere.', '']


def section_exports(records):
    rows = []
    for r in of(records, 'export'):
        one = r['runs'][0]['reply']
        d = one['dimension']
        rows.append([short(r['row']), f'{d:,}', one['modulus'], one['variables'],
                     f"{one['entries']:,}", f"{100 * one['entries'] / d / d:.2f}%",
                     f"{one['operator_bytes']:,}", f"`{one['operator_sha256']}`",
                     f"`{r['runs'][0]['reference_sha256']}`",
                     'yes' if r['checks']['same_operator_bytes']
                     and r['checks']['same_reference_bytes'] else '**no**',
                     {True: 'yes', False: '**no**', None: 'no pin'}[
                         r['checks'].get('frozen_digest_is_the_pin')],
                     'agrees' if r['checks']['conversion_agrees'] else '**differs**'])
    return ['## 1. The exports', '',
            'The digests are SHA-256 of the files. "Same bytes" is the operator and the reference '
            "written at one worker and at eight; \"pin\" is the frozen record's digest against "
            "#1963's `bases.json`; \"conversion\" is `fglm_to_lex`'s own last-variable polynomial "
            "against the reference's minimal polynomial.", '',
            *table(['Row', 'D', 'p', 'Variables', 'Entries', 'Density', 'Operator bytes',
                    'Operator SHA-256', 'Reference SHA-256', 'Same bytes', 'Pin', 'Conversion'],
                   rows, right=(1, 3, 4, 5, 6)), '']


def section_fields(records):
    rows = []
    for r in of(records, 'apply'):
        reply = r['reply']
        rows.append([short(r['row']), f"`{reply['field']}`",
                     'exact' if r['exact'] else '**wrong**',
                     digits(reply['apply_s'] * 1e6), digits(reply['apply_stored_transpose_s'] * 1e6),
                     digits(reply['apply_s'] * 1e9 / reply['entries']),
                     digits(reply['convert_s'])])
    smoke = of(records, 'smoke')
    lines = ['## 2. Which Givaro field LinBox is exact in, and what a product costs in each', '',
             'One process a cell, the mean of 50 products, against the reference\'s `T x` and '
             '`Tᵗ x`.', '',
             *table(['Row', 'Field', 'Products', 'T x (µs)', 'Tᵗ x (µs)', 'ns an entry',
                     'CSR conversion (s)'], rows, right=(3, 4, 5, 6)), '']
    if smoke:
        lines += [f"`smoke.py` (a matrix with a known minimal polynomial at D = 60, every value "
                  f"from Python's integers) exited {smoke[0]['exit']}:", '', '```text',
                  *smoke[0]['lines'], '```', '']
    return lines


def verification_row(records, row):
    scalar = attempts(records, row, 'linbox-scalar')
    blocks = [a for arm in ('linbox-w1', 'linbox-w2', 'linbox-w4', 'linbox-w8')
              for a in attempts(records, row, arm)]
    generators = [g for a in blocks for g in linbox_results(a, 'massey-rec')
                  + linbox_results(a, 'coppersmith')]
    terms = sum(b['terms_compared'] for a in blocks for b in a['reply']['blocks'])
    d = scalar[0]['d'] if scalar else None
    good = [g for g in generators if g['ran'] and g['determinant_degree'] == d
            and g['determinant_is_zeebra_minpoly'] and g['annihilates_recorded']]
    def flags(name, group):
        return f"{sum(1 for a in group if a['reply'].get(name) is True)} of {len(group)}"
    return [short(row), flags('forward_product_matches', scalar + blocks),
            flags('transpose_product_matches', scalar + blocks),
            flags('scalar_sequence_matches', scalar),
            f"{sum(1 for a in blocks for b in a['reply']['blocks'] if b['sequence_matches'])} of "
            f"{len(blocks)} ({terms:,} terms)",
            flags('scalar_minpoly_is_zeebra_minpoly', scalar),
            f"{sum(1 for a in scalar for x in a['reply']['independent_minpoly_degree'] if x == d)} "
            f"of {sum(len(a['reply']['independent_minpoly_degree']) for a in scalar)}",
            f'{len(good)} of {len(generators)}']


def section_verification(records):
    planted = []
    for r in of(records, 'planted'):
        for result in r['linbox']['results']:
            planted.append([r['field'], r['width'], r['dimension'], f"`{r['linbox_field']}`",
                            result['method'], result.get('terms_read', '–'),
                            'yes' if result['ran'] and result['degree_sum'] == r['dimension'] else '**no**',
                            'yes' if result.get('degrees_are_zeebra_degrees') else '**no**',
                            'yes' if result.get('determinant_proportional_to_zeebra') else '**no**',
                            'yes' if result.get('determinant_proportional_to_planted') else '**no**'])
    lengths = []
    for r in of(records, 'lengths'):
        for width in sorted({c['width'] for c in r['cells']}):
            by = {c['rule']: c for c in r['cells'] if c['width'] == width}
            lengths.append([short(r['row']), width] + [
                f"{by[rule]['length']:,}: " + ('determined' if by[rule]['determined'] else
                                              f"**not** (degree {by[rule]['determinant_degree']:,})")
                for rule in ('short', 'even', 'hnrs')])
    return ['## 3. LinBox against Zeebra\'s direct evaluation', '',
            'Counts are over every timed LinBox process of the row. A generator counts when its '
            "determinant has degree D, equals Zeebra's minimal polynomial after dividing by the "
            'leading coefficient, and the generator annihilates every recorded term.', '',
            *table(['Row', 'T x', 'Tᵗ x', 'Scalar sequence', 'Block sequences', 'Scalar minimal polynomial',
                    'Independent projections of degree D', 'Generators'],
                   [verification_row(records, row) for row in rows_of(records)]), '',
            'Sequence length, `BlockMasseyDomain::left_minpoly_rec`: terms, and whether they '
            'determine the generator.', '',
            *table(['Row', 'w', '2⌈D/w⌉ − 1', '2⌈D/w⌉', '2⌈D/w⌉ + 1 (HNRS)'], lengths, right=(1,)), '',
            'Planted sequences (`matrix_generator --dump`, 16 held-out terms): LinBox\'s generator '
            "against Zeebra's and against the planted matrix.", '',
            *table(['Field', 'w', 'D', 'LinBox field', 'Method', 'Terms read', 'Degree sum D',
                    "Zeebra's row degrees", 'det ∝ Zeebra\'s', 'det ∝ planted'], planted,
                   right=(1, 2, 5)), '']


def zeebra_times(group, name):
    return [a['reply']['fglm'][name] / 1e9 for a in group]


def per_application(records, row):
    """Median seconds an application: (Zeebra at one worker, LinBox forward, LinBox transpose)."""
    zeebra = attempts(records, row, 'zeebra-1')
    scalar = attempts(records, row, 'linbox-scalar')
    z = middle([a['reply']['fglm']['scalar_sequence_ns'] / 1e9
                / a['reply']['fglm']['wiedemann_products'] for a in zeebra]) if zeebra else None
    f = middle([a['reply']['apply_s'] for a in scalar]) if scalar else None
    t = middle([a['reply']['apply_transpose_s'] for a in scalar]) if scalar else None
    return z, f, t


def section_application(records):
    rows = []
    for r in of(records, 'export'):
        row = r['row']
        entries = r['runs'][0]['reply']['entries']
        z1 = attempts(records, row, 'zeebra-1')
        z8 = attempts(records, row, 'zeebra-8')
        scalar = attempts(records, row, 'linbox-scalar')
        seq = lambda group: [a['reply']['fglm']['scalar_sequence_ns'] / 1e3
                             / a['reply']['fglm']['wiedemann_products'] for a in group]
        z, f, _ = per_application(records, row)
        rows.append([short(row), f'{entries:,}',
                     digits(middle([x['reply']['forward_apply_ns'] for x in r['runs']]) / 1e3),
                     cell(seq(z1)), cell(seq(z8)),
                     cell([a['reply']['apply_s'] for a in scalar], 1e6),
                     cell([a['reply']['apply_transpose_s'] for a in scalar], 1e6),
                     cell([a['reply']['scalar_sequence_s'] / a['reply']['scalar_applications']
                           for a in scalar], 1e6),
                     digits(f / z) if z and f else '–',
                     f"`{scalar[0]['reply']['field'].replace('Givaro::', '')}`" if scalar else '–'])
    return ['## 4. One operator application', '',
            "Microseconds. Zeebra's forward product is `MultiplicationOperator::apply` in the "
            "export (the median of 21). Zeebra's sequence figure is its stage clock divided by its "
            'products: transpose products, with the dot products of the other variables\' moments '
            'inside the clock. LinBox\'s are the mean of 200 `apply` calls, and the scalar '
            "sequence's time a term. The ratio is LinBox's `T x` over Zeebra's one-worker "
            'sequence step.', '',
            *table(['Row', 'Entries', 'Zeebra T x', 'Zeebra, sequence step, 1 worker', '8 workers',
                    'LinBox T x', 'LinBox Tᵗ x', 'LinBox, scalar sequence step', 'LinBox ÷ Zeebra',
                    'LinBox field'], rows, right=tuple(range(1, 9))), '']


def stage_rows(records, row):
    out = []
    for workers in (1, 8):
        group = attempts(records, row, f'zeebra-{workers}')
        if not group:
            continue
        out.append([f'Zeebra, scalar route', workers,
                    cell(zeebra_times(group, 'operator_construction_ns')),
                    f"{group[0]['reply']['fglm']['wiedemann_products']:,}",
                    cell(zeebra_times(group, 'scalar_sequence_ns')),
                    cell(zeebra_times(group, 'scalar_reconstruction_ns')),
                    cell(zeebra_times(group, 'scalar_certificate_ns')),
                    cell([a['reply']['fglm_ns'] / 1e9 for a in group]),
                    cell([a['wall_ns'] / 1e9 for a in group]),
                    cell([a['peak_rss_bytes'] / 2**20 for a in group])])
    scalar = attempts(records, row, 'linbox-scalar')
    if scalar:
        reply = lambda name: [a['reply'][name] for a in scalar]
        build = [a['reply']['load_s'] + a['reply']['convert_s'] for a in scalar]
        total = [b + a['reply']['scalar_sequence_s'] + a['reply']['scalar_massey_s']
                 for a, b in zip(scalar, build)]
        out.append(['LinBox, scalar: `BlackboxContainer`, `MasseyDomain`', 1, cell(build),
                    f"{scalar[0]['reply']['scalar_applications']:,}", cell(reply('scalar_sequence_s')),
                    cell(reply('scalar_massey_s')) + ' (recurrence only)', 'not supplied',
                    cell(total), '(with the projections of §6)',
                    cell([a['peak_rss_bytes'] / 2**20 for a in scalar])])
    for width in (1, 2, 4, 8):
        group = attempts(records, row, f'linbox-w{width}')
        if not group:
            continue
        build = [a['reply']['load_s'] + a['reply']['convert_s'] for a in group]
        for label, method, rule in (
                ('`BlockMasseyDomain::left_minpoly_rec`', 'massey-rec', 'hnrs'),
                ('`BlockCoppersmithDomain::right_minpoly`', 'coppersmith', 'own')):
            generators = [linbox_results(a, method, rule)[0] for a in group]
            sequences = generators if rule == 'own' else [
                linbox_results(a, None, rule)[0] for a in group]
            total = [b + s['sequence_s'] + g['generator_s']
                     for b, s, g in zip(build, sequences, generators)]
            out.append([f'LinBox, block w = {width}: {label}', 1, cell(build),
                        f"{sequences[0]['applications']:,}",
                        cell([s['sequence_s'] for s in sequences]),
                        cell([g['generator_s'] for g in generators]) + ' (generator only)',
                        'not supplied', cell(total), cell([a['wall_ns'] / 1e9 for a in group]),
                        cell([a['peak_rss_bytes'] / 2**20 for a in group])])
    return out


def section_stages(records):
    lines = ['## 5. Stages', '',
             'Seconds. **The columns are not the same work on the two sides.** Zeebra\'s row is a '
             'whole conversion to the lex basis: its sequence clock also takes the moments of '
             'the other variables, its reconstruction is the recurrence and every other '
             "variable's parametrisation, and its certificate proves the result. LinBox's rows "
             'stop at a recurrence or a matrix generator of one sequence, which is neither a lex '
             'basis nor certified. "Build" is the operator from the frozen basis for Zeebra, and '
             'reading the export and filling a CSR matrix for LinBox. "Stage sum" is `fglm_ns` '
             'for Zeebra and build, sequence and generator for LinBox. Zeebra\'s process wall '
             'includes reading the frozen basis; a LinBox block process runs both generators and '
             'the verification, so its wall and its peak RSS are the process\'s, repeated on '
             'both of its lines.', '']
    for row in rows_of(records):
        d = of(records, 'export', row=row)[0]['d']
        lines += [f'### {short(row)}, D = {d:,}', '',
                  *table(['Arm', 'Threads', 'Build', 'Applications', 'Sequence',
                          'Recurrence, generator, or reconstruction', 'Certificate', 'Stage sum',
                          'Process wall', 'Peak RSS (MiB)'], stage_rows(records, row),
                         right=(1, 2, 3, 4, 7, 8, 9)), '']
    return lines


def section_independent(records):
    rows = []
    for row in rows_of(records):
        scalar = attempts(records, row, 'linbox-scalar')
        if not scalar:
            continue
        sequences = [x for a in scalar for x in a['reply']['independent_sequence_s']]
        masseys = [x for a in scalar for x in a['reply']['independent_massey_s']]
        each = len(scalar[0]['reply']['independent_sequence_s'])
        if not sequences:
            continue
        rows.append([short(row), each, len(sequences), cell(sequences), cell(masseys),
                     cell([a['reply']['scalar_sequence_s'] for a in scalar]),
                     digits(8 * middle(sequences)),
                     cell([linbox_results(a, None, 'hnrs')[0]['sequence_s']
                           for a in attempts(records, row, 'linbox-w8')])])
    return ['## 6. Independent scalar projections', '',
            'Column `i` of the left block against column `i` of the right, each a scalar '
            'sequence of `2D + 2` terms with its own Berlekamp–Massey; every one has degree D '
            '(§3). Eight of them on one thread cost eight scalar sequences (the product of the '
            'median below), against about one for a block of width 8, whose terms are the same '
            'applications shared.', '',
            *table(['Row', 'Projections a process', 'Clocked', 'Sequence, each (s)',
                    'Massey, each (s)', 'The first projection (s)', 'Eight, one thread (s)',
                    'Block sequence, w = 8 (s)'], rows, right=tuple(range(1, 8))), '']


def scaling_cells(records):
    """{(field, width): {dimension: {arm: [seconds]}}} over the scaling records."""
    out = {}
    for r in of(records, 'scaling'):
        if not r.get('linbox'):
            continue
        arms = out.setdefault((r['field'], r['width']), {}).setdefault(r['dimension'], {})
        arms.setdefault('quadratic', []).append(r['zeebra']['seconds'])
        arms.setdefault('divided', []).append(r['zeebra_divided']['seconds'])
        for result in r['linbox']['results']:
            if result['ran']:
                arms.setdefault(result['method'], []).append(result['generator_s'])
    return out


def exponent(by_dimension, arm):
    """The local exponent of an arm's cost between its two largest dimensions."""
    sizes = sorted(d for d in by_dimension if by_dimension[d].get(arm))
    if len(sizes) < 2:
        return None
    lo, hi = sizes[-2:]
    return (math.log(middle(by_dimension[hi][arm]) / middle(by_dimension[lo][arm]))
            / math.log(hi / lo))


def section_scaling(records):
    cells = scaling_cells(records)
    arms = ('quadratic', 'divided', 'massey-rec', 'coppersmith')
    rows, exponents = [], []
    fields = {r['field']: r['linbox_field'] for r in of(records, 'scaling')}
    for (field, width), by_dimension in sorted(cells.items()):
        for d in sorted(by_dimension):
            rows.append([field, f'`{fields[field]}`', width, f'{d:,}']
                        + [cell(by_dimension[d].get(arm, [])) for arm in arms])
        exponents.append([field, width] + [
            '–' if exponent(by_dimension, arm) is None else f'{exponent(by_dimension, arm):.2f}'
            for arm in arms])
    return ['## 7. The generator alone, on planted sequences', '',
            'Seconds, one thread, the same sequence on both sides: `matrix_generator` plants a '
            '`w × w` generator of determinant degree D and both engines recover it from '
            '`2⌈D/w⌉` terms (Coppersmith reads 10 more of the 16 held out). Every LinBox '
            "generator here has determinant proportional to Zeebra's and to the planted "
            "matrix's at three points.", '',
            *table(['Field', 'LinBox field', 'w', 'D', 'Zeebra quadratic', 'Zeebra divided',
                    'LinBox `PM_Basis`', 'LinBox Coppersmith'], rows, right=(2, 3, 4, 5, 6, 7)), '',
            'Local exponent in D between the two largest dimensions of each cell:', '',
            *table(['Field', 'w', 'Zeebra quadratic', 'Zeebra divided', 'LinBox `PM_Basis`',
                    'LinBox Coppersmith'], exponents, right=(1, 2, 3, 4, 5)), '']


def estimate(records, row='pt-poseidon2-rf2-rp2-s0@goldilocks'):
    """The D = 16,807 estimate from the Goldilocks row; None when the row was not measured."""
    exports = of(records, 'export', row=row)
    z, f, _ = per_application(records, row)
    if not exports or z is None or f is None:
        return None
    reply = exports[0]['runs'][0]['reply']
    q = QUOTED
    d, entries, cells = reply['dimension'], reply['entries'], reply['stored_cells']
    ratio = f / z
    per_entry = f / entries
    applications = 2 * q['d'] + 1
    by_entry = per_entry * q['cells'] * entries / cells * applications
    by_ratio = ratio * q['one_member']['sequence']
    out = dict(d=d, ratio=ratio, per_entry_ns=per_entry * 1e9, fill=entries / cells,
               applications=applications, sequence_by_entry=by_entry, sequence_by_ratio=by_ratio,
               generators=[])
    scaling = scaling_cells(records)
    for width in (1, 2, 4, 8):
        by_dimension = scaling.get(('goldilocks', width), {})
        for arm in ('massey-rec', 'coppersmith'):
            e = exponent(by_dimension, arm)
            if e is None:
                continue
            largest = max(x for x in by_dimension if by_dimension[x].get(arm))
            measured = middle(by_dimension[largest][arm])
            out['generators'].append(dict(
                width=width, arm=arm, at=largest, measured=measured, exponent=e,
                extrapolated=measured * (q['d'] / largest) ** e))
    return out


def section_estimate(records):
    e = estimate(records)
    if e is None:
        return []
    q = QUOTED
    rest = q['reconstruction'] + q['one_member']['certificate']
    generators = [[g['width'], {'massey-rec': '`PM_Basis`', 'coppersmith': 'Coppersmith'}[g['arm']],
                   f"{g['at']:,}", digits(g['measured']), f"{g['exponent']:.2f}",
                   f"{digits(g['extrapolated'])}",
                   '–' if g['width'] not in q['zeebra_generator'] else
                   ' / '.join(digits(x) for x in q['zeebra_generator'][g['width']]),
                   digits(e['sequence_by_ratio'] + g['extrapolated'] + rest)]
                  for g in e['generators']]
    return ['## 8. D = 16,807, `pt-poseidon2-rf2-rp3-s0@goldilocks`: an estimate', '',
            'Nothing at D = 16,807 was run here. **Measured** on the laptop, on '
            f"`pt-poseidon2-rf2-rp2-s0@goldilocks` (D = {e['d']:,}, the same family and field): "
            f"LinBox's product costs {digits(e['per_entry_ns'])} ns an entry in "
            f"`Modular<Givaro::Integer>`, {digits(e['ratio'])} times Zeebra's sequence step on the "
            f"same operator. **Quoted** from the bench host: {q['cells']:,} stored cells, "
            f"a one-member sequence of {q['one_member']['sequence']:,} s and certificate of "
            f"{q['one_member']['certificate']} s, a reconstruction of {q['reconstruction']} s, "
            f"today's conversion of {q['one_member']['conversion']:,} s on one member and "
            f"{q['team32']['conversion']} s on 32 workers, and #1964's modelled block conversion "
            f"of {q['model32'][0]}–{q['model32'][1]} s on 32 workers. **Extrapolated:**", '',
            *table(['Quantity', 'Value', 'How'], [
                ['Applications, scalar', f"{e['applications']:,}", '`2D + 1`, counted'],
                ['LinBox scalar sequence, one thread (s)', digits(e['sequence_by_ratio']),
                 f"the measured ratio {digits(e['ratio'])} times the bench host's one-member "
                 f"sequence, {q['one_member']['sequence']:,} s"],
                ['the same, by entries (s)', digits(e['sequence_by_entry']),
                 f"{digits(e['per_entry_ns'])} ns an entry on the laptop, "
                 f"{q['cells']:,} cells at the smaller row's fill of {e['fill']:.3f} entries a "
                 f"cell, {e['applications']:,} applications"],
                ['LinBox block sequence, any width, one thread (s)',
                 f"≥ {digits(e['sequence_by_ratio'])}",
                 'the same applications, one column after another, plus the dense projections'],
                ['Lex-basis recovery and certificate, one member (s)', digits(rest),
                 f"LinBox supplies neither: Zeebra's {q['reconstruction']} s and "
                 f"{q['one_member']['certificate']} s, quoted"]]), '',
            'The generator, from the planted sequences of §7 at Goldilocks, scaled by its own '
            'local exponent; and the whole conversion it would give on one thread: the sequence '
            'by ratio, the generator, and the two quoted stages LinBox does not supply.', '',
            *table(['w', 'LinBox generator', 'Measured at D', 'Seconds', 'Exponent',
                    'At D = 16,807 (s), extrapolated', "Zeebra's, #1964, quadratic / divided (s), quoted",
                    'Conversion through LinBox, one thread (s), extrapolated'], generators,
                   right=(0, 2, 3, 4, 5, 6, 7)), '',
            f"Beside it: Zeebra's conversion on one member is {q['one_member']['conversion']:,} s, "
            f"so the route through LinBox is {digits((e['sequence_by_ratio'] + rest) / q['one_member']['conversion'])} "
            'times that before its generator is added.', '']


def render(records):
    sections = (section_header, section_exports, section_fields, section_verification,
                section_application, section_stages, section_independent, section_scaling,
                section_estimate)
    lines = [line for section in sections for line in section(records)]
    failed = [r for r in records if r.get('ok') is not True]
    if failed:
        lines += ['## Failed checks', ''] + [
            f"- {r['kind']} {r.get('row', '')} {r.get('arm', r.get('case', ''))} "
            f"rep {r.get('rep', '–')}: {'check failed' if r.get('ok') is False else 'could not run'}"
            for r in failed] + ['']
    return '\n'.join(lines).rstrip('\n') + '\n', not failed


def synthetic():
    """A small set of records in the shape `run.py` writes."""
    row = 'pt-poseidon2-rf2-rp2-s0@goldilocks'
    records = [dict(kind='header', commit='c' * 40, rustc='rustc 1.0', uname='Darwin', repetitions=2,
                    driver=dict(linbox='1.7.1', givaro='4.2.2', fflas_ffpack='2.5.0',
                                fflas_ffpack_openmp=False, compiler_version='clang',
                                flags='-O3 -I/somewhere'), ok=True)]
    reply = dict(dimension=100, modulus='18446744069414584321', variables=11, entries=900,
                 stored_cells=1000, operator_bytes=5000, operator_sha256='a' * 64,
                 forward_apply_ns=2000)
    records.append(dict(kind='export', row=row, d=100, ok=True, runs=[
        dict(workers=w, reply=reply, reference_sha256='b' * 64) for w in (1, 8)],
        checks=dict(same_operator_bytes=True, same_reference_bytes=True,
                    frozen_digest_is_the_pin=True, conversion_agrees=True)))
    records.append(dict(kind='apply', row=row, case='integer', exact=True, ok=True, load1=3.0,
                        reply=dict(field='Givaro::Modular<Givaro::Integer>', apply_s=9e-6,
                                   apply_stored_transpose_s=9e-6, entries=900, convert_s=0.01)))
    for rep, seconds in enumerate((1.0, 3.0)):
        for workers in (1, 8):
            records.append(dict(
                kind='attempt', row=row, arm=f'zeebra-{workers}', engine='zeebra', d=100, rep=rep,
                load1=4.0, wall_ns=5e9, peak_rss_bytes=2**21, ok=True,
                reply=dict(fglm_ns=4e9, fglm=dict(
                    operator_construction_ns=1e9, scalar_sequence_ns=seconds * 199e3,
                    scalar_reconstruction_ns=1e8, scalar_certificate_ns=2e8,
                    wiedemann_products=199))))
        records.append(dict(
            kind='attempt', row=row, arm='linbox-scalar', engine='linbox', d=100, rep=rep,
            load1=5.0, wall_ns=9e9, peak_rss_bytes=2**22, ok=True,
            reply=dict(field='Givaro::Modular<Givaro::Integer>', load_s=0.1, convert_s=0.2,
                       apply_s=10e-6, apply_transpose_s=11e-6, scalar_applications=201,
                       scalar_sequence_s=2.01e-3, scalar_massey_s=0.5,
                       forward_product_matches=True, transpose_product_matches=True,
                       scalar_sequence_matches=True, scalar_minpoly_is_zeebra_minpoly=True,
                       independent_sequence_s=[2.0, 2.2], independent_massey_s=[0.5, 0.5],
                       independent_minpoly_degree=[100, 100])))
        generator = dict(ran=True, determinant_degree=100, determinant_is_zeebra_minpoly=True,
                         annihilates_recorded=True)
        records.append(dict(
            kind='attempt', row=row, arm='linbox-w8', engine='linbox', width=8, d=100, rep=rep,
            load1=5.0, wall_ns=7e9, peak_rss_bytes=2**23, ok=True,
            reply=dict(load_s=0.1, convert_s=0.2, forward_product_matches=True,
                       transpose_product_matches=True, blocks=[dict(
                           width=8, terms_compared=58, sequence_matches=True, results=[
                               dict(length_rule='hnrs', length=27, applications=208, sequence_s=2.5),
                               dict(generator, method='massey-rec', length_rule='hnrs',
                                    generator_s=1.5),
                               dict(generator, method='coppersmith', length_rule='own',
                                    generator_s=0.5, terms_read=36, applications=280,
                                    sequence_s=3.0)])])))
    for dimension, seconds in ((50, 1.0), (100, 4.0)):
        records.append(dict(
            kind='scaling', case=f'goldilocks-w8-d{dimension}', field='goldilocks', width=8,
            dimension=dimension, linbox_field='integer', rep=0, load1=2.0, ok=True,
            zeebra=dict(seconds=0.1), zeebra_divided=dict(seconds=0.2),
            linbox=dict(results=[dict(method='massey-rec', ran=True, generator_s=seconds),
                                 dict(method='coppersmith', ran=True, generator_s=seconds / 2)])))
    return records, row


def self_test():
    assert digits(1234.6) == '1,235' and digits(0.012345) == '0.0123' and digits(57.04) == '57.0'
    assert cell([3.0, 1.0, 2.0]) == '2.00 [1.00–3.00]' and cell([]) == '–' and cell([2, 2]) == '2.00'
    records, row = synthetic()
    z, f, t = per_application(records, row)
    # Zeebra: the median of 1 µs and 3 µs a product; LinBox: 10 µs.
    assert abs(z - 2e-6) < 1e-15 and f == 10e-6 and t == 11e-6, (z, f, t)
    cells = scaling_cells(records)
    assert abs(exponent(cells[('goldilocks', 8)], 'massey-rec') - 2.0) < 1e-9
    e = estimate(records)
    assert abs(e['ratio'] - 5.0) < 1e-9 and e['applications'] == 33615
    assert abs(e['sequence_by_ratio'] - 5.0 * 1545.4) < 1e-6
    assert abs(e['sequence_by_entry'] - (10e-6 / 900) * 27_059_270 * 0.9 * 33615) < 1e-6
    g = next(x for x in e['generators'] if x['arm'] == 'massey-rec')
    assert g['at'] == 100 and abs(g['extrapolated'] - 4.0 * (16807 / 100) ** 2) < 1e-6
    text, clean = render(records)
    assert clean
    assert '| Zeebra, scalar route | 1 | 1.00 | 199 | 0.000398 [0.000199–0.000597] |' in text, text
    assert '| LinBox, block w = 8: `BlockCoppersmithDomain::right_minpoly` | 1 | 0.300 | 280 | 3.00 ' \
           '| 0.500 (generator only) | not supplied | 3.80 |' in text
    assert '2 of 2 (116 terms)' in text and '| 4 of 4 |' in text
    assert 'Development figures, unpinned, laptop' in text
    records[3]['ok'] = False
    text, clean = render(records)
    assert not clean and '## Failed checks' in text and 'zeebra-1 rep 0: check failed' in text
    print('tables.py: self-test passed')
    return 0


def main(argv):
    if argv[1:] == ['--self-test']:
        return self_test()
    if len(argv) == 3 and argv[1] == 'tables':
        try:
            records = load(argv[2])
        except (OSError, ValueError) as error:
            print(f'tables.py: cannot read {argv[2]}: {error}', file=sys.stderr)
            return 2
        sys.stdout.write(render(records)[0])
        return 0
    print(__doc__.split('\n\n')[1], file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
