#!/usr/bin/env python3
"""#2480: the note's tables from `records.jsonl`, and the refit of the `16 · 3^(5·rounds)` model.

    tables.py records.jsonl            # the markdown tables the note carries
    tables.py --self-test              # the fit on exact synthetic data

Counts come from the records as the instrument counted them (`examples/resultant_recost.rs`
says how); the fit is ordinary least squares on `(ln d, ln count)` over the ladder, the same
estimator `fit_power_law` in `src/grobner/resultant.rs` is, so an exponent here and one there
are the same kind of number. Timings are development figures from an unpinned laptop and are
printed beside the counts, never fitted on their own line without saying so.
"""
import json
import math
import sys
from collections import defaultdict

KERNELS = ('dense', 'euclidean', 'half-gcd')
FIELDS = ('m31', 'goldilocks', 'p32003')
NEXT_STEPS = (243, 729)
FIT_MAX_DEGREE = 81


def load(path):
    with open(path) as handle:
        return [json.loads(line) for line in handle if line.strip()]


def human_ns(ns):
    if ns is None:
        return '—'
    s = ns / 1e9
    if s < 1e-3:
        return '%.1f µs' % (s * 1e6)
    if s < 1:
        return '%.2f ms' % (s * 1e3)
    if s < 120:
        return '%.2f s' % s
    return '%.1f min' % (s / 60)


def count(n):
    if n is None:
        return '—'
    if n >= 10**6:
        return '%.3g' % n
    return format(n, ',')


def fit_power_law(points):
    """Least squares on logs: returns (prefactor, exponent, worst relative residual)."""
    logs = [(math.log(x), math.log(y)) for x, y in points if x > 0 and y > 0]
    n = len(logs)
    if n < 2:
        return None
    mx = sum(x for x, _ in logs) / n
    my = sum(y for _, y in logs) / n
    sxx = sum((x - mx) ** 2 for x, _ in logs)
    if sxx == 0:
        return None
    sxy = sum((x - mx) * (y - my) for x, y in logs)
    b = sxy / sxx
    a = math.exp(my - b * mx)
    worst = max(abs(a * x ** b / y - 1) for x, y in points)
    return a, b, worst


def by(records, arm):
    return [r for r in records if r.get('arm') == arm]


def eliminant_tables(records):
    out = []
    rows = by(records, 'eliminant')
    for kernel in KERNELS:
        out.append('\n### Kernel `%s`\n' % kernel)
        out.append('| field | d | order | bound | samples | observed degree | stop | products | inversions | additions | validation products | sampling | interpolation (route) | validation | elapsed |')
        out.append('|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---|---:|---:|')
        for early in (False, True):
            for field in FIELDS:
                for r in sorted((r for r in rows if r['kernel'] == kernel and r['field'] == field
                                 and r['early_termination'] == early and r.get('status', 'ok') == 'ok'),
                                key=lambda r: r['degree']):
                    s, c = r['stages'], r['counts']
                    src = s['degree_source']
                    stop = {'proven': 'proven bound', 'early-stop-held': 'early stop held',
                            'early-stop-falsified': 'early stop falsified'}.get(src['kind'], src['kind'])
                    out.append('| %s | %d | %d | %d | %d | %d | %s | %s | %s | %s | %s | %s | %s (%s) | %s | %s |' % (
                        field, r['degree'], s['matrix_order'], s['degree_bound'], s['samples'],
                        r['eliminant_degree'], stop + (' (ET on)' if early else ''),
                        count(c['sampling']['products']), count(c['sampling']['inversions']),
                        count(c['sampling']['additions'] + c['newton_tail_subtractions']),
                        count(c['validation']['products']),
                        human_ns(s['sampling_ns']), human_ns(s['interpolation_ns']), s['interpolation_route'],
                        human_ns(s['validation_ns']), human_ns(s['elapsed_ns'])))
    return out


def per_sample_table(records):
    out = ['\n### Per-sample counts, m31, early termination off\n',
           '| d | order | kernel | products per sample | inversions | additions | method |',
           '|---:|---:|---|---:|---:|---:|---|']
    for r in sorted((r for r in by(records, 'eliminant') if r['field'] == 'm31'
                     and not r['early_termination'] and r.get('status', 'ok') == 'ok'),
                    key=lambda r: (r['degree'], KERNELS.index(r['kernel']))):
        p = r['counts']['per_sample']
        spread = r['counts']['per_sample_products_spread']
        method = r['counts']['per_sample_method']
        if spread:
            method += ' (spread %d–%d)' % tuple(spread)
        out.append('| %d | %d | %s | %s | %s | %s | %s |' % (
            r['degree'], r['stages']['matrix_order'], r['kernel'], count(p['products']),
            count(p['inversions']), count(p['additions']), method))
    return out


def fit_tables(records):
    out = ['\n### The refit, on the m31 counts\n',
           'Ordinary least squares on `(ln d, ln y)` over the four-step ladder `d = 3, 9, 27, 81`. `products` '
           'is the sampling stage\'s product count (validation excluded); `wall` is the sampling stage\'s '
           'laptop wall, a development figure. Predictions at the next two ladder steps are the fitted law '
           'evaluated there; where the ladder was run at `d = 243` the measured count stands beside the '
           'prediction made without it.\n',
           '| kernel | ET | fitted products | worst residual | predicted at d=243 | measured at d=243 | predicted at d=729 | fitted sampling wall | wall at d=243 | measured | at d=729 |',
           '|---|---|---|---:|---:|---:|---:|---|---:|---:|---:|']
    rows = [r for r in by(records, 'eliminant') if r['field'] == 'm31' and r.get('status', 'ok') == 'ok']
    for kernel in KERNELS:
        for early in (False, True):
            sel = sorted((r for r in rows if r['kernel'] == kernel and r['early_termination'] == early
                          and r['degree'] <= FIT_MAX_DEGREE), key=lambda r: r['degree'])
            if len(sel) < 2:
                continue
            check = next((r for r in rows if r['kernel'] == kernel and r['early_termination'] == early
                          and r['degree'] == NEXT_STEPS[0]), None)
            products = [(r['degree'], r['counts']['sampling']['products']) for r in sel]
            walls = [(r['degree'], r['stages']['sampling_ns'] / 1e9) for r in sel]
            fp = fit_power_law(products)
            fw = fit_power_law(walls)
            out.append('| %s | %s | `%.3g · d^%.3f` | %.1f%% | %s | %s | %s | `%.3g s · d^%.3f` | %s | %s | %s |' % (
                kernel, 'on' if early else 'off', fp[0], fp[1], 100 * fp[2],
                count(round(fp[0] * NEXT_STEPS[0] ** fp[1])),
                count(check['counts']['sampling']['products']) if check else '—',
                count(round(fp[0] * NEXT_STEPS[1] ** fp[1])),
                fw[0], fw[1], human_ns(fw[0] * NEXT_STEPS[0] ** fw[1] * 1e9),
                human_ns(check['stages']['sampling_ns']) if check else '—',
                human_ns(fw[0] * NEXT_STEPS[1] ** fw[1] * 1e9)))
    out.append('\nThe §3 model for comparison: `2d²` samples of an order-`2d` dense determinant at `(2d)³/3` '
               'products is `(16/3) · d^5`; at d = 243 that is %s and at d = 729 %s.' % (
                   count(round(16 / 3 * 243 ** 5)), count(round(16 / 3 * 729 ** 5))))
    out += structural(rows)
    return out


def structural(rows):
    """The structural model: samples × a per-sample law read off the largest measured order."""
    out = ['\n### The structural model\n',
           'A power law fitted on `d ≤ 81` carries the small-`d` lower-order terms into its exponent, so the '
           'second refit keeps the model\'s shape and reads its constant off the counts: products '
           '= samples × per-sample products, with `samples = 2d² + 1` (ET off) or the samples ET used, and '
           'per-sample products `= κ · N²` for the Euclidean kernel (`κ` from the top measured order) and the '
           'exact Crout count `N(N−1)(2N−1)/6 + N(N−1)/2 + 2N` for the dense one, `N = 2d`.\n',
           '| kernel | ET | κ at the top measured order | predicted at d=243 | measured at d=243 | predicted at d=729 |',
           '|---|---|---|---:|---:|---:|']
    for kernel in ('dense', 'euclidean'):
        for early in (False, True):
            sel = sorted((r for r in rows if r['kernel'] == kernel and r['early_termination'] == early
                          and r['degree'] <= FIT_MAX_DEGREE), key=lambda r: r['degree'])
            if not sel:
                continue
            top = sel[-1]
            n_top = top['stages']['matrix_order']
            kappa = top['counts']['per_sample']['products'] / n_top ** 2
            check = next((r for r in rows if r['kernel'] == kernel and r['early_termination'] == early
                          and r['degree'] == NEXT_STEPS[0]), None)
            preds = []
            for d in NEXT_STEPS:
                n = 2 * d
                per = (n * (n - 1) * (2 * n - 1) // 6 + n * (n - 1) // 2 + 2 * n) if kernel == 'dense' else kappa * n * n
                samples = 2 * d * d + 1 if not early else d * d + 16
                preds.append(round(samples * per))
            out.append('| %s | %s | %s | %s | %s | %s |' % (
                kernel, 'on' if early else 'off',
                ('%.4f (N = %d)' % (kappa, n_top)) if kernel == 'euclidean' else 'exact Crout count',
                count(preds[0]), count(check['counts']['sampling']['products']) if check else '—', count(preds[1])))
    return out


def degree_table(records):
    out = ['\n### Bound against observed degree\n',
           '| d | proven bound `2d²` | observed degree | early stop returned degree | samples, ET off | samples, ET on | determinants saved |',
           '|---:|---:|---:|---:|---:|---:|---:|']
    rows = [r for r in by(records, 'eliminant') if r['field'] == 'm31' and r['kernel'] == 'euclidean'
            and r.get('status', 'ok') == 'ok']
    for d in sorted({r['degree'] for r in rows}):
        off = next((r for r in rows if r['degree'] == d and not r['early_termination']), None)
        on = next((r for r in rows if r['degree'] == d and r['early_termination']), None)
        if not off or not on:
            continue
        src = on['stages']['degree_source']
        out.append('| %d | %d | %d | %s | %d | %d | %.2fx |' % (
            d, off['stages']['degree_bound'], off['eliminant_degree'],
            src['degree'] if src['degree'] is not None else '—',
            off['stages']['samples'], on['stages']['samples'],
            off['stages']['samples'] / on['stages']['samples']))
    return out


def points_table(records):
    out = ['\n### The route to a point (Euclidean kernel, early termination on)\n',
           '| field | d | eliminant degree | roots | empty fibres | candidates | rejected | verified | planted found | eliminant | root finding | back-substitution | verification | row wall |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|']
    for r in sorted((r for r in by(records, 'points') if r.get('status', 'ok') == 'ok'),
                    key=lambda r: (r['degree'], FIELDS.index(r['field']))):
        l = r['later_stages']
        out.append('| %s | %d | %d | %d | %d | %d | %d | %d | %s | %s | %s | %s | %s | %s |' % (
            r['field'], r['degree'], l['eliminant_degree'], l['roots'], l['empty_fibres'], l['candidates'],
            l['rejected'], l['verified'], 'yes' if r['planted_found'] else 'NO',
            human_ns(r['stages']['elapsed_ns'] if r['stages'] else None), human_ns(l['root_finding_ns']),
            human_ns(l['back_substitution_ns']), human_ns(l['verification_ns']), human_ns(r['wall_ns'])))
    return out


def grobner_table(records):
    out = ['\n### The default Gröbner route beside the resultant route\n',
           'F4 products are `linalg::work`\'s forward plus backward coefficient products over every matrix, '
           'plus the candidate contract\'s; FGLM entry operations are `span_row_operations · 2D` on the classical '
           'walk and `wiedemann_products · operator_entries / operators` on the Wiedemann one, derived from the '
           'counters as their docs define them. The resultant column is the Euclidean kernel with early '
           'termination on, sampling plus validation products.\n',
           '| field | d | strategy | status | points (planted) | F4 batches | pairs | max matrix | max degree | F4 products | FGLM D | FGLM entry ops | basis | conversion | extraction | check | wall | resultant products | resultant wall | products ratio GB/res | wall ratio |',
           '|---|---:|---|---|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    elim = {(r['field'], r['degree']): r for r in by(records, 'eliminant')
            if r['kernel'] == 'euclidean' and r['early_termination'] and r.get('status', 'ok') == 'ok'}
    for r in sorted(by(records, 'grobner'), key=lambda r: (r['degree'], FIELDS.index(r['field']), r.get('strategy', ''))):
        key = (r['field'], r['degree'])
        res = elim.get(key)
        res_products = (res['counts']['sampling']['products'] + res['counts']['validation']['products']) if res else None
        res_wall = res['stages']['elapsed_ns'] if res else None
        status = r.get('status', '?')
        if status != 'ok':
            w = r.get('work') or {}
            seen = (w.get('forward_products', 0) + w.get('backward_products', 0) + w.get('outside_batch_products', 0)) or None
            out.append('| %s | %d | %s | %s: %s | — | — | — | %s | — | %s (unfinished) | — | — | — | — | — | — | %s | %s | %s | %s | — |' % (
                r['field'], r['degree'], r.get('strategy', '—'), status,
                (r.get('error') or r.get('note') or r.get('stderr_tail', ''))[:160],
                w.get('matrices', '—'), count(seen), human_ns(r.get('wall_ns')), count(res_products), human_ns(res_wall),
                ('>%.0fx' % (seen / res_products)) if seen and res_products else '—'))
            continue
        f4 = r['f4'] or {}
        w = r['work']
        f4_products = w['forward_products'] + w['backward_products'] + w['outside_batch_products'] + f4.get('candidate_products', 0)
        fglm = r['fglm'] or {}
        fglm_ops = (fglm.get('span_entry_operations', 0) + fglm.get('wiedemann_entry_operations', 0)) if fglm else None
        st = r['stages'] or {}
        total = f4_products + (fglm_ops or 0)
        out.append('| %s | %d | %s | ok | %d (%s) | %s | %s | %s×%s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |' % (
            r['field'], r['degree'], r['strategy'], r['solutions'], 'yes' if r['planted_found'] else 'NO',
            f4.get('batches', '—'), count(f4.get('pairs_reduced')), f4.get('max_matrix_rows', '—'),
            f4.get('max_matrix_columns', '—'), f4.get('max_pair_degree', '—'), count(f4_products),
            count(fglm.get('quotient_dimension')) if fglm else '—', count(fglm_ops) if fglm else '—',
            human_ns(st.get('basis_ns')),
            human_ns((st.get('operators_ns') or 0) + (st.get('sequence_ns') or 0) + (st.get('dependence_ns') or 0)) if fglm else '—',
            human_ns(st.get('extraction_ns')), human_ns(st.get('check_ns')), human_ns(r['wall_ns']),
            count(res_products), human_ns(res_wall),
            ('%.2fx' % (total / res_products)) if res_products else '—',
            ('%.2fx' % (r['wall_ns'] / res_wall)) if res_wall else '—'))
    return out


def self_test():
    a, b, worst = fit_power_law([(3, 16 / 3 * 3 ** 5), (9, 16 / 3 * 9 ** 5), (27, 16 / 3 * 27 ** 5)])
    assert abs(b - 5) < 1e-9 and abs(a - 16 / 3) < 1e-9 and worst < 1e-9, (a, b, worst)
    assert fit_power_law([(3, 1)]) is None
    assert human_ns(1.5e9) == '1.50 s' and count(1234) == '1,234'
    print('self-test ok')


def main():
    if len(sys.argv) == 2 and sys.argv[1] == '--self-test':
        self_test()
        return
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        sys.exit(64)
    records = load(sys.argv[1])
    lines = ['<!-- Generated by tables.py from records.jsonl; do not edit by hand. -->',
             '# #2480: the per-stage tables']
    lines += ['\n## The eliminant, per kernel'] + eliminant_tables(records)
    lines += per_sample_table(records)
    lines += degree_table(records)
    lines += fit_tables(records)
    lines += ['\n## The route to a point'] + points_table(records)
    lines += ['\n## The default route'] + grobner_table(records)
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
