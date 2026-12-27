#!/usr/bin/env python3
"""#2431: Di Muzio-Semaev (ePrint 2026/3007) pair bounds beside the engine counters of a panel.

    bounds.py panel.jsonl            # the markdown tables the note prints
    bounds.py panel.jsonl --json     # one `solving-degree-bounds-v1` record a row, bounds added

Every bound is a function of (n, q, D) with D the degree of regularity of the leading forms as
`solving_degree_bounds` read it off the top forms' Hilbert function. The formulas are the paper's,
page given:

- l_q(n, d) = [z^d] A_q(z)^n with A_q = sum_{j<q} z^j, the degree-d monomials of R^h; L_q(n, D) is
  their sum up to D; N = L_q(n, D) (p. 2, p. 11).
- N1, exact (Appendix A.1, p. 20): C(n, 2) [z^{D-1}] (sum_{a<=q-2} z^a)^2 (sum_{a<=q-1} z^a)^{n-2};
  Lemma 3's bound is C(n, 2) l_q(n, D - 1) (p. 12).
- N2, worst case (Appendix A.2, p. 21): 1/2 sum_{t=1}^{D} [z^t] (B_q^n - C_q^n - A_q^n) with
  B_q = sum (2j + 1) z^j and C_q = 1 + 2 sum_{j>=1} z^j; Lemma 3's bound is 1/2 sum [z^t] B_q^n.
- Pairs with a field polynomial, only when q <= D (Appendix A.3, p. 22):
  n ((q - 1) L_q(n - 1, D - q) + l_q(n - 1, D - q + 1)); the coarse bound is n N (p. 12).
- rho = (N1 + N2 + field) / N^2 (p. 12); lambda = D / (n (q - 1)) and theta_q = (4q + 1) / (6q)
  place a row against Theorem 2's window 1/2 <= lambda <= theta_q - eps (p. 23).

The paper's bound on pairs processed is N1 + N2 + field. The engine's processed pairs are
conventional F4's `pairs_reduced` (pairs that reached a matrix) and the signature engine's
`targets`; its degree is `max_monomial_degree` (the largest matrix column) and `max_pair_degree`
(the largest lcm selected). A row where either exceeds the paper's figure is marked.
"""
import argparse
import json
from fractions import Fraction
from math import comb


def poly_pow(p, e, cap):
    """p^e as a coefficient list truncated past degree cap."""
    result = [1] + [0] * cap
    base = list(p[:cap + 1]) + [0] * (cap + 1 - len(p[:cap + 1]))
    while e:
        if e & 1:
            result = poly_mul(result, base, cap)
        base = poly_mul(base, base, cap)
        e >>= 1
    return result


def poly_mul(a, b, cap):
    out = [0] * (cap + 1)
    for i, x in enumerate(a):
        if x == 0 or i > cap:
            continue
        for j, y in enumerate(b):
            if i + j > cap:
                break
            out[i + j] += x * y
    return out


def coefficient(p, d):
    return p[d] if 0 <= d < len(p) else 0


def series(q, cap):
    """A_q, B_q, C_q and sum_{a<=q-2} z^a, each truncated at cap."""
    top = min(q - 1, cap)
    a = [1 if j <= top else 0 for j in range(cap + 1)]
    b = [(2 * j + 1) if j <= top else 0 for j in range(cap + 1)]
    c = [1] + [2 if 1 <= j <= top else 0 for j in range(1, cap + 1)]
    a2 = [1 if j <= min(q - 2, cap) else 0 for j in range(cap + 1)]
    return a, b, c, a2


def bounds(n, q, D):
    cap = D + 1
    a, b, c, a2 = series(q, cap)
    an = poly_pow(a, n, cap)
    l = lambda m, d: coefficient(poly_pow(a, m, cap), d) if m >= 0 and d >= 0 else 0  # noqa: E731
    L = lambda m, d: sum(l(m, t) for t in range(0, d + 1)) if d >= 0 else 0  # noqa: E731
    N = sum(an[:D + 1])
    if n >= 2:
        n1_exact = comb(n, 2) * coefficient(
            poly_mul(poly_pow(a2, 2, cap), poly_pow(a, n - 2, cap), cap), D - 1)
    else:
        n1_exact = 0
    n1_lemma = comb(n, 2) * l(n, D - 1)
    bn, cn = poly_pow(b, n, cap), poly_pow(c, n, cap)
    n2_exact = sum(bn[t] - cn[t] - an[t] for t in range(1, D + 1)) // 2
    n2_lemma = sum(bn[t] for t in range(1, D + 1)) // 2
    if q <= D:
        field_exact = n * ((q - 1) * L(n - 1, D - q) + l(n - 1, D - q + 1))
        field_coarse = n * N
    else:
        field_exact = field_coarse = 0
    total_exact = n1_exact + n2_exact + field_exact
    total_lemma = n1_lemma + n2_lemma + field_coarse
    lam = Fraction(D, n * (q - 1))
    theta = Fraction(4 * q + 1, 6 * q)
    return {
        'N': N,
        'l_q_n_D': l(n, D),
        'N1_exact': n1_exact, 'N1_lemma': n1_lemma,
        'N2_exact': n2_exact, 'N2_lemma': n2_lemma,
        'field_pairs_exact': field_exact, 'field_pairs_coarse': field_coarse,
        'pairs_bound_exact': total_exact, 'pairs_bound_lemma': total_lemma,
        'all_pairs_of_N': N * (N - 1) // 2,
        'rho_exact': float(Fraction(total_exact, N * N)) if N else None,
        'lambda': float(lam), 'theta_q': float(theta),
        'in_theorem_2_window': bool(Fraction(1, 2) <= lam < theta),
        'D_over_n': D / n,
    }


def row_summary(record):
    out = {k: record.get(k) for k in ('row', 'field', 'q', 'n', 'm', 'seed', 'degrees',
                                      'homogeneous', 'field_equations', 'dreg')}
    top = record.get('top_forms') or {}
    out['semiregular_dreg'] = top.get('semiregular_dreg')
    out['top_form_status'] = top.get('status')
    out['top_form_cost'] = {
        'batches': (top.get('f4') or {}).get('batches'),
        'max_pair_degree': (top.get('f4') or {}).get('max_pair_degree'),
        'max_matrix_rows': (top.get('f4') or {}).get('max_matrix_rows'),
        'max_matrix_columns': (top.get('f4') or {}).get('max_matrix_columns'),
        'call_ns': top.get('call_ns'),
    }
    f4 = record.get('f4') or {}
    c = f4.get('counters') or {}
    batches = f4.get('batches') or []
    top_batch = max(batches, key=lambda b: b['degree']) if batches else {}
    out['f4_top_batch'] = {
        'degree': top_batch.get('degree'),
        'pairs': top_batch.get('pairs'),
        'rows': top_batch.get('rows'),
        'columns': top_batch.get('columns'),
        'columns_at_degree': top_batch.get('columns_at_degree'),
        'columns_above_degree': top_batch.get('columns_above_degree'),
        'new_basis_elements': next((d.get('new_basis_elements') for d in (c.get('degrees') or [])
                                    if d.get('degree') == top_batch.get('degree')), None),
    }
    out['f4'] = {
        'status': f4.get('status'),
        'max_pair_degree': c.get('max_pair_degree'),
        'max_monomial_degree': c.get('max_monomial_degree'),
        'max_step_degree': max(c.get('step_degrees') or [0]),
        'pairs_inserted': c.get('pairs_inserted'),
        'rejected_gebauer_moller': c.get('rejected_gebauer_moller'),
        'pairs_considered': c.get('pairs_considered'),
        'rejected_product': c.get('rejected_product'),
        'rejected_chain': c.get('rejected_chain'),
        'pairs_reduced': c.get('pairs_reduced'),
        'zero_rows': c.get('zero_rows'),
        'elements_added': c.get('elements_added'),
        'basis_elements': f4.get('basis_elements'),
        'max_matrix_columns': c.get('max_matrix_columns'),
        'call_ns': f4.get('call_ns'),
    }
    s = record.get('sigf4') or {}
    c = s.get('counters') or {}
    out['sigf4'] = {
        'status': s.get('status'),
        'max_round_degree': c.get('max_round_degree'),
        'pairs_created': c.get('pairs_created'),
        'rejected_product': c.get('rejected_product'),
        'rejected_koszul': c.get('rejected_koszul'),
        'rejected_zero_row': c.get('rejected_zero_row'),
        'rejected_rewrite': c.get('rejected_rewrite'),
        'rejected_duplicate': c.get('rejected_duplicate'),
        'targets': c.get('targets'),
        'reductions_to_zero': c.get('reductions_to_zero'),
        'zero_rows': c.get('zero_rows'),
        'call_ns': s.get('call_ns'),
    }
    D = record.get('dreg')
    if D is not None:
        out['bounds'] = bounds(int(record['n']), int(record['q']), int(D))
        b = out['bounds']
        f = out['f4']
        out['f4_exceeds'] = {
            'degree': (f['max_monomial_degree'] or 0) > D,
            'pairs': (f['pairs_reduced'] or 0) > b['pairs_bound_exact'],
        }
        g = out['sigf4']
        out['sigf4_exceeds'] = {
            'degree': (g['max_round_degree'] or 0) > D,
            'pairs': (g['targets'] or 0) > b['pairs_bound_exact'],
        }
    return out


def fmt(x):
    if x is None:
        return '-'
    if isinstance(x, float):
        return f'{x:.3g}'
    if isinstance(x, int) and abs(x) >= 10**7:
        return f'{x:.3g}'
    return str(x)


def markdown(rows):
    print('### Degrees\n')
    print('| row | q | n | m | FE | d_reg (top forms) | semiregular | F4 max lcm | F4 max column | '
          'F4 steps max | sigF4 max round | F4 top-form cost (cols, batches) |')
    print('|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---|')
    for r in rows:
        f, g, t = r['f4'], r['sigf4'], r['top_form_cost']
        label = r['row'] + (f"-s{r['seed']}" if str(r['row']).startswith('mq-') else '')
        print(f"| {label} | {r['q']} | {r['n']} | {r['m']} | {'on' if r['field_equations'] else 'off'} | "
              f"{fmt(r['dreg'])} | {fmt(r['semiregular_dreg'])} | {fmt(f['max_pair_degree'])} | "
              f"{fmt(f['max_monomial_degree'])} | {fmt(f['max_step_degree'])} | "
              f"{fmt(g['max_round_degree'])} | {fmt(t['max_matrix_columns'])}, {fmt(t['batches'])} |")
    print('\n### Pairs\n')
    print('| row | q | n | D | N = L_q(n,D) | N1 exact | N2 worst | field | paper bound | '
          'F4 inserted | GM | considered | product | chain | reduced | sigF4 created | '
          'product | Koszul | zero-row | rewrite | targets | exceeds |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|')
    for r in rows:
        b = r.get('bounds')
        f, g = r['f4'], r['sigf4']
        label = r['row'] + (f"-s{r['seed']}" if str(r['row']).startswith('mq-') else '')
        if b is None:
            print(f"| {label} | {r['q']} | {r['n']} | - | - | - | - | - | - | "
                  f"{fmt(f['pairs_inserted'])} | {fmt(f['rejected_gebauer_moller'])} | "
                  f"{fmt(f['pairs_considered'])} | {fmt(f['rejected_product'])} | "
                  f"{fmt(f['rejected_chain'])} | {fmt(f['pairs_reduced'])} | "
                  f"{fmt(g['pairs_created'])} | {fmt(g['rejected_product'])} | "
                  f"{fmt(g['rejected_koszul'])} | {fmt(g['rejected_zero_row'])} | "
                  f"{fmt(g['rejected_rewrite'])} | {fmt(g['targets'])} | no d_reg |")
            continue
        ex = []
        if r['f4_exceeds']['degree']:
            ex.append('F4 degree')
        if r['f4_exceeds']['pairs']:
            ex.append('F4 pairs')
        if r['sigf4_exceeds']['degree']:
            ex.append('sigF4 degree')
        if r['sigf4_exceeds']['pairs']:
            ex.append('sigF4 pairs')
        print(f"| {label} | {r['q']} | {r['n']} | {r['dreg']} | {fmt(b['N'])} | {fmt(b['N1_exact'])} | "
              f"{fmt(b['N2_exact'])} | {fmt(b['field_pairs_exact'])} | {fmt(b['pairs_bound_exact'])} | "
              f"{fmt(f['pairs_inserted'])} | {fmt(f['rejected_gebauer_moller'])} | "
              f"{fmt(f['pairs_considered'])} | {fmt(f['rejected_product'])} | "
              f"{fmt(f['rejected_chain'])} | {fmt(f['pairs_reduced'])} | "
              f"{fmt(g['pairs_created'])} | {fmt(g['rejected_product'])} | "
              f"{fmt(g['rejected_koszul'])} | {fmt(g['rejected_zero_row'])} | "
              f"{fmt(g['rejected_rewrite'])} | {fmt(g['targets'])} | {', '.join(ex) or 'none'} |")
    print('\n### The top F4 batch\n')
    print('| row | q | D | batch degree | pairs | rows x columns | columns at that degree | above | '
          'new elements | pairs reduced in all | largest matrix columns |')
    print('|---|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|')
    for r in rows:
        t = r.get('f4_top_batch') or {}
        if t.get('degree') is None:
            continue
        f = r['f4']
        label = r['row'] + (f"-s{r['seed']}" if str(r['row']).startswith('mq-') else '')
        print(f"| {label} | {r['q']} | {fmt(r['dreg'])} | {t['degree']} | {t['pairs']} | "
              f"{t['rows']} x {t['columns']} | {t['columns_at_degree']} | {t['columns_above_degree']} | "
              f"{fmt(t['new_basis_elements'])} | {fmt(f['pairs_reduced'])} | {fmt(f['max_matrix_columns'])} |")
    print('\n### Regimes\n')
    print('| row | q | n | D | D/n | lambda = D/(n(q-1)) | theta_q | Theorem 2 window | rho | '
          'all pairs of N |')
    print('|---|---:|---:|---:|---:|---:|---:|---|---:|---:|')
    for r in rows:
        b = r.get('bounds')
        if b is None:
            continue
        label = r['row'] + (f"-s{r['seed']}" if str(r['row']).startswith('mq-') else '')
        print(f"| {label} | {r['q']} | {r['n']} | {r['dreg']} | {fmt(b['D_over_n'])} | "
              f"{fmt(b['lambda'])} | {fmt(b['theta_q'])} | "
              f"{'yes' if b['in_theorem_2_window'] else 'no'} | {fmt(b['rho_exact'])} | "
              f"{fmt(b['all_pairs_of_N'])} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('records')
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    rows = []
    with open(args.records) as handle:
        for line in handle:
            line = line.strip()
            if line:
                rows.append(row_summary(json.loads(line)))
    if args.json:
        for r in rows:
            print(json.dumps(r, sort_keys=True))
    else:
        markdown(rows)


if __name__ == '__main__':
    main()
