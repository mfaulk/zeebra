"""Forecast conversion time and memory for the Poseidon2 R_F = 2 point task at D = 117,649 (#2154).

Reads the probe records (runs.jsonl), the operator timing (timing.csv) and archived M42/M43
counters (constants below, each with its record). Prints the calibration check, the cost table
and the feasibility criterion as Markdown. Every figure is low / central / high.
"""
import csv
import json
import math
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
GIB = 1 << 30
HOURS4 = 4 * 3600
TIER = 256 * GIB

# Archived counters at D = 16,807 (goldilocks/pt-poseidon2-rf2-rp3-s0), bench host.
# research/1845-v-adoption/records.jsonl.gz at 9b61b171 (team = workers):
RP3 = dict(d=16807, cells=27_059_270, entries=24_421_474, operator_bytes=216_877_528,
           products=33_613, construction_s=(1.17, 1.77), reconstruction_s=0.92, extraction_s=2.88,
           peak_rss=8_169_029_632)
# Sequence and certificate seconds by product team; team 1 and 8 from
# research/1779-s-adoption/sequence.jsonl.gz at 49757a2a (seed 1, same D and operator size),
# 16 and 32 from research/1845-v-adoption and research/1908-z0 (seed 0).
RP3_SEQUENCE = {1: (1545.4,), 8: (206.4, 217.3), 16: (129.8, 131.6, 144.1), 32: (125.9, 135.7)}
RP3_CERTIFICATE = {1: (542.3,), 8: (84.1, 87.2, 90.7), 16: (69.7, 70.2, 76.2), 32: (65.7, 73.2)}
# The classical walk's dependence stage on one thread, Katsura-13 (D = 4,096), M43 V adoption
# (docs/research/m43-v-adoption.md §2.3): the O(D^3) reference for the explicit routes.
WALK_K13_S, WALK_K13_D = 105.3, 4096
# Bandwidth floor: 5995WX, eight channels of DDR4-3200 (204.8 GB/s peak); a streaming read of
# 120-160 GB/s is assumed, not measured here.
STREAM_GBS = (160.0, 140.0, 120.0)

D4 = 117_649
SCENARIOS = {  # dense-column growth per 7x of D: low, central (RP2 -> RP3 repeated), high
    'low': 5.5, 'central': 1610 / 258, 'high': 7.0,
}


def load_runs():
    rows = [json.loads(line) for line in (HERE / 'runs.jsonl').read_text().splitlines() if line]
    return {(r['name'], r['arm']): r for r in rows}


def load_timing():
    table = {}
    with open(HERE / 'timing.csv') as f:
        for r in csv.DictReader(line for line in f if not line.startswith('#')):
            key = (int(r['dimension']), int(r['workers']))
            table.setdefault(key, []).append({k: float(v) for k, v in r.items()})
    # Median over repeated sessions.
    out = {}
    for key, rs in table.items():
        out[key] = {k: sorted(r[k] for r in rs)[len(rs) // 2] for k in rs[0]}
        out[key]['spread'] = {k: (min(r[k] for r in rs), max(r[k] for r in rs)) for k in
                              ('transpose_ns', 'forward_ns', 'block8_ns')}
    return out


def fmt_s(s):
    return f'{s / 3600:.1f} h' if s >= 3600 else f'{s:,.0f} s'


def fmt_b(b):
    return f'{b / GIB:,.1f}'


def main():
    runs = load_runs()
    timing = load_timing()
    out = []
    p = out.append

    # 1. Formula checks against the measured rows.
    p('## Formula checks\n')
    p('| Row | D | Dense columns | cells = dense x D | Operator bytes, 8 x cells + 24 D | measured | Products 2D - 1 | measured |')
    p('|---|--:|--:|--:|--:|--:|--:|--:|')
    for name in ('rp2', 'rp3'):
        r = runs[(name, 'forward')]
        f = r['fglm']
        d, dense = f['d'], f['dense_columns']
        model_bytes = 8 * dense * d + 24 * d
        assert dense * d == f['cells'], name
        p(f"| {name} | {d:,} | {dense:,} | {dense * d:,} | {model_bytes:,} | {f['operator_bytes']:,} "
          f"| {2 * d - 1:,} | {f['products']:,} |")
    p('')

    # 2. Memory coefficients, per operator entry, and the RP2 -> RP3 prediction.
    def mem(name):
        r = runs[(name, 'forward')]
        m = runs[(name, 'moments')]
        e = r['fglm']['entries']
        return dict(e=e, tails=r['tail_terms'], term=r['term_bytes'], live=r['basis_live'],
                    basis_peak=r['basis_peak'], conv=r['conversion_peak'],
                    conv_m=m['conversion_peak'], cells=r['fglm']['cells'])
    m2, m3 = mem('rp2'), mem('rp3')
    p('## Memory per operator entry\n')
    p('Bytes per stored operator entry E, normalised by the term size (56 bytes at N = 11 and 12; 64 at N = 13).\n')
    p('| Row | E | Tail terms / E | Graded basis live / E | Conversion peak extra / E (forward) | (moments) |')
    p('|---|--:|--:|--:|--:|--:|')
    for name, m in (('rp2', m2), ('rp3', m3)):
        p(f"| {name} | {m['e']:,} | {m['tails'] / m['e']:.3f} | {m['live'] / m['e']:.1f} | "
          f"{m['conv'] / m['e']:.1f} | {m['conv_m'] / m['e']:.1f} |")
    err_live = (m2['live'] / m2['e']) / (m3['live'] / m3['e'])
    err_conv = (m2['conv'] / m2['e']) / (m3['conv'] / m3['e'])
    p(f"\nPredicting RP3 from RP2's coefficients: graded basis live {err_live:.3f}x the measured, "
      f"conversion peak {err_conv:.3f}x.\n")

    # 3. Per-product time: synthetic operator, corrected by real / synthetic at D = 16,807.
    p('## Per-product time\n')
    p('| D | Team | Transpose (ms) | Forward (ms) | Block of 8, per vector (ms) | ns per cell, transpose | Real sequence / product (ms) | real / synthetic |')
    p('|--:|--:|--:|--:|--:|--:|--:|--:|')
    correction = {}
    for (d, w), t in sorted(timing.items()):
        real = ''
        ratio = ''
        if d == 16807 and w in RP3_SEQUENCE:
            seq = sorted(RP3_SEQUENCE[w])[len(RP3_SEQUENCE[w]) // 2]
            real_ms = seq / RP3['products'] * 1e3
            correction[w] = real_ms / (t['transpose_ns'] / 1e6)
            real, ratio = f'{real_ms:.2f}', f'{correction[w]:.2f}'
        p(f"| {d:,} | {w} | {t['transpose_ns'] / 1e6:.2f} | {t['forward_ns'] / 1e6:.2f} | "
          f"{t['block8_ns'] / 8e6:.2f} | {t['transpose_ns'] / t['cells']:.3f} | {real} | {ratio} |")
    p('')
    cvals = sorted(correction.values())
    c_lo, c_hi = min(1.0, cvals[0]), max(1.0, cvals[-1])

    # 4. The forecast at D4 for each strategy and scenario.
    teams = sorted({w for (d, w) in timing if d == D4})
    best_w = min(teams, key=lambda w: timing[(D4, w)]['transpose_ns'])
    t4 = timing[(D4, best_w)]
    dense4_measured = int(round(t4['dense_columns']))
    rows = []
    for label, growth in SCENARIOS.items():
        dense = RP3['cells'] / RP3['d'] * growth
        cells = dense * D4
        e = cells * RP3['entries'] / RP3['cells']
        scale = cells / t4['cells']
        pick = {'low': 0, 'central': 1, 'high': 2}[label]
        corr = (c_lo, (c_lo + c_hi) / 2, c_hi)[pick]
        tt = t4['transpose_ns'] * 1e-9 * scale * corr
        tf = t4['forward_ns'] * 1e-9 * scale * corr
        tb = t4['block8_ns'] * 1e-9 * scale * corr
        floor = 8 * cells / (STREAM_GBS[pick] * 1e9)
        sq = (D4 / RP3['d']) ** 2
        bm = RP3['reconstruction_s'] * sq
        extraction = RP3['extraction_s'] * sq
        construction = RP3['construction_s'][min(pick, 1)] * cells / RP3['cells']
        term_ratio = 64 / 56
        live = m3['live'] / m3['e'] * e * term_ratio
        conv_f = m3['conv'] / m3['e'] * e * term_ratio
        conv_m = m3['conv_m'] / m3['e'] * e * term_ratio
        if pick == 2:
            live *= max(err_live, 1 / err_live)
            conv_f *= max(err_conv, 1 / err_conv)
            conv_m *= max(err_conv, 1 / err_conv)
        if pick == 0:
            live *= min(err_live, 1 / err_live)
            conv_f *= min(err_conv, 1 / err_conv)
            conv_m *= min(err_conv, 1 / err_conv)
        operator = 8 * cells + 24 * D4
        seq = (2 * D4 - 1) * tt
        rows.append(dict(
            label=label, dense=dense, cells=cells, e=e, operator=operator, live=live,
            floor=(2 * D4 - 1) * floor,
            scalar_forward=(seq + D4 * tf + bm + extraction + construction, live + conv_f),
            scalar_moments=(seq + bm + extraction + construction, live + conv_m),
            block8=(math.ceil(2 * D4 / 8) * tb + 8 * bm + extraction + construction,
                    live + conv_m + 2 * D4 * 8 * 8 * 8),
            free_basis=(seq + bm + extraction + construction, max(live + conv_m - live, live)),
            dense_walk=(WALK_K13_S * (D4 / WALK_K13_D) ** 3 / best_w,
                        live + 8 * D4 * D4 + operator),
            explicit=(WALK_K13_S * (D4 / WALK_K13_D) ** 3 / best_w,
                      live + 2 * 8 * D4 * D4),
            seq=seq, tt=tt, bm=bm, extraction=extraction, construction=construction,
        ))
    p(f'## Forecast at D = {D4:,} (team of {best_w}; synthetic operator with {dense4_measured:,} dense columns)\n')
    p('| Quantity | low | central | high |')
    p('|---|--:|--:|--:|')
    def line(name, f):
        p(f'| {name} | ' + ' | '.join(f(r) for r in rows) + ' |')
    line('Dense columns', lambda r: f"{r['dense']:,.0f}")
    line('Operator entries E', lambda r: f"{r['e'] / 1e9:.2f} x 10^9")
    line('Operator (GiB)', lambda r: fmt_b(r['operator']))
    line('Graded basis live (GiB)', lambda r: fmt_b(r['live']))
    line('One transpose product', lambda r: f"{r['tt']:.3f} s")
    line('Sequence, 2D - 1 products', lambda r: fmt_s(r['seq']))
    line('Sequence at the DRAM floor', lambda r: fmt_s(r['floor']))
    line('Reconstruction (D^2 from RP3)', lambda r: fmt_s(r['bm']))
    line('Extraction (D^2 from RP3)', lambda r: fmt_s(r['extraction']))
    line('Operator read-off', lambda r: fmt_s(r['construction']))
    p('')
    p('| Strategy | Conversion time (low / central / high) | Peak with graded basis, GiB (low / central / high) | Fits 4 h | Fits 256 GiB |')
    p('|---|--:|--:|---|---|')
    names = [
        ('scalar_forward', 'Scalar Wiedemann, forward certificate (today\'s default)'),
        ('scalar_moments', 'Scalar Wiedemann, moment certificate (#1965)'),
        ('free_basis', 'Scalar + moments, graded basis released after read-off'),
        ('block8', 'Block Wiedemann, 8 vectors (not built)'),
        ('dense_walk', 'Classical walk, sparse operator, dense echelon'),
        ('explicit', 'Explicit dense operator and echelon'),
    ]
    for key, title in names:
        ts = [r[key][0] for r in rows]
        ms = [r[key][1] for r in rows]
        fits_t = 'no' if min(ts) > HOURS4 else ('yes' if max(ts) <= HOURS4 else 'only low')
        fits_m = 'no' if min(ms) > TIER else ('yes' if max(ms) <= TIER else 'not at high')
        p(f"| {title} | {' / '.join(fmt_s(t) for t in ts)} | {' / '.join(fmt_b(m) for m in ms)} | {fits_t} | {fits_m} |")
    p('')

    # 5. The criterion as a function of D: largest D whose central forecast fits.
    p('## Largest dimension that fits, central scenario\n')
    p('Scaling with D at the central dense fraction: entries ~ D^2 * (growth / 7)^log7(D / 16807); products 2D.\n')
    p('| Strategy | Largest D under 4 h (conversion only) | Largest D under 256 GiB |')
    p('|---|--:|--:|')
    central = rows[1]
    for key, title in names:
        t0, m0 = central[key]
        # time ~ D^a, memory ~ D^b around D4; exponents from the scaling laws.
        g = math.log(SCENARIOS['central'], 7)
        a = 3 if key in ('dense_walk', 'explicit') else 1 + 1 + g
        b = 2 if key in ('dense_walk', 'explicit') else 1 + g
        dt = D4 * (HOURS4 / t0) ** (1 / a)
        dm = D4 * (TIER / m0) ** (1 / b)
        p(f'| {title} | {dt:,.0f} | {dm:,.0f} |')
    p('')
    print('\n'.join(out))


if __name__ == '__main__':
    sys.exit(main())
