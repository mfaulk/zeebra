"""Forecast conversion time and memory for the Poseidon2 R_F = 2 point task at D = 117,649 (#2154).

Reads the probe records (runs.jsonl), the operator timing (timing.csv) and archived bench-host
counters at D = 16,807 (constants below, each naming its record), and prints the formula checks,
the calibration error, the cost table and the feasibility criterion as Markdown.

Time: a stage at D = 117,649 is the archived pinned stage at D = 16,807 times the ratio of the
synthetic operator's per-product time at the two sizes, read in one session at the same team,
times the change in product count. Memory: bytes per operator entry measured at D = 16,807,
times the term-size ratio (64 / 56 bytes at N = 13), times the forecast entry count.
"""
import csv
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
GIB = 1 << 30
LIMIT_S = 4 * 3600
TIER = 256 * GIB
D3, D4 = 16_807, 117_649

# goldilocks/pt-poseidon2-rf2-rp3-s0, bench host, pinned dev reads (seconds by product team).
# Teams 16 and 32: research/1845-v-adoption/records.jsonl.gz (9b61b171) and
# research/1908-z0, research/1911-integration; team 8: research/1779-s-adoption (49757a2a, seed 1,
# same D and operator entries).
ARCHIVE = {
    'sequence': {8: [206.4, 211.5, 217.3], 16: [129.8, 131.4, 131.6, 144.1], 32: [125.9, 135.5, 135.7]},
    'certificate': {8: [84.1, 87.2, 90.7], 16: [69.7, 70.2, 70.4, 76.2], 32: [65.7, 72.1, 73.2]},
    'reconstruction': 0.92, 'extraction': 2.88, 'construction': 1.77, 'basis_32': 111.1,
}
# Classical walk's dependence stage, one thread, Katsura-13 (D = 4,096): m43-v-adoption.md §2.3.
WALK_K13 = (105.3, 4096)
# Dense-column growth per 7x of D. Central repeats RP2 -> RP3 (258 -> 1,610); low and high bracket.
GROWTH = {'low': 5.5, 'central': 1610 / 258, 'high': 7.0}
# A streaming read on the 5995WX's eight DDR4-3200 channels (204.8 GB/s peak); assumed, not read.
STREAM_GBS = 140.0
TERM_RATIO = 64 / 56  # size_of::<(Monomial<N>, u64)>: 56 bytes at N = 11, 12; 64 at N = 13.


def med(xs):
    xs = sorted(xs)
    return xs[len(xs) // 2]


def load():
    runs = {}
    for line in (HERE / 'runs.jsonl').read_text().splitlines():
        r = json.loads(line)
        runs[(r['name'], r['arm'])] = r
    timing = {}
    with open(HERE / 'timing.csv') as f:
        for r in csv.DictReader(f):
            timing[(int(r['dimension']), int(r['workers']))] = {k: float(v) for k, v in r.items()}
    return runs, timing


def fs(s):
    return f'{s / 3600:.1f} h' if s >= 5400 else f'{s:,.0f} s'


def fg(b):
    return f'{b / GIB:,.1f}'


def main():
    runs, timing = load()
    out = []
    p = out.append

    p('### Formula checks on the measured rows\n')
    p('| Row | D | Dense columns k | Cells = kD | Operator bytes, 8kD + 24D | Measured | Products 2D − 1 | Measured | Lex equal, both certificates |')
    p('|---|--:|--:|--:|--:|--:|--:|--:|---|')
    for name in ('rp2', 'rp3'):
        r, m = runs[(name, 'forward')], runs[(name, 'moments')]
        f = r['fglm']
        d, k = f['d'], f['dense_columns']
        assert k * d == f['cells'] and 8 * k * d + 24 * d == f['operator_bytes'], name
        assert 2 * d - 1 == f['products'] and m['same_lex'], name
        p(f"| {name} | {d:,} | {k:,} | {k * d:,} | {8 * k * d + 24 * d:,} | {f['operator_bytes']:,} "
          f"| {2 * d - 1:,} | {f['products']:,} | {m['same_lex']} |")
    p('')

    coeff = {}
    p('### Memory per operator entry E\n')
    p('| Row | E | Tail terms / E | Graded basis live / E | Basis call peak / E | Conversion peak above the basis / E | Operator + Krylov / E |')
    p('|---|--:|--:|--:|--:|--:|--:|')
    for name in ('rp2', 'rp3'):
        r = runs[(name, 'forward')]
        f = r['fglm']
        e = f['entries']
        c = dict(live=r['basis_live'] / e, peak=r['basis_peak'] / e, conv=r['conversion_peak'] / e,
                 own=(f['operator_bytes'] + f['krylov_bytes']) / e, tails=r['tail_terms'] / e)
        coeff[name] = c
        p(f"| {name} | {e:,} | {c['tails']:.3f} | {c['live']:.1f} | {c['peak']:.1f} | {c['conv']:.1f} | {c['own']:.1f} |")
    err = {k: coeff['rp2'][k] / coeff['rp3'][k] for k in ('live', 'conv', 'peak')}
    p(f"\nRP3 predicted from RP2's coefficients, over measured: graded basis live {err['live']:.3f}, "
      f"conversion peak {err['conv']:.3f}, basis call peak {err['peak']:.3f}.\n")

    p('### Per-product time of the synthetic operator (development reads)\n')
    p('| D | Team | Transpose (ms) | Forward (ms) | Block of 8 per vector (ms) | Transpose ns/cell | Bytes/s streamed (GB/s) |')
    p('|--:|--:|--:|--:|--:|--:|--:|')
    for (d, w), t in sorted(timing.items()):
        p(f"| {d:,} | {w} | {t['transpose_ns'] / 1e6:,.2f} | {t['forward_ns'] / 1e6:,.2f} | "
          f"{t['block8_ns'] / 8e6:,.2f} | {t['transpose_ns'] / t['cells']:.3f} | {t['bytes'] / t['transpose_ns']:.1f} |")
    # Same-session check: the probe's real RP3 sequence per product against the synthetic one.
    real = runs[('rp3', 'forward')]
    real_ms = real['fglm']['sequence_ns'] / real['fglm']['products'] / 1e6
    w_probe = real['workers']
    synth_ms = timing[(D3, w_probe)]['transpose_ns'] / 1e6
    cal = real_ms / synth_ms
    p(f"\nReal RP3 sequence per product in the probe (team {w_probe}, same load): {real_ms:.2f} ms; "
      f"synthetic: {synth_ms:.2f} ms; real / synthetic {cal:.2f}.\n")

    teams = sorted(w for (d, w) in timing if d == D4 and w in ARCHIVE['sequence'])
    p('### Forecast at D = 117,649\n')
    rows = {}
    for label, g in GROWTH.items():
        k3 = 1610
        k4 = k3 * g
        cells4 = k4 * D4
        e4 = cells4 * 24_421_474 / 27_059_270
        best = None
        for w in teams:
            t3, t4 = timing[(D3, w)], timing[(D4, w)]
            # Synthetic was built at the central shape; rescale cells linearly to this scenario.
            shape = cells4 / t4['cells']
            ratio_t = t4['transpose_ns'] * shape / t3['transpose_ns']
            ratio_f = t4['forward_ns'] * shape / t3['forward_ns']
            ratio_b = t4['block8_ns'] * shape / (8 * t3['transpose_ns'])
            pick = {'low': min, 'central': med, 'high': max}[label]
            seq3 = pick(ARCHIVE['sequence'][w])
            cert3 = pick(ARCHIVE['certificate'][w])
            products = (2 * D4 - 1) / (2 * D3 - 1)
            spread = {'low': min(cal, 1 / cal), 'central': 1.0, 'high': max(cal, 1 / cal)}[label]
            seq = seq3 * products * ratio_t * spread
            block = seq3 * products * ratio_b * spread
            cert = cert3 * (D4 / D3) * ratio_f * spread
            if best is None or seq < best['seq']:
                best = dict(w=w, seq=seq, cert=cert, block=block)
        sq = (D4 / D3) ** 2
        recon, extract = ARCHIVE['reconstruction'] * sq, ARCHIVE['extraction'] * sq
        construct = ARCHIVE['construction'] * cells4 / 27_059_270
        c = coeff['rp3']
        bound = {'low': lambda x, k: x * min(err[k], 1 / err[k]),
                 'central': lambda x, k: x,
                 'high': lambda x, k: x * max(err[k], 1 / err[k])}[label]
        live = bound(c['live'] * e4 * TERM_RATIO, 'live')
        conv = bound(c['conv'] * e4 * TERM_RATIO, 'conv')
        operator = 8 * cells4 + 24 * D4
        krylov = runs[('rp3', 'forward')]['fglm']['krylov_bytes'] * D4 / D3
        # Without `basis.to_vec()` the conversion would hold what it adds beyond a second copy.
        borrowed = live + max(conv - live, operator + krylov)
        floor = (2 * D4 - 1) * operator / (STREAM_GBS * 1e9)
        basis_peak = bound(c['peak'] * e4 * TERM_RATIO, 'peak')
        walk = WALK_K13[0] * (D4 / WALK_K13[1]) ** 3
        tail = recon + extract + construct
        rows[label] = dict(
            k=k4, e=e4, floor=floor, basis_peak=basis_peak, operator=operator, live=live, w=best['w'], seq=best['seq'], cert=best['cert'],
            tail=tail, recon=recon, extract=extract, construct=construct,
            strategies={
                'forward': (best['seq'] + best['cert'] + tail, live + conv),
                'moments': (best['seq'] + tail, live + conv),
                'borrowed': (best['seq'] + tail, borrowed),
                'block': (best['block'] + 8 * recon + extract + construct, borrowed + 2 * D4 * 8 * 8),
                'walk': (walk / 32, live + 8 * D4 * D4 + operator),
                'dense': (walk / 32, live + 2 * 8 * D4 * D4),
            })
    L = ('low', 'central', 'high')
    p('| Quantity | ' + ' | '.join(L) + ' |')
    p('|---|--:|--:|--:|')
    def line(name, f):
        p(f'| {name} | ' + ' | '.join(f(rows[x]) for x in L) + ' |')
    line('Dense columns k', lambda r: f"{r['k']:,.0f}")
    line('Operator entries E (10⁹)', lambda r: f"{r['e'] / 1e9:.2f}")
    line('Operator (GiB)', lambda r: fg(r['operator']))
    line('Graded basis live (GiB)', lambda r: fg(r['live']))
    line('Graded basis call peak, at RP3\'s peak / E (GiB)', lambda r: fg(r['basis_peak']))
    line('Fastest team', lambda r: str(r['w']))
    line('Scalar sequence, 2D − 1 products', lambda r: fs(r['seq']))
    line(f'Sequence at a {STREAM_GBS:.0f} GB/s streaming floor', lambda r: fs(r['floor']))
    line('Forward certificate, D products', lambda r: fs(r['cert']))
    line('Reconstruction (D² from RP3)', lambda r: fs(r['recon']))
    line('Extraction (D² from RP3)', lambda r: fs(r['extract']))
    line('Operator read-off (cells from RP3)', lambda r: fs(r['construct']))
    p('')
    names = [
        ('forward', 'Scalar Wiedemann, forward certificate (default)'),
        ('moments', 'Scalar Wiedemann, moment certificate (#1965)'),
        ('borrowed', 'Moments, conversion borrows the basis (no `to_vec`)'),
        ('block', 'Block Wiedemann, 8 vectors, borrowed (not built)'),
        ('walk', 'Classical walk: sparse operator, dense echelon, 32 ideal workers'),
        ('dense', 'Explicit dense operator and echelon, 32 ideal workers'),
    ]
    p('| Strategy | Conversion time, low / central / high | Peak with the graded basis (GiB), low / central / high | ≤ 4 h | ≤ 256 GiB |')
    p('|---|--:|--:|---|---|')
    verdicts = {}
    for key, title in names:
        ts = [rows[x]['strategies'][key][0] for x in L]
        ms = [rows[x]['strategies'][key][1] for x in L]
        def fits(xs, cap):
            n = sum(x <= cap for x in xs)
            return ('no', 'low only', 'not at high', 'yes')[n]
        ft, fm = fits(ts, LIMIT_S), fits(ms, TIER)
        verdicts[key] = (ft, fm)
        p(f"| {title} | {' / '.join(fs(t) for t in ts)} | {' / '.join(fg(m) for m in ms)} | {ft} | {fm} |")
    p('')

    p('### Largest D that fits, central scenario\n')
    g = math.log(GROWTH['central'], 7)
    p(f'Entries grow as D^{1 + g:.2f} (dense columns as D^{g:.2f}); a scalar or block sequence as '
      f'D^{2 + g:.2f}; the walk as D³ and its echelon as D².\n')
    p('| Strategy | Largest D, conversion ≤ 4 h | Largest D, peak ≤ 256 GiB |')
    p('|---|--:|--:|')
    for key, title in names:
        t0, m0 = rows['central']['strategies'][key]
        a, b = (3, 2) if key in ('walk', 'dense') else (2 + g, 1 + g)
        p(f'| {title} | {D4 * (LIMIT_S / t0) ** (1 / a):,.0f} | {D4 * (TIER / m0) ** (1 / b):,.0f} |')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
