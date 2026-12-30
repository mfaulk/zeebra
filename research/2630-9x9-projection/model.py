#!/usr/bin/env python3
"""The 9x9 model of #2137 section 8.3, re-run with the 0.12.0 tree's per-batch rates (#2630).

    model.py [batches.json] [--markdown]

A model, not a measurement. Inputs are the per-batch rows `extract.py` writes. The 8x8 factor of a
degree is the 0.12.0 tree's batch wall over M44's ranked-cascade wall on the same 8x8 batch. Two
maps send a 9x9 batch to an 8x8 one:

- `shift` (M44's): 9x9 degree d is 8x8 degree d - 1, since 9x9's first expensive batch is degree
  10 and 8x8's is degree 9.
- `same`: 9x9 degree d is 8x8 degree d.

Under either map the known 9x9 batches (degrees 2-10) take M44's walls times their factors, and
the rest of the call is M44's remainder (8x8's later batches as a multiple of its first expensive
one) re-weighted batch by batch with the 0.12.0 factors. The probe then corrects the model: the
measured prefix replaces the modelled one, and the rest is scaled by measured over modelled
degree-9 wall, the prefix's only large batch.
"""
import argparse
import json
import pathlib

HERE = pathlib.Path(__file__).resolve().parent
GIB = 1 << 30


def pick(rows, job, arm):
    for r in rows:
        if r['job'] == job and r['arm'] == arm:
            return r
    return None


def by_degree(attempt, key='wall_ns', completed_only=True):
    out = {}
    for b in attempt['batches']:
        if completed_only and not b['completed']:
            continue
        out[b['degree']] = out.get(b['degree'], 0) + (b[key] or 0)
    return out


def model(rows):
    m44_9 = pick(rows, '1e9ebd9a3940', 'zeebra-on')
    m44_8 = pick(rows, '0484d60c164e', 'zeebra-on')
    new_8 = pick(rows, 'eac997891b5c', 'b8')
    probe = pick(rows, 'eac997891b5c', 'b9')
    w9 = {d: v / 1e9 for d, v in by_degree(m44_9).items()}
    w8a = {d: v / 1e9 for d, v in by_degree(m44_8).items()}
    w8b = {d: v / 1e9 for d, v in by_degree(new_8).items()}
    factor = {d: w8b[d] / w8a[d] for d in w8a if w8a[d] >= 1.0 and d in w8b}

    def f(d):
        return factor.get(d, 1.0)

    first8 = 9  # 8x8's first expensive batch
    later8 = sorted(d for d in w8a if d > first8)
    spent = sum(w9.values())  # degrees 2-10, M44
    out = dict(factor=factor, m44={}, maps={})
    # M44's model at BabyBear: the remainder is 8x8's later batches as a multiple of degree 9.
    mult = sum(w8a[d] for d in later8) / w8a[first8]
    out['m44'] = dict(spent=spent, multiple=mult, remainder=mult * w9[10], total=spent + mult * w9[10],
                      prefix9=sum(v for d, v in w9.items() if d <= 9), deg9=w9[9], deg10=w9[10])
    for name, off in (('shift', -1), ('same', 0)):
        known = {d: w9[d] * f(d + off) for d in w9}
        # 9x9 degree 11 + k is 8x8 degree 10 + k under M44's profile; weight each by its own factor.
        rest = sum(w8a[d] / w8a[first8] * w9[10] * f(d + 1 + off) for d in later8)
        prefix = sum(v for d, v in known.items() if d <= 9)
        out['maps'][name] = dict(known=known, prefix9=prefix, deg9=known[9], deg10=known[10], remainder=rest,
                                 total=sum(known.values()) + rest)
    if probe:
        pw = {d: v / 1e9 for d, v in by_degree(probe).items()}
        p_prefix = sum(v for d, v in pw.items() if d <= 9)
        out['probe'] = dict(by_degree=pw, prefix9=p_prefix, deg9=pw.get(9), status=probe['status'],
                            peak_rss_gib=(probe['peak_rss_bytes'] or 0) / GIB,
                            cgroup_peak_gib=(probe['cgroup_peak_bytes'] or 0) / GIB, heartbeat=probe['heartbeat'],
                            open=[b for b in probe['batches'] if not b['completed']])
        for name, mp in out['maps'].items():
            c = pw[9] / mp['deg9']
            mp['probe_ratio_prefix'] = p_prefix / mp['prefix9']
            mp['probe_ratio_deg9'] = c
            mp['corrected_total'] = p_prefix + (mp['total'] - mp['prefix9']) * c
    out['peak'] = peak(rows, m44_9, m44_8, new_8)
    return out


def peak(rows, m44_9, m44_8, new_8):
    """Peak RSS at 9x9's degree-11 batch: pairs plus the batch's live matrix, each scaled from 8x8."""
    live9 = {b['degree']: b['peak_live_bytes'] for b in m44_9['batches'] if b['completed'] and b['matrix_entries']}
    ent9 = {b['degree']: b['matrix_entries'] for b in m44_9['batches'] if b['matrix_entries']}
    pend9 = {b['degree']: b['pending'] for b in m44_9['batches'] if b['completed'] and b['matrix_entries']}

    def per_entry(a):
        return {b['degree']: b['peak_live_bytes'] / b['matrix_entries'] for b in a['batches'] if b['matrix_entries']}

    def pend(a):
        return {b['degree']: b['pending'] for b in a['batches'] if b['matrix_entries']}
    pe_a, pe_b = per_entry(m44_8), per_entry(new_8)
    rss = m44_9['peak_rss_bytes']
    nonbatch = rss - live9[10]  # what was not degree 10's matrix at M44's peak, mostly pending pairs
    per_pair = nonbatch / pend9[10]
    # Degree-11 live: degree 10's, times the entry growth, times 8x8's per-entry change one degree
    # down (shift), times the 0.12.0 tree's live per entry over M44's on that 8x8 batch.
    grow = ent9[11] / ent9[10]
    pe_step = pe_a[10] / pe_a[9]
    tree = pe_b[10] / pe_a[10]
    live11 = live9[10] * grow * pe_step * tree
    p8 = pend(m44_8)
    pairs_low = pend9[10]
    pairs_high = pend9[10] * p8[10] / p8[9]
    return dict(m44_rss_gib=rss / GIB, live10_gib=live9[10] / GIB, nonbatch_gib=nonbatch / GIB,
                bytes_per_pair=per_pair, entry_growth=grow, per_entry_step=pe_step, tree_live=tree,
                live11_gib=live11 / GIB, pairs_low=pairs_low, pairs_high=pairs_high,
                low_gib=(pairs_low * per_pair + live11) / GIB, high_gib=(pairs_high * per_pair + live11) / GIB)


def markdown(o):
    L = ['## Factors: 0.12.0 batch wall / M44 ranked-cascade batch wall, bilinear 8x8 BabyBear, 32 workers', '',
         '| 8x8 degree | factor |', '|--:|--:|']
    L += [f'| {d} | {v:.3f} |' for d, v in sorted(o['factor'].items())]
    m = o['m44']
    L += ['', '## Model, s', '', '| | M44 (7e10f19d) | shift | same |', '|---|--:|--:|--:|']
    s, t = o['maps']['shift'], o['maps']['same']
    L.append(f"| prefix to end of degree 9 | {m['prefix9']:,.0f} | {s['prefix9']:,.0f} | {t['prefix9']:,.0f} |")
    L.append(f"| degree 9 batch | {m['deg9']:,.0f} | {s['deg9']:,.0f} | {t['deg9']:,.0f} |")
    L.append(f"| degree 10 batch | {m['deg10']:,.0f} | {s['deg10']:,.0f} | {t['deg10']:,.0f} |")
    L.append(f"| degrees 11 on | {m['remainder']:,.0f} | {s['remainder']:,.0f} | {t['remainder']:,.0f} |")
    L.append(f"| call | {m['total']:,.0f} ({m['total'] / 3600:.1f} h) | {s['total']:,.0f} ({s['total'] / 3600:.1f} h) "
             f"| {t['total']:,.0f} ({t['total'] / 3600:.1f} h) |")
    if 'probe' in o:
        p = o['probe']
        L.append(f"| probe: measured prefix / model | | {s['probe_ratio_prefix']:.2f} | {t['probe_ratio_prefix']:.2f} |")
        L.append(f"| probe: measured degree 9 / model | | {s['probe_ratio_deg9']:.2f} | {t['probe_ratio_deg9']:.2f} |")
        L.append(f"| call, corrected by the probe | | {s['corrected_total']:,.0f} ({s['corrected_total'] / 3600:.1f} h) "
                 f"| {t['corrected_total']:,.0f} ({t['corrected_total'] / 3600:.1f} h) |")
        L += ['', f"Probe: status {p['status']}, prefix {p['prefix9']:,.1f} s, degree 9 {p['deg9']:,.1f} s, "
                  f"peak RSS {p['peak_rss_gib']:.1f} GiB (cgroup {p['cgroup_peak_gib']:.1f}), heartbeat {p['heartbeat']}."]
        L += ['', '| probe degree | wall (s) |', '|--:|--:|'] + [f'| {d} | {v:,.1f} |' for d, v in sorted(p['by_degree'].items())]
    k = o['peak']
    L += ['', '## Peak at the degree-11 batch, GiB', '',
          f"M44 peak RSS {k['m44_rss_gib']:.1f}, degree-10 live {k['live10_gib']:.1f}, the rest {k['nonbatch_gib']:.1f} "
          f"over {k['pairs_low']:,} pending pairs ({k['bytes_per_pair']:.0f} B a pair, an upper bound). Degree-11 live "
          f"{k['live11_gib']:.1f} = degree 10 x {k['entry_growth']:.2f} entries x {k['per_entry_step']:.2f} per-entry "
          f"step x {k['tree_live']:.2f} tree. Pairs {k['pairs_low']:,} to {k['pairs_high']:,.0f}: "
          f"peak **{k['low_gib']:.0f}-{k['high_gib']:.0f} GiB**."]
    return '\n'.join(L) + '\n'


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('batches', nargs='?', default=HERE / 'batches.json', type=pathlib.Path)
    p.add_argument('--markdown', action='store_true')
    a = p.parse_args()
    o = model(json.loads(a.batches.read_text()))
    print(markdown(o) if a.markdown else json.dumps(o, indent=1, default=str))


if __name__ == '__main__':
    main()
