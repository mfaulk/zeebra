#!/usr/bin/env python3
"""#1584: runs of 4 to 7, a segmented pivot's per-run overhead, and the bound they leave.

    table.py records.jsonl[.gz] [research/1438-sparse-arm-runs/records-z0.jsonl.gz]

Counts only. With #1438's records, also checks that every basis digest and every sparse-arm run
bucket is the one #1438 counted on the same rows.
"""
import gzip
import json
import sys

ROWS = ['eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-12-s0', 'noon-9']
FAMILY = {'eco-13': 'Eco', 'katsura-12': 'Katsura', 'gen-chandrasekhar-h-12': 'Chandrasekhar-H',
          'mq-full-12-s0': 'dense MQ', 'noon-9': 'Noon'}
BUCKETS = [1, 2, 3, 4, 8, 16, 32, 64]

# The sparse arm's share of the call, shipped loop, one worker, 2^31 - 1: #1414's `arms` medians
# at 942bd421 (m37-lane-conversion-count.md §4). MQ-12 was not timed; MQ-11's share stands in.
# Noon-9 runs no lane batch.
SHARE = {'eco-13': 0.580, 'katsura-12': 0.411, 'gen-chandrasekhar-h-12': 0.339,
         'mq-full-12-s0': 0.032, 'noon-9': 0.0}
SHARE_NOTE = {'mq-full-12-s0': ' (MQ-11)'}

# Instruction model of the layout (note §2): the shipped scalar step, one four-column AVX2 step
# (cell load, widening value load, the shipped step's 7 other ops, store), the fixed cost of a
# segment (header load, length split, two address ops, segment-loop control, tail test and branch)
# and of an application that has a segment (segment-loop setup, multiplier and bound broadcast).
STEP, VECTOR, SEGMENT, APPLICATION = 12, 10, 8, 4
SPEEDUP = 2.0       # the go rule's assumption for the runs it speeds up
GO = 1.10
S_RATIOS = [1.00, 1.25]  # S's per-entry ratio: the shipped loop, and S's step-1 pass mark


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def pct(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else '–'


def seg(c, kind):
    """One `segments_*` count as a dict, with the derived totals."""
    k = f'segments_{kind}'
    d = {name: c[f'{k}_{name}'] for name in
         ('pivots', 'segmented', 'entries', 'runs_from_8', 'entries_from_8', 'vector_steps',
          'tail_entries')}
    d['short'] = [c[f'{k}_runs_of_{n}'] for n in (4, 5, 6, 7)]
    d['short_runs'] = sum(d['short'])
    d['short_entries'] = sum(n * r for n, r in zip((4, 5, 6, 7), d['short']))
    d['segments'] = d['short_runs'] + d['runs_from_8']
    d['remainder'] = d['entries'] - d['short_entries'] - d['entries_from_8']
    return d


def bytes_of(d):
    """Heap bytes now (a u32 column and a u32 value an entry) and segmented (remainder as now, a
    u32 value a segment entry, an 8-byte header a segment)."""
    now = 8 * d['entries']
    segmented = 8 * d['remainder'] + 4 * (d['entries'] - d['remainder']) + 8 * d['segments']
    return now, segmented


def bound(s, r, products, entries, segments, applications):
    """The call's speedup on top of S (per-entry ratio r on the sparse arm, share s of the call)
    when `entries` go SPEEDUP times faster and the layout pays its counted overhead."""
    if not products or not s:
        return 1.0
    t_s = 1 - s + s / r
    gain = (s / r) * (entries / products) * (1 - 1 / SPEEDUP)
    cost = s * (SEGMENT * segments + APPLICATION * applications) / (STEP * products)
    return t_s / (t_s - gain + cost)


def break_even(s, r, products, entries, segments, applications):
    """Instructions a segment may cost before the bound falls to GO; None if it is under GO free."""
    if not products or not s or not segments:
        return None
    t_s = 1 - s + s / r
    room = (s / r) * (entries / products) * (1 - 1 / SPEEDUP) - t_s * (1 - 1 / GO)
    h = (room * STEP * products / s - APPLICATION * applications) / segments
    return h if h > 0 else None


def main():
    rows = {}
    for r in load(sys.argv[1]):
        assert r['status'] == 'complete', r['id']
        assert r['route'] == 'Signature' and r['workers'] == 1, r['id']
        c = r['lane_census']
        assert c['dense_products'] + c['sparse_products'] == c['lane_products'], r['id']
        a = seg(c, 'applied')
        assert a['pivots'] == c['sparse_applications'], r['id']
        assert a['entries'] == c['sparse_products'], r['id']
        runs = [c[f'sparse_run_products_from_{b}'] for b in BUCKETS]
        assert a['short_entries'] == runs[3] and a['entries_from_8'] == sum(runs[4:]), r['id']
        assert 4 * a['vector_steps'] + a['tail_entries'] == a['entries'] - a['remainder'], r['id']
        rows[r['id'].split('@')[0]] = r
    assert sorted(rows) == sorted(ROWS), sorted(rows)
    if len(sys.argv) > 2:
        seen = set()
        for z in load(sys.argv[2]):
            row, field = z['id'].split('@')
            if field != 'm31' or row not in rows:
                continue
            mine = rows[row]
            assert z['basis_sha256'] == mine['basis_sha256'], f'{row}: basis differs from #1438'
            for b in BUCKETS:
                for key in (f'sparse_runs_from_{b}', f'sparse_run_products_from_{b}'):
                    assert z['lane_census'][key] == mine['lane_census'][key], (row, key)
            seen.add(row)
        assert seen == set(rows), sorted(set(rows) - seen)
        print(f'Every basis digest and sparse-arm run bucket is #1438\'s ({len(seen)} rows).')

    print('\n## 1. Runs per pivot\n')
    print('Per stored pivot: each sparse pivot once in every batch that applies it. Shares: of the'
          ' sparse arm\'s products, so weighted by application.\n')
    print('| Row | Sparse applications | Stored pivots | Entries a pivot | Runs 4–7 a pivot |'
          ' Entries in them | Runs ≥ 8 a pivot | Entries in them | Remainder a pivot |'
          ' 4–7, of products | ≥ 8, of products | Remainder, of products |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for row in ROWS:
        c = rows[row]['lane_census']
        a, s = seg(c, 'applied'), seg(c, 'stored')
        if not a['pivots']:
            print(f'| {row} | 0 | 0 |' + ' – |' * 9)
            continue
        n = s['pivots']
        print(f"| {row} | {a['pivots']:,} | {n:,} | {s['entries'] / n:.1f} |"
              f" {s['short_runs'] / n:.2f} | {s['short_entries'] / n:.1f} |"
              f" {s['runs_from_8'] / n:.2f} | {s['entries_from_8'] / n:.1f} |"
              f" {s['remainder'] / n:.1f} | {pct(a['short_entries'], a['entries'])} |"
              f" {pct(a['entries_from_8'], a['entries'])} | {pct(a['remainder'], a['entries'])} |")

    print('\n## 2. The per-run overhead of a segmented pivot\n')
    print(f'Per sparse-arm application unless stated. Instructions: {STEP} a scalar step,'
          f' {VECTOR} a four-column step, {SEGMENT} a segment, {APPLICATION} an application with'
          ' a segment.\n')
    print('| Row | Headers read an application | Segments per 100 products | Runs of 4 / 5 / 6 / 7 |'
          ' Entries changing form | Left in scalar tails | Bytes a stored pivot, now → segmented |'
          ' Bytes read an application | Runs 4–7, instructions segmented ÷ scalar |'
          ' All segments, the same |')
    print('|---|---:|---:|---|---:|---:|---|---:|---:|---:|')
    for row in ROWS:
        c = rows[row]['lane_census']
        a, s = seg(c, 'applied'), seg(c, 'stored')
        if not a['pivots']:
            print(f'| {row} |' + ' – |' * 9)
            continue
        mix = ' / '.join(pct(k, a['short_runs']) for k in a['short'])
        now, segmented = bytes_of(s)
        now_a, seg_a = bytes_of(a)
        short_scalar = STEP * a['short_entries']
        short_layout = (VECTOR * a['short_runs'] + STEP * (a['short_entries'] - 4 * a['short_runs'])
                        + SEGMENT * a['short_runs'])
        all_entries = a['entries'] - a['remainder']
        all_layout = (VECTOR * a['vector_steps'] + STEP * a['tail_entries']
                      + SEGMENT * a['segments'] + APPLICATION * a['segmented'])
        print(f"| {row} | {a['segments'] / a['pivots']:.2f} |"
              f" {100 * a['segments'] / a['entries']:.1f} | {mix} |"
              f" {pct(4 * a['vector_steps'], a['entries'])} |"
              f" {pct(a['tail_entries'], a['entries'])} |"
              f" {now / s['pivots']:,.0f} → {segmented / s['pivots']:,.0f}"
              f" ({100 * (segmented / now - 1):+.1f}%) | {100 * (seg_a / now_a - 1):+.1f}% |"
              f" {short_layout / short_scalar:.2f} |"
              f" {all_layout / (STEP * all_entries):.2f} |")

    print('\n## 3. The bound, on top of S\n')
    print(f'The call\'s speedup if the runs named go {SPEEDUP:g}× faster than S\'s step and the'
          f' layout pays its counted overhead. r is S\'s per-entry ratio on the sparse arm. Break-'
          f'even: the instructions a segment may cost before the bound falls to {GO:.2f}×'
          ' ("–": under it at no cost).\n')
    head = ['Row', 'Sparse arm, of the call']
    for r in S_RATIOS:
        if r != 1:
            head.append(f'r = {r:.2f}: sparse arm with S on')
        head += [f'r = {r:.2f}: 4–7, no overhead', f'r = {r:.2f}: 4–7, counted',
                 f'r = {r:.2f}: break-even', f'r = {r:.2f}: all ≥ 4, counted']
    print('| ' + ' | '.join(head) + ' |')
    print('|---|' + '---:|' * (len(head) - 1))
    passing = {r: [] for r in S_RATIOS}
    passing_all = {r: [] for r in S_RATIOS}
    for row in ROWS:
        c = rows[row]['lane_census']
        a = seg(c, 'applied')
        share = SHARE[row]
        cells = [f'{100 * share:.1f}%{SHARE_NOTE.get(row, "")}']
        for r in S_RATIOS:
            if r != 1:
                cells.append(f'{100 * (share / r) / (1 - share + share / r):.1f}%')
            p = a['entries']
            free = bound(share, r, p, a['short_entries'], 0, 0)
            counted = bound(share, r, p, a['short_entries'], a['short_runs'], a['segmented'])
            h = break_even(share, r, p, a['short_entries'], a['short_runs'], a['segmented'])
            every = bound(share, r, p, a['entries'] - a['remainder'], a['segments'],
                          a['segmented'])
            if counted >= GO:
                passing[r].append(FAMILY[row])
            if every >= GO:
                passing_all[r].append(FAMILY[row])
            mark = '**' if counted >= GO else ''
            cells += [f'{free:.3f}×', f'{mark}{counted:.3f}×{mark}',
                      '–' if h is None else f'{h:.1f}', f'{every:.3f}×']
        print(f'| {row} | ' + ' | '.join(cells) + ' |')
    for r in S_RATIOS:
        met = len(passing[r]) >= 2
        print(f'\nGo rule at r = {r:.2f} (≥ {GO:.2f}× on two families, runs of 4–7 at'
              f' {SPEEDUP:g}×, counted overhead): passing: {", ".join(passing[r]) or "none"};'
              f' {"met" if met else "not met"}. Every run of 4 or more at {SPEEDUP:g}×, not the'
              f' rule: passing: {", ".join(passing_all[r]) or "none"}.')


if __name__ == '__main__':
    main()
