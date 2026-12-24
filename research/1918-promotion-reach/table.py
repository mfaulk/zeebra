#!/usr/bin/env python3
"""Render #1918's tables from its records.

    table.py records.jsonl.gz

A record is one line of `signature_promotion_reach <KxL> --workers W`: one per batch the parallel
cascade gave up (`"record": "batch"`), then one for the run. Counts only.
"""
import gzip
import json
import sys

# The worker count the tables read; the other runs are held against it in the last table.
WORKERS = 8
# What a batch record says about the run and not about the batch.
RUN_KEYS = ('workers_asked', 'team')


def share(part, whole):
    """A percentage to one place, rounded half up, in integer arithmetic."""
    if whole == 0:
        return '-'
    thousandths = (part * 2000 + whole) // (2 * whole)
    return f'{thousandths // 10}.{thousandths % 10}%'


def name(system):
    return system.removeprefix('bilinear-').removesuffix('-s1@babybear')


def total(batches, key):
    return sum(b[key] for b in batches)


def rows_of(b):
    return b['targets'] + b['promoted']


def check(b):
    """The identities a batch record holds by construction."""
    waves = b['waves']
    assert len(waves) == b['depth'], b
    assert sum(w[0] for w in waves) == b['promoted'], b
    assert sum(w[1] for w in waves) == b['promoted_elements'], b
    assert sum(w[2] for w in waves) == b['reached_targets'], b
    assert sum(w[3] for w in waves) == b['reached_products'], b
    assert sum(b['triggers']) == b['promoted'], b
    assert sum(b['escapes']) == b['escaped'], b
    assert b['reached_targets'] + b['over_reach'] == b['foreseen_targets'] + b['escaped'], b
    assert b['changed_products'] <= b['reached_products'] or b['changed_unreached'] > 0, b
    assert b['reached_products'] <= b['pass_products'], b


def set_table(runs):
    lines = ['| Row | Batches given up | Rows (promoted) | Pass products | Reached rows, share '
             '| Foreseen rows, share | Foreseen ⊇ reached | Escaped | Over-reach '
             '| A build keeps | Before the first promoted element |',
             '|---|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|']
    for system, batches in runs:
        products = total(batches, 'pass_products')
        promoted = total(batches, 'promoted')
        reached = total(batches, 'reached_targets') + promoted
        foreseen = total(batches, 'foreseen_targets') + promoted
        escaped = total(batches, 'escaped')
        superset = 'yes' if escaped == 0 else f'no, in {sum(b["escaped"] > 0 for b in batches)}'
        kept = products - total(batches, 'foreseen_products')
        lines.append(
            f"| {name(system)} | {len(batches)} | {sum(map(rows_of, batches)):,} ({promoted:,}) "
            f"| {products:,} | {reached:,}, {share(total(batches, 'reached_products'), products)} "
            f"| {foreseen:,}, {share(total(batches, 'foreseen_products'), products)} "
            f"| {superset} | {escaped:,} | {total(batches, 'over_reach'):,} "
            f"| {share(kept, products)} | {share(total(batches, 'prefix_products'), products)} |")
    return lines


def equality_table(runs):
    lines = ['| Row | Targets | Unreached | Unreached that differ | Reached | Reached that differ '
             '| Their rows and the promoted, share | Frontier | Frontier misses '
             '| Replay mismatches |',
             '|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for system, batches in runs:
        targets = total(batches, 'targets')
        reached = total(batches, 'reached_targets')
        products = total(batches, 'pass_products')
        lines.append(
            f"| {name(system)} | {targets:,} | {targets - reached:,} "
            f"| {total(batches, 'changed_unreached'):,} | {reached:,} "
            f"| {reached - total(batches, 'reached_unchanged'):,} "
            f"| {share(total(batches, 'changed_products'), products)} "
            f"| {total(batches, 'frontier_targets'):,} | {total(batches, 'frontier_misses'):,} "
            f"| {total(batches, 'replay_mismatches'):,} |")
    return lines


def depth_table(runs):
    lines = ['| Row | Batches by depth | Largest batch: degree, share of the pass '
             '| Its rows (promoted) | Its depth | Promoted by trigger: unreached target '
             '/ reached target / promoted row | Pass products in batches of depth 1 / 2 / more |',
             '|---|---|---|--:|--:|---|---|']
    for system, batches in runs:
        products = total(batches, 'pass_products')
        by_depth = {}
        for b in batches:
            by_depth[b['depth']] = by_depth.get(b['depth'], 0) + 1
        spread = ', '.join(f'{d}: {n}' for d, n in sorted(by_depth.items()))
        top = max(batches, key=lambda b: b['pass_products'])
        bands = [sum(b['pass_products'] for b in batches if low <= b['depth'] <= high)
                 for low, high in ((1, 1), (2, 2), (3, 1 << 30))]
        lines.append(
            f"| {name(system)} | {spread} | {top['degree']}, {share(top['pass_products'], products)} "
            f"| {rows_of(top):,} ({top['promoted']:,}) | {top['depth']} "
            f"| {' / '.join(f'{n:,}' for n in top['triggers'])} "
            f"| {' / '.join(share(band, products) for band in bands)} |")
    return lines


def batch_table(batches):
    lines = ['| Batch | Degree | Targets | Promoted (elements) | Pass products | Depth '
             '| Triggers | Reached targets, share | Foreseen targets | Foreseen promoted, right '
             '| Escaped | Over-reach | Changed targets, share | Unreached that differ '
             '| Frontier, misses | Prefix targets, share |',
             '|--:|--:|--:|--:|--:|--:|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|']
    for b in batches:
        products = b['pass_products']
        lines.append(
            f"| {b['batch']} | {b['degree']} | {b['targets']:,} "
            f"| {b['promoted']:,} ({b['promoted_elements']:,}) | {products:,} | {b['depth']} "
            f"| {' / '.join(str(n) for n in b['triggers'])} "
            f"| {b['reached_targets']:,}, {share(b['reached_products'], products)} "
            f"| {b['foreseen_targets']:,} "
            f"| {b['foreseen_promoted']:,}, {b['foreseen_promoted_right']:,} "
            f"| {b['escaped']:,} | {b['over_reach']:,} "
            f"| {b['changed_targets']:,}, {share(b['changed_products'], products)} "
            f"| {b['changed_unreached']:,} "
            f"| {b['frontier_targets']:,}, {b['frontier_misses']:,} "
            f"| {b['prefix_targets']:,}, {share(b['prefix_products'], products)} |")
    return lines


def wave_table(batch):
    lines = ['| Wave | Promoted rows (elements) | Reached targets | Share of the batch |',
             '|--:|--:|--:|--:|']
    for k, (promoted, elements, targets, products) in enumerate(batch['waves'], start=1):
        lines.append(f"| {k} | {promoted:,} ({elements:,}) | {targets:,} "
                     f"| {share(products, batch['pass_products'])} |")
    return lines


def worker_table(runs):
    lines = ['| Row | Workers read | Batch records equal to the 8-worker run, team apart |',
             '|---|---|---|']
    systems = sorted({system for system, _ in runs}, key=lambda s: [r[0] for r in runs].index(s))
    for system in systems:
        by_workers = {w: batches for (s, w), batches in runs.items() if s == system}
        strip = lambda batches: [{k: v for k, v in b.items() if k not in RUN_KEYS} for b in batches]
        base = strip(by_workers[WORKERS])
        others = sorted(w for w in by_workers if w != WORKERS)
        equal = all(strip(by_workers[w]) == base for w in others)
        lines.append(f"| {name(system)} | {', '.join(map(str, sorted(by_workers)))} "
                     f"| {'yes' if equal else 'NO'}{'' if others else ' (one run)'} |")
    return lines


def main():
    runs = {}
    with gzip.open(sys.argv[1], 'rt') as source:
        records = [json.loads(line) for line in source if line.strip()]
    order = []
    for r in records:
        key = (r['system'], r['workers_asked'])
        if r['record'] == 'batch':
            check(r)
            runs.setdefault(key, []).append(r)
        else:
            assert r['batches_abandoned'] == len(runs.get(key, [])), r
            assert r['cascade'] == 'Some(Parallel)' and r['workers'] == r['workers_asked'], r
            order.append(key)
    assert sorted(order) == sorted(runs), 'every run has its closing line'
    read = [(system, runs[(system, w)]) for system, w in order if w == WORKERS]

    print("Every share is of the serial pass's multiply-accumulates, and the share of a set of "
          "targets counts the promoted rows' with it. Rows are targets and promoted rows.\n")
    print(f'## The reached set, foreseen and shown ({WORKERS} workers)\n')
    print('\n'.join(set_table(read)))
    print('\n## Whether a row ends as the cascade left it\n')
    print('\n'.join(equality_table(read)))
    print('\n## Promotion depth\n')
    print('\n'.join(depth_table(read)))
    print('\n## The same counts at other worker counts\n')
    print('\n'.join(worker_table({key: runs[key] for key in order})))
    for system, batches in read:
        print(f'\n## {name(system)}, batch by batch\n')
        print('\n'.join(batch_table(batches)))
        top = max(batches, key=lambda b: b['pass_products'])
        print(f"\nWaves of its largest batch, degree {top['degree']}:\n")
        print('\n'.join(wave_table(top)))


if __name__ == '__main__':
    main()
