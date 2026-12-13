#!/usr/bin/env python3
"""Read only the named public controls. Never open M34's sealed cohorts."""
from collections import Counter, defaultdict
from pathlib import Path
from statistics import median
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
from research_records import iter_jsonl
from online_dispatch import WORKERS, regret, summarize


def records(name):
    return iter_jsonl(ROOT / 'research' / (name + '.jsonl.gz'))


def report(label, rows, *, one_forced=False):
    """Historical paired reads. No invented costs for missing or differently capped arms."""
    pairs = defaultdict(dict)
    digests = {}
    stops = Counter()
    for name, w, rep, arm, seconds, digest in rows:
        if w not in WORKERS or arm not in ('adaptive', 'sig', 'f4'):
            continue
        key = name, w, rep
        if arm in pairs[key]:
            raise ValueError(f'duplicate {label} {key} {arm}')
        if seconds is None:
            stops[arm] += 1
        elif not digest or digests.setdefault(name, digest) != digest:
            raise ValueError(f'basis disagreement {label} {name}')
        pairs[key][arm] = seconds
    if not stops and all(t < 0.3 for group in pairs.values() for a, t in group.items() if a != 'adaptive'):
        print(f'| {label} | {len({(row, w) for row, w, _ in pairs})} | 0 | – | – | – | 0 | 0 | below 0.3 s |')
        return
    ratios = defaultdict(list)
    band = set()
    unpaired = 0
    for (name, w, _), group in pairs.items():
        forced = [group.get(arm) for arm in ('sig', 'f4') if group.get(arm)]
        if not group.get('adaptive') or not forced or (not one_forced and len(group) != 3):
            unpaired += 1
            continue
        best = min(forced)
        ratios[name, w].append(group['adaptive'] / best)
        if 1 <= best <= 300:
            band.add(name)
    cells = {k: median(v) for k, v in ratios.items()}
    worst = max(cells, key=cells.get)
    stats = regret(ratios)
    counts = '/'.join(map(str, stats['over']))
    print(f'| {label} | {len(cells)} | {len(band)} | {stats["gm"]:.3f} | '
          f'{cells[worst]:.3f} | {counts} | {sum(stops.values())} | {unpaired} | '
          f'`{worst[0]}` at {worst[1]} |')


def panel():
    for r in records('1805-r-adoption/records'):
        if r['label'].startswith(('m42-adoption-r-main-w', 'm42-adoption-r-poseidon2-w')):
            if r['flagged'] or not r['complete']:
                raise ValueError('invalid panel pair')
            arm = 'adaptive' if r['arm'] == 'dispatcher' else r['arm']
            yield r['instance'], r['workers'], r['rep'], arm, r['clock_ns']/1e9, r['digest']


def grid(path, family):
    interrupted = False
    for r in records(path):
        if path.endswith('/bilinear') and r['row'] == 'bilinear-7x7-s3-m17-d150':
            # Distinct caps and overlapping repetition IDs. Use only the restart.
            if r['kind'] == 'failed':
                interrupted = True
            if not interrupted:
                continue
        if r['kind'] != 'attempt' or r.get('set') not in ('heldout', 'heldout2', None):
            continue
        row = r['row']
        if row.startswith(('ks-', 'minrank-ks-')):
            group = 'ks'
        elif row.startswith('minrank-sm-'):
            group = 'sm'
        elif row.startswith('bilinear-'):
            group = 'sparse' if '-d' in row else 'dense'
        else:
            continue
        if group != family:
            continue
        name = row if '@' in row else row + '@' + r['field']
        # These instruments retain equality flags instead of SHA-256 values.
        ok = r['same_basis'] is True and r['vanishes_at_point'] is not False
        if r['status'] not in ('stopped', 'complete'):
            raise ValueError(f'unexpected grid outcome {r["status"]}')
        seconds = r['wall_s'] if r['status'] == 'complete' else None
        yield name, r['workers'], r['rep'], r['arm'], seconds, ok


def poseidon():
    for r in records('1878-poseidon2-koalabear/heldout'):
        a = r['reply']
        yield a['id'], r['workers'], r['rep'], r['arm'], a['call_ns']/1e9, a['basis_sha256']


def later(family):
    for r in records('1878-frontier-routes/head'):
        if r['family'] == family:
            yield r['row'], r['workers'], r['rep'], r['arm'], r['wall_s'], r['basis_sha256']


def air():
    # Only repetition zero was scheduled on all three routes before #1906.
    pairs = defaultdict(dict)
    for r in records('1878-frontier-routes/catalog'):
        if r['family'] != 'air-chain' or r['rep'] or r['arm'] not in ('adaptive', 'sig', 'f4'):
            continue
        if r['arm'] == 'f4':
            if r['status'] != 'complete' or not r['basis_sha256']:
                raise ValueError('missing AIR control')
        elif r['status'] != 'stopped' or 'TimeBudgetExceeded' not in r['error']:
            raise ValueError('unexpected AIR result')
        pairs[r['row'], r['workers']][r['arm']] = r['wall_s']
    if len(pairs) != 4 or any(len(pair) != 3 for pair in pairs.values()):
        raise ValueError('incomplete AIR pairs')
    print('AIR before #1906, dispatcher:', summarize(
        [(name, w, 120, 600, True, pair['f4']) for (name, w), pair in pairs.items()]))


def main():
    print('| Read | Cells | Band rows | GM | Worst | >1.10/2/10 | Stops | Unpaired | Worst row |')
    print('|---|---:|---:|---:|---:|---|---:|---:|---|')
    report('M42 panel', panel(), one_forced=True)
    for family in ('ks', 'sm', 'dense', 'sparse'):
        report('1850 ' + family, grid('1850-minrank-dispatch/runs', family))
    report('1858 sparse', grid('1858-sparse-bilinear/runs', 'sparse'))
    report('1878 held out', poseidon())
    report('1878 later', later('poseidon2-koalabear'))
    report('AIR vs F4 only', later('air-chain'), one_forced=True)
    for family in ('ks', 'sparse'):
        report('frontier ' + family, grid('1878-frontier-routes/bilinear', family))
    guards = {(r['instance'], r['workers']) for r in records('1805-r-adoption/records')
              if 'guard' in r['label']}
    print(f'\nGuards without a forced pair: {len(guards)} cells.')
    air()
    for r in records('1855-grobx-air-chain/routes-basis'):
        if r['label'] in ('orig-adaptive-w16-wall60', 'chain1-f4-w16'):
            print(r['label'], r['status'], r['call_ns']/1e9)


if __name__ == '__main__':
    main()
