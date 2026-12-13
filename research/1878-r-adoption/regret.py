#!/usr/bin/env python3
"""Tables of M43 R's bench-host regret read (#1878).

    regret.py records.jsonl.gz > tables.md

The records are `research/1843-l-adoption/tables.py extract`'s, one line an attempt. A sample is
an attempt whose reply is `complete` and that the job's mode did not flag; the clock is `call_ns`.
*Regret* is a dispatcher arm over the fastest forced route of the same row and worker count: the
forced arm (`sig`, `f4`) with the smaller median. The ratio is paired by repetition inside a job
where the two arms share one (`tools/bench_stats.py`), and is median over median, marked `ᵐ`,
where they do not.
"""
import collections
import gzip
import json
import pathlib
import statistics
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
sys.path.insert(0, str(HERE.parent / '1843-l-adoption'))
import bench_stats as bs  # noqa: E402
import tables as lk  # noqa: E402

FORCED = ('sig', 'f4', 'sig-bound')
DISPATCHED = ('default', 'linear', 'bilinear', 'rules')
BOUND = 1.10
GUARD = 1.02


def seconds(rs):
    return statistics.median(r['clock_ns'] for r in rs) / 1e9 if rs else None


def show(value):
    return '–' if value is None else f'{value:.4f}' if value < 1 else f'{value:.2f}'


def wall(record):
    """The attempt's `--wall-s`; a per-row wall is the instance's `wall` in the job's manifest."""
    value = record['argv'][record['argv'].index('--wall-s') + 1]
    if value == '{wall}':
        manifest = json.loads((HERE / 'jobs' / f"{record['job']}.json").read_text())
        value = next(i for i in manifest['instances'] if i['name'] == record['instance'])['params']['wall']
    return str(value)


def pairs(cand, base):
    key = lambda r: f"{r['job']}:{r['rep']}"  # noqa: E731
    return bs.paired_ratios({key(r): r['clock_ns'] for r in cand}, {key(r): r['clock_ns'] for r in base})


def ratio(cand, base, seed):
    """(median ratio, text, pairs), paired where the arms share repetitions."""
    rs = pairs(cand, base)
    if rs:
        ci = bs.paired_ratio(rs, seed=seed)
        text = f'{ci.median:.3f} [{ci.lo:.3f}, {ci.hi:.3f}] ({len(rs)})' if len(rs) > 1 else f'{ci.median:.3f} (1)'
        return ci.median, text, len(rs)
    if cand and base:
        value = seconds(cand) / seconds(base)
        return value, f'{value:.3f}ᵐ', 0
    return None, '–', 0


def main():
    records = [json.loads(line) for line in gzip.open(sys.argv[1], 'rt')]
    print('# M43 R: tables of the bench-host regret read (#1878)\n')
    print('Written by `regret.py` from `records.jsonl.gz`; the note is '
          '[`docs/research/m43-r-adoption.md`](../../docs/research/m43-r-adoption.md). '
          'Zeebra `0fa5007c`, `--release`. Call seconds.\n')
    lk.jobs_table(records)
    cells = collections.defaultdict(list)
    for r in records:
        cells[(r['instance'], r['workers'], r['arm'])].append(r)
    kept = {k: [r for r in rs if r['complete'] and not r['flagged']] for k, rs in cells.items()}

    print('## 1. Cells\n')
    print('| Row | Workers | Arm | Kept / run | Call (s) | Peak GiB | Route | Not complete | Digest |')
    print('|---|--:|---|--:|--:|--:|---|---|---|')
    for (instance, workers, arm), rs in sorted(cells.items()):
        k = kept[(instance, workers, arm)]
        peak = [r['peak_bytes'] for r in k if r.get('peak_bytes')]
        other = collections.Counter(r['status'] if not r['complete'] else 'flagged'
                                    for r in rs if not (r['complete'] and not r['flagged']))
        print(f"| `{instance}` | {workers} | {arm} | {len(k)} / {len(rs)} | {show(seconds(k))} | "
              f"{f'{max(peak) / lk.GIB:.2f}' if peak else '–'} | "
              f"{', '.join(sorted({str(r.get('route')) for r in rs if r.get('route')})) or '–'} | "
              f"{', '.join(f'{n} {s}' for s, n in sorted(other.items())) or '–'} | "
              f"{', '.join(sorted({(r.get('digest') or '–')[:12] for r in k})) or '–'} |")

    print('\n## 2. Regret: a dispatcher arm over the fastest forced route\n')
    print('| Row | Workers | Fastest forced (s) | Other forced | Arm | Route | Call (s) | Regret [95% interval] (pairs) |')
    print('|---|--:|---|---|---|---|--:|---|')
    summary = collections.defaultdict(list)
    for instance, workers in sorted({k[:2] for k in cells}):
        forced = {arm: kept.get((instance, workers, arm), []) for arm in FORCED}
        done = {arm: seconds(rs) for arm, rs in forced.items() if rs}
        if not done:
            continue
        best = min(done, key=done.get)
        rest = []
        for arm in FORCED:
            if arm == best or (instance, workers, arm) not in cells:
                continue
            if arm in done:
                rest.append(f'{arm} {show(done[arm])}')
            else:
                walls = {wall(r) for r in cells[(instance, workers, arm)] if '--wall-s' in r['argv']}
                rest.append(f"{arm} not inside {'/'.join(sorted(walls))} s")
        for arm in DISPATCHED:
            rs = kept.get((instance, workers, arm))
            if rs is None:
                continue
            every = cells[(instance, workers, arm)]
            route = ', '.join(sorted({str(r.get('route')) for r in every if r.get('route')})) or '–'
            value, text, _ = ratio(rs, forced[best], f'{instance} {workers} {arm} {best}')
            if not rs:
                text = 'did not finish'
            summary[(arm, workers)].append((value, instance))
            print(f"| `{instance}` | {workers} | {best} {show(done[best])} | {'; '.join(rest) or '–'} | {arm} | "
                  f"{route} | {show(seconds(rs))} | {text} |")
    print('\n### Regret by arm and worker count\n')
    print(f'| Arm | Workers | Cells | Within {BOUND:.2f} | Did not finish | Worst | Worst cell |')
    print('|---|--:|--:|--:|--:|--:|---|')
    for (arm, workers), values in sorted(summary.items()):
        read = [(v, i) for v, i in values if v is not None]
        worst = max(read) if read else (None, '–')
        print(f"| {arm} | {workers} | {len(values)} | {sum(v <= BOUND for v, _ in read)} | "
              f"{len(values) - len(read)} | {f'{worst[0]:.3f}' if read else '–'} | `{worst[1]}` |")

    print('\n## 3. A rule over the default, paired by repetition inside a job\n')
    print('| Row | Workers | Arm ÷ default | Call: median [95% interval] (pairs) | min–max | Peak memory | Routes |')
    print('|---|--:|---|---|---|--:|---|')
    over = collections.defaultdict(list)
    for (instance, workers, arm), rs in sorted(kept.items()):
        base = kept.get((instance, workers, 'default'))
        if arm not in DISPATCHED or arm == 'default' or not base or not rs:
            continue
        value, text, n = ratio(rs, base, f'{instance} {workers} {arm} default')
        each = pairs(rs, base)
        key = lambda r: f"{r['job']}:{r['rep']}"  # noqa: E731
        peaks = bs.paired_ratios({key(r): r['peak_bytes'] for r in rs if r.get('peak_bytes')},
                                 {key(r): r['peak_bytes'] for r in base if r.get('peak_bytes')})
        routes = [', '.join(sorted({str(r.get('route')) for r in group if r.get('route')})) for group in (rs, base)]
        over[arm].append((value, instance, workers, routes[0] == routes[1]))
        print(f"| `{instance}` | {workers} | {arm} | {text} | "
              f"{f'{min(each):.3f}–{max(each):.3f}' if each else '–'} | "
              f"{f'{statistics.median(peaks):.3f}' if peaks else '–'} | "
              f"{routes[0] if routes[0] == routes[1] else f'{routes[0]} ÷ {routes[1]}'} |")
    print(f'\n### Cells whose route the rule leaves alone, against {GUARD:.2f}\n')
    for arm, values in sorted(over.items()):
        same = [(v, i, w) for v, i, w, unchanged in values if unchanged]
        if same:
            worst = max(same)
            print(f"- `{arm}`: {len(same)} cells, {sum(v > GUARD for v, _, _ in same)} over {GUARD:.2f}; "
                  f"median {statistics.median(v for v, _, _ in same):.3f}, "
                  f"largest {worst[0]:.3f} (`{worst[1]}` at {worst[2]}).")

    print('\n## 4. Digests\n')
    rows = collections.defaultdict(set)
    for r in records:
        if r['complete']:
            rows[r['instance']].add(r['digest'])
    one = sum(len(v) == 1 for v in rows.values())
    print(f'{len(rows)} rows completed an attempt; {one} returned one basis digest from every arm and count.')
    for instance, digests in sorted(rows.items()):
        if len(digests) != 1:
            print(f'- `{instance}`: {sorted(str(d) for d in digests)}')


if __name__ == '__main__':
    main()
