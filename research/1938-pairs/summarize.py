"""Check selection order, accounting and references on every arm."""
from pathlib import Path
from statistics import median
import sys

from collect import ARMS, ROWS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def check(history):
    remaining = 0
    for b in history:
        remaining += b['pushes'] - b['pops']
        if not (0 <= remaining == b['remaining'] <= b['capacity'] and
                0 < len(b['selected']) <= b['pops'] and b['moves'] >= 0 and
                all(d >= 0 and 0 <= i < j for d, i, j in b['selected'])):
            raise ValueError('invalid batch')
    if not history or len({b['size'] for b in history}) != 1:
        raise ValueError('missing batches or inconsistent entry sizes')


def summarize(path):
    refs = {r['id']: r for r in iter_jsonl(HERE.parent / '1939-width/runs.jsonl.gz')}
    records = list(iter_jsonl(path))
    expected = [(rep, name, arm) for rep in range(5) for name in ROWS
                if rep or name != 'cyclic-7@m31' for arm in ARMS[::1 if rep % 2 == 0 else -1]]
    if [(r['rep'], r['id'], r['arm']) for r in records] != expected:
        raise ValueError('unexpected rows or order')
    for r in records:
        if any(r[k] != refs[r['id']][k] for k in ('n', 'digest', 'basis_sha256')):
            raise ValueError(f"{r['id']} disagrees with #1939")
        if r['rep'] and min(r['peak'], r['ns']) <= 0:
            raise ValueError('missing RSS or clock')
    for name in ROWS:
        group = [r for r in records if r['id'] == name]
        print(name)
        traces = [r['history'] for r in group if not r['rep']]
        for h in traces:
            check(h)
            size = h[0]['size']
            cap = max(b['capacity'] for b in h)
            peak = max(size*b['capacity'] + b['lead_bytes'] for b in h)
            moves = sum(b['moves'] for b in h)
            print(f"batches={len(h)} selected={sum(len(b['selected']) for b in h)} "
                  f"size={size} cap={cap} moves={moves} move_bytes={size*moves} heap={cap*size} "
                  f"with_leads={peak}")
        if traces:
            if not (traces[0][0]['size'] > traces[1][0]['size'] == 48 and
                    all(b['lead_bytes'] == 0 for b in traces[0]) and
                    all(b['lead_bytes'] > 0 for b in traces[1])):
                raise ValueError('wrong heap representation')
            def trajectory(h):
                return [[b[k] for k in ('selected', 'remaining', 'pushes', 'pops', 'moves')] for b in h]
            if trajectory(traces[0]) != trajectory(traces[1]):
                raise ValueError(f'{name}: selection or heap trajectory changed')
        for key, unit, label in (('peak', 2**20, 'MiB'), ('ns', 1e9, 'seconds')):
            a, b = [[r[key]/unit for r in group if r['rep'] and r['arm'] == arm] for arm in ARMS]
            ratios = [y/x for x, y in zip(a, b)]
            print(f'{label}: {median(a):.3f} {median(b):.3f} paired {median(ratios):.3f} '
                  f'({min(ratios):.3f}–{max(ratios):.3f})')
    print('SHA-256:', sha256_file(path))


if __name__ == '__main__':
    summarize(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz')
