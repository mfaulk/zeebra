"""Validate the full H6 record before printing one line per paired comparison."""
from pathlib import Path
from statistics import median
import sys

from collect import ORDERS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def check(rows):
    pins = dict(line.split() for line in (HERE / 'pins.txt').read_text().splitlines())
    schedule = [(rep, name, arm) for rep, order in enumerate(ORDERS)
                for name in pins for arm in order]
    if [(r['rep'], r['name'], r['arm']) for r in rows] != schedule:
        raise ValueError('missing, reordered or duplicate attempts')
    if len({r['commit'] for r in rows}) != 1:
        raise ValueError('multiple probe revisions')
    table = []
    for name, pin in pins.items():
        peaks = {arm: [] for arm in ORDERS[0]}
        counts = {}
        bases = set()
        for r in rows:
            if r['name'] != name:
                continue
            if r['pin'] != pin or r['checked'] != (r['rep'] == 0):
                raise ValueError(f'{name}: wrong matrix pin or missing verification')
            arm = r['arm']
            bases.add(r['basis'])
            peaks[arm].append(r['peak'])
            count = r['words'], r['full']
            if r['peak'] <= 0 or min(count) < 0 or counts.setdefault(arm, count) != count:
                raise ValueError(f'{name}: invalid peak or inconsistent key counts')
        if len(bases) != 1 or len(bases.pop()) != 64:
            raise ValueError(f'{name}: basis drift')
        keys = counts['stock'][1]
        if (counts['stock'][0] or not keys or counts['guard'] != (keys, 0)
                or min(counts['tiny']) == 0
                or any(sum(pair) != keys for pair in counts.values())):
            raise ValueError(f'{name}: inconsistent key domains {counts}')
        stock = peaks['stock']
        ratios = [g/s for g, s in zip(peaks['guard'], stock)]
        tiny = median(t/s for t, s in zip(peaks['tiny'], stock))
        table.append(f"| {name} | {keys} | {counts['guard'][1]} | {counts['tiny'][1]} | "
                     f"{median(stock)/2**20:.2f} | {median(peaks['guard'])/2**20:.2f} | "
                     f"{median(ratios):.3f} | {min(ratios):.3f}–{max(ratios):.3f} | {tiny:.3f} |")
    return table


if __name__ == '__main__':
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz'
    rows = list(iter_jsonl(path))
    print(*check(rows), sep='\n')
    print(len(rows), rows[0]['commit'], sha256_file(path))
