"""Validate every attempt and report paired RSS ratios by fixture."""
from pathlib import Path
from statistics import median
import sys

from collect import ORDERS, ROWS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def summarize(path):
    ref = {r['id']: r for r in iter_jsonl(HERE.parent / '1939-width/runs.jsonl.gz')}
    rows = list(iter_jsonl(path))
    expected = [(i, name, arm) for i, order in enumerate(ORDERS) for name in ROWS for arm in order]
    if [(r['rep'], r['id'], r['arm']) for r in rows] != expected:
        raise ValueError("wrong attempts or order")
    print("Case | keys | tiny spills | stock MiB | guard MiB | guard/stock | range | tiny/stock")
    for name in ROWS:
        results = {}
        counts = {}
        for r in rows:
            if r['id'] != name:
                continue
            if any(r[k] != ref[name][k] for k in ('n', 'digest', 'basis_sha256')):
                raise ValueError(f"{name}: mismatch with #1939")
            arm = r['arm']
            pair = (r['words'], r['full'])
            if r['peak'] <= 0 or counts.setdefault(arm, pair) != pair:
                raise ValueError(f"{name}: invalid RSS or unstable key counts")
            results.setdefault(arm, []).append(r['peak'])
        keys = counts['stock'][1]
        if not (counts['stock'][0] == 0 and counts['guard'] == (keys, 0)
                and min(counts['tiny']) > 0 and sum(counts['tiny']) == keys):
            raise ValueError(f"{name}: invalid packing counts {counts}")
        def ratios(arm):
            return [a / b for a, b in zip(results[arm], results['stock'])]
        guard = ratios('guard')
        print(f"{name} | {keys:,} | {counts['tiny'][1]:,} | "
              f"{median(results['stock']) / 2**20:.2f} | {median(results['guard']) / 2**20:.2f} | "
              f"{median(guard):.3f} | {min(guard):.3f}–{max(guard):.3f} | {median(ratios('tiny')):.3f}")
    print('SHA-256:', sha256_file(path))


if __name__ == "__main__":
    summarize(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'runs.jsonl.gz')
