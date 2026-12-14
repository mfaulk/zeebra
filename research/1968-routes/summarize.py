"""Check all comparisons and replay the family-held-out decision."""
from collections import defaultdict
from pathlib import Path
from statistics import median
import sys

from collect import CAPS, FAMILIES, schedule

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'tools'))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def pinned():
    """Keep V's two fields and local fits separate."""
    cells = defaultdict(list)
    digests = defaultdict(set)
    for row in iter_jsonl(HERE.parent / '1845-v-adoption/records.jsonl.gz'):
        if not row['complete'] or row['flagged']:
            continue
        f = row['fglm']
        arm = row['arm']
        d = f['quotient_dimension']
        digests[row['instance']].add(row['digest'])
        if arm == 'flip':
            continue
        if f['route'] == 'Wiedemann':
            assert f['operators_built'] == f['wiedemann_attempts'] == 1
            rate = f['scalar_sequence_ns'] / ((2*d - 1) * f['operator_cells'])
        else:
            assert not f['wiedemann_attempts']
            rate = f['dependence_ns'] / f['span_row_operations']
        cells[d, row['workers'], arm, f['route']].append(rate)
    assert all(len(v) == 1 and all(v) for v in digests.values())
    for key, values in sorted(cells.items()):
        print(*key, len(values), round(median(values), 4))


def units(w):
    d, n, c = w['dimension'], w['variables'], w['last_cost']
    return (2*d - 1)*c, d*c, n*d*d, d**3/2, (n-1)*c*d/4


def predict(test, training):
    # Fit one effective throughput per stage per requested cap. The last
    # operator is common, and only successful runs price the scalar stages.
    rates = [[] for _ in range(5)]
    for w, c in training:
        times = [w['sequence_ns'], w['certificate_ns'], w['reconstruction_ns'],
                 c['classical_walk_ns'], max(0, c['operator_ns'] - w['operator_ns'])]
        for i, (time, work) in enumerate(zip(times, units(w))):
            if i == 3 or w['route'] == 'Wiedemann':
                rates[i].append(time / work)
    seq, cert, rec, walk, build = [median(r)*u for r, u in zip(rates, units(test))]
    return 'wiedemann' if seq + cert + rec < walk + build else 'classical'


def summarize(path):
    rows = list(iter_jsonl(path))
    print(len(rows), sha256_file(path))
    assert [(r['rep'], r['family'], r['name'], r['workers'], r['arm'])
            for r in rows] == list(schedule())
    assert len({r['commit'] for r in rows}) == 1
    cells = defaultdict(list)
    digests = defaultdict(set)
    for r in rows:
        assert r['status'] == 'complete' and r['basis_m33'] and r['modulus'] == 65537
        digests[r['name']].add((r['digest'], r['basis_m33'], r['dimension']))
        cells[r['name'], r['workers'], r['arm']].append(r)
    assert all(len(v) == 1 for v in digests.values())

    reference = HERE.parent / '1039-wiedemann-lex/records-33d5de1b9ac7.jsonl.gz'
    assert {(r['input_digest'], r['basis_m33']) for r in iter_jsonl(reference)
            if r['name'] == 'pquad-10-1' and r['basis_m33']} == {
        (i, b) for i, b, _ in digests['pquad-10-1']}

    def cell(name, cap, arm):
        runs = cells[name, cap, arm]
        for key in ('route', 'attempts', 'fallback', 'last_cost', 'product_team',
                    'border_team', 'closed_at', 'degree_closed'):
            assert len({r[key] for r in runs}) == 1, (name, cap, arm, key)
        return {k: median(r[k] for r in runs) if isinstance(v, int) and k.endswith('_ns') else v
                for k, v in runs[0].items()}

    for family, names in FAMILIES.items():
        for name in names:
            for cap in CAPS:
                def pair(other):
                    return cell(other, cap, 'wiedemann'), cell(other, cap, 'classical')

                w, c = pair(name)
                a = cell(name, cap, 'adaptive')
                assert w['attempts'] and c['route'] == 'Classical' and not c['attempts']
                choice = predict(w, [pair(other) for group, others in FAMILIES.items()
                                     if group != family for other in others])
                times = {'wiedemann': w['conversion_ns'], 'classical': c['conversion_ns']}
                best = min(times.values())
                actual = 'W' if a['attempts'] else 'C'
                print(name, cap, w['dimension'], w['last_cost'], w['product_team'],
                      w['degree_closed'], w['closed_at'], w['attempts'],
                      *(f'{v/1e6:.3f}' for v in (*times.values(), a['conversion_ns'])),
                      actual, f"{a['conversion_ns']/best:.3f}",
                      choice[0].upper(), f'{times[choice]/best:.3f}')


if __name__ == '__main__':
    pinned()
    if len(sys.argv) > 1:
        summarize(Path(sys.argv[1]))
