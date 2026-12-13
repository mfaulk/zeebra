"""Count polynomial presentation features. Run from the repository root."""
import gzip
import json
from collections import Counter, defaultdict
from itertools import permutations, product
from math import comb
from pathlib import Path
from statistics import median
import sys
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import permutation_corpus as corpus


def imported(stream):
    name = None
    for line in stream:
        if line.startswith("# "):
            if name:
                yield name, labels, rows
            _, name, *labels = line.split()
            rows = []
        elif line.strip():
            terms = [tuple(map(int, token.split(","))) for token in line.split()]
            rows.append([(term[0], term[1:]) for term in terms])
    if name:
        yield name, labels, rows


def models():
    # Include the M42 point panel, its confirmation seeds and short controls.
    names = [(f"feistel-mimc-r{r}", "w59") for r in range(2, 11)]
    for field, partials in [("goldilocks", [1, 2, 3]), ("koalabear", [0, 2, 3])]:
        for rp in partials:
            seeds = range(7) if (field, rp) in {("goldilocks", 2), ("koalabear", 3)} else [0, 1, 2]
            if field == "koalabear" and rp == 0:
                seeds = [3]
            if field == "koalabear" and rp == 2:
                seeds = [0, 6]
            names.extend((f"poseidon2-rf2-rp{rp}-s{s}", field) for s in seeds)
    for name, field in names:
        record = corpus.record(name, field, corpus.head(), task="T-PT1")
        rows = [[(int(t["coefficient"][0]), tuple(i for i, e in enumerate(t["exponents"])
                                                for _ in range(e))) for t in row]
                for row in record["equations"]]
        yield f"{field}/pt-{name}", record["variables"], rows


def graph(n, scopes):
    """Bit sets, same minimum degree and index tie-break as planning/structure.rs."""
    adj = [0] * n
    for scope in scopes:
        mask = sum(1 << v for v in scope)
        for v in scope:
            adj[v] |= mask ^ (1 << v)
    unseen = set().union(*scopes)
    components = 0
    while unseen:
        components += 1
        stack = [unseen.pop()]
        while stack:
            neighbors = adj[stack.pop()]
            new = [v for v in unseen if neighbors >> v & 1]
            unseen.difference_update(new)
            stack.extend(new)
    width = 0
    live = set(range(n))
    while live:
        v = min(live, key=lambda i: (adj[i].bit_count(), i))
        live.remove(v)
        neighbors = adj[v]
        width = max(width, neighbors.bit_count())
        for i in live:
            if neighbors >> i & 1:
                adj[i] = (adj[i] | neighbors) & ~((1 << v) | (1 << i))
    return components, width


def fills(rows):
    """Whole-system upper bounds for one substitution, never a sequence."""
    linear = 0
    terms = sum(map(len, rows))
    definitions = defaultdict(list)
    powers = defaultdict(Counter)
    for i, row in enumerate(rows):
        affine = all(len(m) <= 1 for _, m in row)
        linear += affine
        occurrences = Counter()
        for _, m in row:
            occurrences.update(m)
            for v in set(m):
                powers[v][m.count(v)] += 1
        for _, m in row:
            if len(m) == 1 and occurrences[m[0]] == 1:
                definitions[m[0]].append((i, affine))

    bounds = []
    nonlinear = []
    for v, choices in definitions.items():
        for i, affine in choices:
            if not affine and len(choices) != 1:
                continue
            # The defining row disappears, including the one bare occurrence.
            rest = len(rows[i]) - 1
            total = terms - len(rows[i])
            for e, count in powers[v].items():
                copies = comb(rest + e - 1, e) if rest else 0
                total += (count - int(e == 1)) * (copies - 1)
            if affine:
                bounds.append(total)
            else:
                nonlinear.append((v, total))
    return (linear, len(bounds), min(bounds, default="-"), max(bounds, default="-"),
            len(nonlinear), sum(t <= terms for _, t in nonlinear))


def rename_key(row, scope):
    # Only variables with identical occurrence signatures can exchange places.
    groups = defaultdict(list)
    for v in scope:
        signature = tuple(sorted((c, len(m), m.count(v)) for c, m in row if v in m))
        groups[signature].append(v)
    def form(order):
        ids = {v: i for i, v in enumerate(order)}
        return tuple(sorted((c, tuple(sorted(ids[v] for v in m))) for c, m in row))
    return min(form(v for group in order for v in group)
               for order in product(*(permutations(groups[k]) for k in sorted(groups))))


def shift_key(row, scope, labels):
    coords = {v: labels[v].partition(":") for v in scope}
    start = min((int(r) for _, sep, r in coords.values() if sep), default=0)
    ids = {v: (col, int(r) - start if sep else None) for v, (col, sep, r) in coords.items()}
    return tuple(sorted((c, tuple(sorted(ids[v] for v in m))) for c, m in row))


def blocks(name, labels):
    if name.startswith(("air/", "halo2/")):
        return ["row" + x.split(":")[1] if ":" in x else "fixed" for x in labels]
    if "feistel" in name:
        return list(range(len(labels)))
    if "poseidon2" in name:
        kept = len(corpus.models.FIELDS[name.split("/")[0]]["zero"])
        partial = int(name.split("-rp")[1].split("-")[0])
        return ["input"] * kept + list(range(partial)) + ["last"] * (len(labels) - kept - partial)
    return ["all"] * len(labels)


def census(name, labels, rows):
    start = perf_counter_ns()
    scopes = [{v for _, m in row for v in m} for row in rows]
    incidence = Counter(v for scope in scopes for v in scope)
    freq = Counter(incidence.values())
    n = len(labels)
    components, width = graph(n, scopes)
    graph_end = perf_counter_ns()
    fill = fills(rows)
    fill_end = perf_counter_ns()
    group = blocks(name, labels)
    split = "+".join(map(str, Counter(group).values()))
    cross = sum(len({group[v] for v in scope}) > 1 for scope in scopes)
    if name.startswith(("air/", "halo2/")):
        classes = len({shift_key(r, s, labels) for r, s in zip(rows, scopes)})
    elif name.startswith(("r1cs/", "acir/")):
        classes = len({rename_key(r, s) for r, s in zip(rows, scopes)})
    else:
        classes = len({tuple(sorted(row)) for row in rows})
    end = perf_counter_ns()
    return [n, len(rows), sum(map(len, rows)), *fill, components, width, n-len(incidence),
            freq[1], freq[2], classes, split, cross,
            *(round((b-a)/1000, 1) for a, b in [(start, graph_end), (graph_end, fill_end),
                                                 (fill_end, end)])]


def solve_times():
    times = defaultdict(list)
    for r in map(json.loads, gzip.open(ROOT / "research/1804-z0/records.jsonl.gz")):
        if r["arm"] == "zeebra-point" and r["workers"] == 16 and r["accepted"] and r["complete"]:
            times[r["instance"]].append(r["total_ns"])
        if r["arm"] == "zeebra-point" and r["outcome"] == "no-base-field-point" and r["workers"] == 8:
            times[r["instance"]].append(r["total_ns"])
    for r in map(json.loads, gzip.open(ROOT / "research/1855-grobx-air-chain/routes-pipeline.jsonl.gz")):
        if r["arm"] == "zeebra" and r["accepted"]:
            h = (r["equations"] - 16) // 298
            times[f"air/poseidon2-air-chain-{h}"].append(r["total_ns"])
    return {k: round(median(v)/1000) for k, v in times.items()}


if __name__ == "__main__":
    times = solve_times()
    print("| row | V | G | T | L | pivots | min T | max T | unique nonlinear | no growth | CC | W | unused | once | twice | classes | blocks | cross | graph µs | fill µs | patterns µs | solve µs |")
    print("|" + "---|" * 22)
    for source in (imported(sys.stdin), models()):
        for name, labels, rows in source:
            data = census(name, labels, rows)
            print("|", " | ".join(map(str, [name, *data, times.get(name, "-")])), "|", flush=True)
