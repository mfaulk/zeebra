#!/usr/bin/env python3
"""#1964: the count for block Wiedemann with a matrix generator, and its tables.

    count.py --self-test
    count.py tables records.jsonl.gz > tables.md

Three things are kept apart everywhere: figures QUOTED from pinned notes (bench host, their own
commits), figures MEASURED here (`matrix_generator`, laptop, development), and figures MODELLED
from the two. Nothing is fitted to a prediction: the model's assumptions are the constants below.
"""

import gzip
import json
import math
import statistics
import sys

WIDTHS = [4, 8, 16, 32]

# --- Quoted: today's stage split on the issue's rows -----------------------------------------
# Seconds. `conversion`, `sequence`, `certificate`, `operators` are the notes' medians; a missing
# clock is None. `members` is the Wiedemann team the cell ran on.
V_TABLES = "research/1845-v-adoption/tables.md §1, `z0` arm, at `9b61b171`"
SPLITS = [
    # row, D, workers, members, conversion, sequence, reconstruction, certificate, source
    ("pt-poseidon2-rf2-rp3-s0@goldilocks", 16807, 8, 8, 296.51, 206.37, None, 87.23, V_TABLES),
    ("pt-poseidon2-rf2-rp3-s0@goldilocks", 16807, 16, 16, 206.06, 129.83, None, 70.18, V_TABLES),
    ("pt-poseidon2-rf2-rp3-s0@goldilocks", 16807, 32, 16, 196.75, 127.17, None, 66.58, V_TABLES),
    ("pt-poseidon2-rf2-rp3-s0@goldilocks", 16807, 32, 16, 210.7, 135.5, None, None,
     "M42 report §13.3, single read at `73c40399`"),
    ("pt-poseidon2-rf2-rp3-s1@goldilocks", 16807, 8, 1, 2090.8, 1545.4, None, 542.3,
     "m42-s-adoption.md §1, one pair at `49757a2a`"),
    ("pt-poseidon2-rf2-rp3-s1@goldilocks", 16807, 8, 8, 311.2, 217.5, None, 90.7,
     "m42-s-adoption.md §1, one pair at `49757a2a`"),
    ("pt-poseidon2-rf2-rp3-s1@goldilocks", 16807, 16, 16, 223.2, 144.1, None, 76.2,
     "m42-s-adoption.md §1, one pair at `49757a2a`"),
    ("conv-katsura-13@wide64", 4096, 8, 8, 17.21, 9.86, None, 6.33, V_TABLES),
    ("conv-katsura-13@wide64", 4096, 16, 16, 12.42, 6.91, None, 4.57, V_TABLES),
    ("conv-katsura-13@wide64", 4096, 32, 16, 13.15, 7.33, None, 4.87, V_TABLES),
    ("conv-katsura-14@wide64", 8192, 16, 16, 87.68, 55.79, None, 28.47, V_TABLES),
    ("wd-6-6 at GF(65537)", 46656, 1, 1, 11.0692, 5.1079, 4.1453, 1.6955,
     "research/1039-wiedemann-lex/tables.md, `zb-adaptive`, at `5cce19f0`"),
]
NO_SPLIT = [
    ("conv-katsura-13@wide64", "one worker: conversion 100.1 s (m42-w-adoption.md §4, `d291ebe5`), "
     "no stage split published"),
    ("conv-katsura-14@wide64", "8 workers: conversion 122.9 s (m42-w-adoption.md §4), no stage "
     "split published; one worker and 32 workers never read"),
    ("pquad-12-1", "no pinned split. One development attempt at `5cce19f0`, before #1233: "
     "212.6 s for the lex pipeline, of which the sequence and certificate were 98 s "
     "(polymatrix-change-of-order.md §6.2)"),
]

# --- Quoted: what the model reads --------------------------------------------------------------
# The scalar sequence at D = 16,807 on a team of m members (seconds): one member on the held-out
# seed at `49757a2a` (m42-s-adoption.md §1), 8 and 16 on seed 0 at `9b61b171` (V's tables).
SEQUENCE_16807 = {1: 1545.4, 8: 206.37, 16: 129.83}
# Katsura-13's, at `9b61b171`. No one-member sequence is published.
SEQUENCE_KATSURA_13 = {8: 9.86, 16: 6.91}
# `block-threads 8` ran the sequence at 0.143 of scalar on 8 cores, no barrier
# (block-krylov-conversion.md §3.2, `2c005d63`): 1.144 of the ideal 1/8.
BLOCK_OVERHEAD = 0.143 * 8
# Reconstruction today at D = 16,807 (m43-v-adoption.md §2.1): "0.9 s of reconstruction".
RECONSTRUCTION_16807 = 0.9
# Cells of the last operator (m42-s-adoption.md §1).
CELLS_16807 = 27_059_270

# --- Counts -------------------------------------------------------------------------------------


def length(dimension, width):
    """Terms of the block sequence the generator is taken from: 2 ceil(D / w)."""
    return 2 * -(-dimension // width)


def quadratic_products(dimension, width):
    """Field products of `matrix_generator`'s quadratic arm on a generic sequence: exact when
    w divides D, and an upper bound otherwise, where the rows of degree floor(D / w) are complete
    a few orders before the end and stop being raised.

    2w rows; rows 0..w start at degree 0 and the rest at 1. At order k the residual of a row of
    degree d costs (min(d, k) + 1) w^2 products. The w rows of least degree are the pivots; each
    other row takes each pivot once, w products a coefficient. Returns (residual, update).
    """
    w = width
    degrees = [0] * w + [1] * w
    residual = update = 0
    for k in range(length(dimension, w)):
        degrees.sort()
        residual += sum(min(d, k) + 1 for d in degrees) * w * w
        update += w * w * sum(d + 1 for d in degrees[:w])
        for i in range(w):
            degrees[i] += 1
    return residual, update


def quadratic_closed_form(dimension, width):
    """3 w D^2: 2 w D^2 for the residuals and w D^2 for the updates, to leading order."""
    return 3 * width * dimension**2


def transform_products(size):
    """Field products of one radix-2 transform of `size` points."""
    return size // 2 * int(math.log2(size))


def pow2(n):
    return 1 << max(1, (n - 1).bit_length())


def divided_products(dimension, width, base, substrate):
    """Field products of a PM-Basis of order 2 ceil(D / w) for the 2w x w series, modelled.

    Generic degrees: a basis of order d has entries of d / 2 coefficients. `substrate` False is
    what `matrix_generator` does: every entry of a product is a sum of univariate products, three
    transforms each. `substrate` True transforms every entry of both operands once, multiplies
    the matrices pointwise and transforms the result back, which is the polynomial-matrix
    multiplication #689 would add. Transforms are counted as over a field with the roots.
    """
    w, n = width, 2 * width

    def matrix_product(rows, inner, cols, left, right):
        size = pow2(left + right)
        if substrate:
            transforms = rows * inner + inner * cols + rows * cols
            return transforms * transform_products(size) + size * rows * inner * cols
        return rows * inner * cols * (3 * transform_products(size) + size)

    def basis(order, top):
        if order <= base:
            # M-Basis on a general series: residual n^2 w and update n^2 w / 2 a coefficient.
            return sum(int(1.5 * n * n * w * (k / 2 + 1)) for k in range(order))
        half = order // 2
        # The middle product. At the top the series is [S; -I], so only w of 2w inner indices
        # carry a polynomial.
        middle = matrix_product(n, w if top else n, w, half // 2 + 1, order)
        return (basis(half, top) + middle + basis(order - half, False)
                + matrix_product(n, n, n, (order - half) // 2 + 1, half // 2 + 1))

    return basis(length(dimension, w), True)


def block_sequence_products(dimension, width, cells):
    """(operator products, dense projection products) of a block sequence of width w."""
    steps = length(dimension, width)
    return steps * width * cells, steps * width * width * dimension


# --- Measured -----------------------------------------------------------------------------------


def load(path):
    with gzip.open(path, "rt", encoding="utf-8") as handle:
        return [json.loads(line) for line in handle if line.strip()]


def cells_of(records):
    """Median seconds by (row, arm, width, threads), with the attempts behind each."""
    groups = {}
    for record in records:
        if "seconds" not in record:
            continue
        cell = record["cell"]
        key = (record["row"], cell["arm"], cell["width"], cell["threads"])
        groups.setdefault(key, []).append(record)
    return groups


def median_seconds(groups, row, arm, width, threads):
    attempts = groups.get((row, arm, width, threads))
    return statistics.median(r["seconds"] for r in attempts) if attempts else None


# --- Modelled -----------------------------------------------------------------------------------


def block_sequence_seconds(workers, width, overhead, teams=None):
    """The block sequence on `workers` threads at block width `width`, from the scalar
    sequence's pinned seconds by team size (`teams`, D = 16,807's by default); None where the
    pinned figures do not reach.

    Each of the w columns is a scalar sequence of 1/w the length, on its own team of
    workers / w members with no barrier between columns. A team of m members takes the pinned
    scalar figure for m where one exists and otherwise the one-thread figure over m at the
    8-member team's efficiency. `overhead` multiplies the result: 1.0 is no contention between
    columns, BLOCK_OVERHEAD is what #731 measured at 8.
    """
    teams = SEQUENCE_16807 if teams is None else teams
    members = max(1, workers // width)
    columns_at_once = min(width, workers)
    if members in teams:
        team = teams[members]
    elif 1 in teams and 8 in teams:
        team = teams[1] / (members * (teams[1] / (8 * teams[8])))
    else:
        return None
    # width / columns_at_once columns queue behind each thread when the block is wider.
    return team / width * (width / columns_at_once) * overhead


def predict(today_conversion, today_sequence, workers, width, generator, overhead, teams=None):
    """(block conversion seconds, speedup over today's scalar team)."""
    rest = today_conversion - today_sequence
    block = rest + block_sequence_seconds(workers, width, overhead, teams) + generator
    return block, today_conversion / block


# --- Tables -------------------------------------------------------------------------------------


def fmt(value, digits=2):
    return "–" if value is None else f"{value:,.{digits}f}"


def sci(value):
    return f"{value:.2e}"


def tables(path):
    records = load(path)
    groups = cells_of(records)
    commits = sorted({r["commit"] for r in records})
    out = []
    out.append("# #1964: tables of the count and of the generator measured in isolation\n")
    out.append(f"**Measured at:** Zeebra `{commits[0]}` (tag `measured/1964-block-wiedemann`), "
               "2026-12-24, Apple M4 Pro (10 performance and 4 efficiency cores, 48 GB), "
               "`--release`. **Development figures, unpinned, laptop.** Written by "
               "`count.py tables records.jsonl.gz`. Figures marked *quoted* are other notes', at "
               "their commits, on the bench host. The finding is "
               "[`docs/research/1964-block-wiedemann.md`](../../docs/research/1964-block-wiedemann.md).\n")

    out.append("## 1. Today's stage split (quoted)\n")
    out.append("| Row | D | Workers | Team | Conversion (s) | Sequence (s) | share | "
               "Reconstruction (s) | Certificate (s) | share | Source |")
    out.append("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---|")
    for row, d, workers, members, conv, seq, rec, cert, source in SPLITS:
        share = lambda x: "–" if x is None else f"{x / conv:.1%}"
        out.append(f"| `{row}` | {d:,} | {workers} | {members} | {fmt(conv)} | {fmt(seq)} | "
                   f"{share(seq)} | {fmt(rec)} | {fmt(cert)} | {share(cert)} | {source} |")
    out.append("")
    for row, text in NO_SPLIT:
        out.append(f"- `{row}`: {text}.")
    out.append("")

    out.append("## 2. Operation counts (field products)\n")
    out.append("`L = 2 ceil(D / w)`. *Quadratic* is `matrix_generator`'s arm, counted exactly for "
               "a generic sequence when w divides D and from above otherwise; *counted* is what "
               "the run itself tallied, over that count (under 1 where w does not divide D, and "
               "at GF(65537) where a residual was by chance deficient). *Divided* is the "
               "modelled PM-Basis over entrywise univariate products at a base order of 32; "
               "*substrate* is the same recursion over a transform-once polynomial-matrix "
               "product. *Block sequence* is `L w` operator products, the scalar route's `2 D` "
               "to within rounding, and its dense projections are `L w^2 D`.\n")
    out.append("| D, field | w | L | Quadratic: residuals | updates | total | ÷ 3 w D² | counted | "
               "Divided (model) | Substrate (model) | Quadratic ÷ substrate | Dense projections |")
    out.append("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    rows = []
    for record in records:
        key = (record["row"], record["cell"]["dimension"], record["cell"]["field"])
        if key not in rows:
            rows.append(key)
    for row, d, field in rows:
        for w in WIDTHS:
            residual, update = quadratic_products(d, w)
            counted = {r["residual_products"] + r["update_products"] for r in records
                       if r["row"] == row and r.get("width") == w and r.get("arm") == "quadratic"}
            assert len(counted) == 1, (row, w, counted)
            counted = counted.pop() / (residual + update)
            assert 0.99 < counted <= 1, (row, w, counted)
            out.append(f"| {d:,}, {field} | {w} | {length(d, w):,} | {sci(residual)} | {sci(update)} | "
                       f"{sci(residual + update)} | "
                       f"{(residual + update) / quadratic_closed_form(d, w):.3f} | {counted:.4f} | "
                       f"{sci(divided_products(d, w, 32, False))} | "
                       f"{sci(divided_products(d, w, 32, True))} | "
                       f"{(residual + update) / divided_products(d, w, 32, True):.1f} | "
                       f"{sci(length(d, w) * w * w * d)} |")
    out.append("")
    ops, _ = block_sequence_products(16807, 8, CELLS_16807)
    out.append(f"- At D = 16,807 the operator has {CELLS_16807:,} cells (quoted), so the "
               f"sequence is {sci(ops)} products at any width: the block does the same work in "
               "`L` dependent steps where the scalar route takes `2 D`.")
    out.append("")

    out.append("## 3. The generator, measured (development figures)\n")
    out.append("Median seconds over the attempts (n); one fresh process an attempt. A cell whose "
               "first attempt passed 30 s has one. Every attempt returned a generator of "
               "determinant degree D that holds on four held-out terms.\n")
    out.append("| Row (D, field) | w | Quadratic, 1 thread (n) | ns a product | 8 threads (n) | "
               "Divided, 1 thread (n) | 8 threads (n) | Scalar BM, 2 D terms (n) | "
               "Quadratic ÷ divided, 1 thread |")
    out.append("|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    constants = {}
    for row, d, field in rows:
        for w in WIDTHS:
            def cell(arm, threads, width=w):
                attempts = groups.get((row, arm, width, threads))
                if not attempts:
                    return "not run", None
                assert all(a["determinant_degree"] == d and a["held_out_terms_hold"]
                           and a["exit"] == 0 for a in attempts), (row, arm, width)
                seconds = statistics.median(a["seconds"] for a in attempts)
                return f"{seconds:.3f} ({len(attempts)})", seconds
            q1, q1s = cell("quadratic", 1)
            q8, _ = cell("quadratic", 8)
            d1, d1s = cell("divided", 1)
            d8, _ = cell("divided", 8)
            scalar, _ = cell("scalar", 1, 1)
            products = statistics.median(
                a["residual_products"] + a["update_products"]
                for a in groups[(row, "quadratic", w, 1)])
            constants[(row, w)] = q1s / products * 1e9
            out.append(f"| `{row}` ({d:,}, {field}) | {w} | {q1} | {q1s / products * 1e9:.2f} | "
                       f"{q8} | {d1} | {d8} | {scalar} | {q1s / d1s:.2f} |")
    out.append("")
    by_field = {}
    for (row, w), value in constants.items():
        field = next(f for r, _, f in rows if r == row)
        by_field.setdefault(field, []).append(value)
    for field, values in by_field.items():
        out.append(f"- `{field}`: {min(values):.2f}–{max(values):.2f} ns a product on one "
                   f"thread, median {statistics.median(values):.2f}, over {len(values)} cells.")
    missing = [r for r in records if "seconds" not in r]
    assert not missing, missing
    out.append(f"- No cell is extrapolated: all {len(groups)} cells of the grid ran inside the "
               "20-minute bound, the longest attempt in "
               f"{max(r['seconds'] for r in records):.0f} s.")
    out.append("")

    out.append("## 4. Predicted conversion at D = 16,807 (modelled)\n")
    out.append("`block = (today's conversion − today's sequence) + block sequence + generator`. "
               "Today's figures are the bench host's (§1, `z0` arm); the block sequence is "
               "`block_sequence_seconds` (each column a scalar sequence of 1/w the length on "
               "workers / w members, from the pinned team figures); the generator is the laptop's "
               "faster arm at 8 threads, as measured, not rescaled to the bench host. "
               f"*Ideal* has no contention between columns; *#731* multiplies the block sequence "
               f"by {BLOCK_OVERHEAD:.3f}, the overhead `block-threads 8` measured.\n")
    out.append("| Workers | Today (s) | w | Members a column | Block sequence, ideal (s) | "
               "Generator (s) | Block conversion, ideal (s) | Speedup, ideal | "
               "Speedup, #731 overhead | Sequence saving, ideal (s) | Generator ÷ saving |")
    out.append("|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    row = "pt-poseidon2-rf2-rp3-s0@goldilocks"
    today = {s[2]: (s[4], s[5]) for s in SPLITS if s[0] == row and s[8] == V_TABLES}
    for workers in (8, 16, 32):
        conversion, sequence = today[workers]
        for w in WIDTHS:
            generator = min(median_seconds(groups, row, "quadratic", w, 8),
                            median_seconds(groups, row, "divided", w, 8))
            ideal = block_sequence_seconds(workers, w, 1.0)
            block, speedup = predict(conversion, sequence, workers, w, generator, 1.0)
            _, loaded = predict(conversion, sequence, workers, w, generator, BLOCK_OVERHEAD)
            saving = sequence - ideal
            out.append(f"| {workers} | {conversion:.1f} | {w} | {max(1, workers // w)} | "
                       f"{ideal:.1f} | {generator:.2f} | {block:.1f} | {speedup:.2f} | "
                       f"{loaded:.2f} | {saving:.1f} | "
                       + (f"{generator / saving:.3f} |" if saving > 1e-6 else "no saving |"))
    out.append("")
    conversion, sequence = 210.7, 135.5
    best = []
    for w in WIDTHS:
        generator = min(median_seconds(groups, row, "quadratic", w, 8),
                        median_seconds(groups, row, "divided", w, 8))
        best.append((predict(conversion, sequence, 32, w, generator, 1.0)[1],
                     predict(conversion, sequence, 32, w, generator, BLOCK_OVERHEAD)[1], w))
    out.append("- Against the M42 report's single read at 32 workers (210.7 s, sequence 135.5 s): "
               + "; ".join(f"w = {w}: {a:.2f} ideal, {b:.2f} with #731's overhead"
                           for a, b, w in best) + ".")
    floor = today[32][0] / (today[32][0] - today[32][1])
    out.append(f"- The ceiling with a free sequence and a free generator is {floor:.2f} at 32 "
               "workers: what is left is the certificate.")
    capped = SEQUENCE_16807[1] / (32 * SEQUENCE_16807[1] / (16 * SEQUENCE_16807[16]))
    conv32, seq32 = today[32]
    out.append(f"- If 32 columns scale no better than the 16-member scalar team does "
               f"({SEQUENCE_16807[1] / (16 * SEQUENCE_16807[16]):.2f} of ideal), the block sequence "
               f"is {capped:.1f} s and the conversion {conv32 - seq32 + capped:.1f} s plus the "
               f"generator: {conv32 / (conv32 - seq32 + capped):.2f} before the generator is "
               "charged.")
    out.append("")

    row = "conv-katsura-13@wide64"
    conversion, sequence = next((s[4], s[5]) for s in SPLITS if s[0] == row and s[2] == 32)
    generator = min(median_seconds(groups, row, "quadratic", 4, 8),
                    median_seconds(groups, row, "divided", 4, 8))
    ideal = predict(conversion, sequence, 32, 4, generator, 1.0, SEQUENCE_KATSURA_13)
    loaded = predict(conversion, sequence, 32, 4, generator, BLOCK_OVERHEAD, SEQUENCE_KATSURA_13)
    assert block_sequence_seconds(32, 8, 1.0, SEQUENCE_KATSURA_13) is None
    out.append(f"**Katsura-13 (D = 4,096)** has pinned team figures at 8 and 16 members only, so "
               f"one cell can be modelled: 32 workers at w = 4, eight members a column. Today "
               f"{conversion:.2f} s (sequence {sequence:.2f} s); block sequence "
               f"{SEQUENCE_KATSURA_13[8] / 4:.2f} s, generator {generator:.2f} s; block conversion "
               f"{ideal[0]:.2f} s, **{ideal[1]:.2f}** ideal and {loaded[1]:.2f} with #731's "
               "overhead. Katsura-14 has one pinned split, at 16 members, and `pquad-12-1` none: "
               "no cell of theirs can be modelled from pinned figures.\n")

    out.append("## 5. The control, `wd-6-6` (D = 46,656)\n")
    row = "wd-6-6@m31"
    split = next(s for s in SPLITS if s[0].startswith("wd-6-6"))
    out.append(f"Today, one worker (quoted, at GF(65537)): sequence {split[5]:.2f} s, "
               f"reconstruction {split[6]:.2f} s, certificate {split[7]:.2f} s of "
               f"{split[4]:.2f} s. The largest possible saving is the sequence less 1/w of it, "
               "which needs w threads. Generator seconds are the laptop's at 2³¹ − 1, set beside "
               "the bench host's split: the ratio is a development figure.\n")
    out.append("| w | Largest possible saving (s) | Generator, faster arm, 1 thread (s) | "
               "8 threads (s) | Scalar BM (s) | Generator less scalar BM ÷ saving, 1 thread | "
               "8 threads | Dense projections (products) |")
    out.append("|--:|--:|--:|--:|--:|--:|--:|--:|")
    scalar = median_seconds(groups, row, "scalar", 1, 1)
    for w in WIDTHS:
        one = min(median_seconds(groups, row, "quadratic", w, 1),
                  median_seconds(groups, row, "divided", w, 1))
        eight = min(median_seconds(groups, row, "quadratic", w, 8),
                    median_seconds(groups, row, "divided", w, 8))
        saving = split[5] * (1 - 1 / w)
        out.append(f"| {w} | {saving:.2f} | {one:.2f} | {eight:.2f} | {scalar:.3f} | "
                   f"{(one - scalar) / saving:.2f} | {(eight - scalar) / saving:.2f} | "
                   f"{sci(length(46656, w) * w * w * 46656)} |")
    out.append("")
    return "\n".join(out)


def self_test():
    # The exact count is 3 w D^2 to leading order, from above, and within 2% at the grid's sizes.
    for d, w in ((16807, 4), (16807, 32), (4096, 8), (46656, 16)):
        exact = sum(quadratic_products(d, w))
        closed = quadratic_closed_form(d, w)
        assert closed < exact < 1.02 * closed, (d, w, exact / closed)
    # A hand count: w = 1, D = 2, L = 4. Degrees (0, 1) -> orders 0..3.
    #   k=0: residual (1 + 1), pivot degree 0 -> update 1; degrees (1, 1)
    #   k=1: residual (2 + 2), update 2; degrees (2, 1) -> sorted (1, 2)
    #   k=2: residual (2 + 3), update 2; degrees (2, 2)
    #   k=3: residual (3 + 3), update 3.
    assert quadratic_products(2, 1) == (2 + 4 + 5 + 6, 1 + 2 + 2 + 3)
    assert length(16807, 4) == 8404 and length(16807, 32) == 1052 and length(4096, 8) == 1024
    # What `matrix_generator` itself tallied at D = 4,096, w = 8 (w divides D), and the count
    # its own test checks at D = 100, w = 4.
    assert quadratic_products(4096, 8) == (269745664, 134742016)
    assert quadratic_products(100, 4) == (87936, 43200)
    assert transform_products(8) == 12 and pow2(5) == 8 and pow2(8) == 8 and pow2(9) == 16
    # The substrate never costs more than entrywise products, and both beat the quadratic count
    # at a long narrow block and lose to it at a short wide one.
    for d, w in ((16807, 4), (16807, 32), (46656, 4)):
        assert divided_products(d, w, 32, True) < divided_products(d, w, 32, False)
    assert divided_products(46656, 4, 32, False) < sum(quadratic_products(46656, 4))
    assert divided_products(2401, 32, 32, False) > sum(quadratic_products(2401, 32))
    # The block sequence: the pinned figures where a team size has one, and no gain at 8 workers.
    assert abs(block_sequence_seconds(32, 4, 1.0) - 206.37 / 4) < 1e-9
    assert abs(block_sequence_seconds(32, 32, 1.0) - 1545.4 / 32) < 1e-9
    assert abs(block_sequence_seconds(8, 32, 1.0) - 1545.4 / 8) < 1e-9
    assert abs(block_sequence_seconds(8, 8, 1.0) - 1545.4 / 8) < 1e-9
    assert abs(block_sequence_seconds(32, 4, 1.0, SEQUENCE_KATSURA_13) - 9.86 / 4) < 1e-9
    assert block_sequence_seconds(32, 16, 1.0, SEQUENCE_KATSURA_13) is None
    assert abs(BLOCK_OVERHEAD - 1.144) < 1e-9
    block, speedup = predict(200.0, 120.0, 32, 32, 1.7, 1.0)
    assert abs(block - (80.0 + 1545.4 / 32 + 1.7)) < 1e-9 and abs(speedup - 200.0 / block) < 1e-12
    operator, projections = block_sequence_products(16807, 8, CELLS_16807)
    assert operator == 4202 * 8 * CELLS_16807 and projections == 4202 * 64 * 16807
    for split in SPLITS:
        assert split[5] < split[4] and (split[7] is None or split[5] + split[7] <= split[4])
    print("count.py self-test: ok")


def main(argv):
    if argv[1:] == ["--self-test"]:
        return self_test()
    if len(argv) == 3 and argv[1] == "tables":
        print(tables(argv[2]))
        return None
    sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)
