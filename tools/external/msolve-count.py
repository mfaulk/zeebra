#!/usr/bin/env python3
"""Build a work-counting copy of msolve 0.11.0 or 0.12.0 (#737, #1352, #2291).

Copies the source tree, inserts pivot-application and coefficient-product counters into
the exact sparse linear algebra (`-l 2`), and runs `make`. The copy is a modified GPL
program: it is a private measurement instrument, never installed, linked or distributed.
This script contains no msolve source; it edits by pattern. It takes the two release trees
in `TREES` and tells them apart by their pattern match counts; a tree that matches neither
table is refused (exit 1) and nothing is written.

Usage: python3 -I tools/external/msolve-count.py <configured msolve source> <scratch dir>
Run:   LD_LIBRARY_PATH=<scratch>/src/neogb/.libs <scratch>/.libs/msolve -f in.ms -t 1 -g 2 -l 2
       (macOS: DYLD_LIBRARY_PATH). With 0.12.0 add `--signature-f4 0` for the arm 0.11.0 has.
Exit:  0 built (prints the binary's path), 1 the tree is not a pinned one, 2 could not run.

The counts go to stderr on exit as one `ZB_COUNT ...` line. Each echelon call first writes a
`ZB_ROUND ...` line with the totals so far (#1352); `rounds` turns those into per-call counts.

Every `sort_r` and `qsort` becomes one stable merge sort (#1352). msolve's comparators have ties,
and the order the platform's unstable `qsort` leaves them in changes which reducers and rows are
built: macOS's counts 2.5% more forward products on `mq-random-10` than the Linux host does, for
the same basis. The stable sort reproduces that host's counts (#737's) on every platform.

What is counted, in both trees
------------------------------
An application is one reducer row subtracted from one row being reduced, at a column where that
row has a nonzero entry. Its coefficient products are the reducer's nonzero entries, the leading
one included. Phases: forward (rows to be reduced against the known and the new pivots),
new-pivot interreduction, and the final basis reduction.

0.11.0 has one kernel shape, a sparse reducer applied to one dense row, so both counters sit at
its `dts = pivs[i];` sites. 0.12.0 (`--signature-f4 0 -l 2`) has four, counted to the same
definition:

- one sparse reducer on one dense row, as before (`reduce_dense_row_by_known_pivots_sparse_*`);
- one sparse reducer on a group of interleaved rows (`reduce_dense_rows_by_known_pivots`): one
  application per row of the group that is nonzero in the pivot column. The kernel updates every
  lane of the group, so it does more arithmetic than is counted;
- one sparse reducer on a row held as a heap of its columns (`reduce_sparse_row_by_pivots`);
- a dense reducer on dense rows (`reduce_dense_row_by_dense_new_pivots`,
  `reduce_dense_rows_by_dense_block`): one application per row with a nonzero multiplier, and the
  products are the reducer's nonzero entries, found by scanning it. The kernel walks the stored
  row, zeros included.

`la_ff_common.c` and `la_ff_small_prime.c` are templates compiled once per coefficient width; a
site in them is one edit and adds to the same counters from every instance.

The phases differ in one place. 0.12.0 interreduces the new pivots of the final reduction and
0.11.0 does not, so in 0.12.0 `final` is everything inside the final call and `newpiv` is the
interreduction of every other call. In 0.11.0 the two readings coincide.

Not counted in 0.12.0: `substitute_linear_generators_p` and `reduce_tails_by_linear_elements_p`
in `f4.c`, which rewrite basis elements by the linear ones outside any matrix; normalization;
and the kernels of `-l 1`, `-l 42` to `-l 46`, GF(2), GF(16), GF(256), QQ and ZZ.

The signature engine (0.12.0's default, `sigf4.c`)
--------------------------------------------------
Its rounds do not call the linear algebra above. Each builds one matrix whose rows are sorted by
signature and reduced in that order, a row only by pivots of smaller signature; there is no
interreduction and so one phase. msolve keeps its own count of a round's work, `sg->nsubs`: for
each pivot row subtracted, the pivot's length times the rows it is subtracted from. That is the
product definition above, so the counters sit on that accounting:

- `sig_products` adds what each accounting statement adds, and `sig_apps` adds one per row the
  pivot is subtracted from (the `nz` of a band, else one);
- `sig_native` adds `sg->nsubs` at the end of each round. `sig_products == sig_native` shows no
  accounting statement was missed;
- each signature round writes `ZB_SIGROUND ...` with the totals so far (`sig_rounds`), and the
  exit writes `ZB_SIG ...`.

Not counted there, as msolve does not count it: a row of a band reduced by an earlier row of
the same band (the recorded multiples in `sg_band_reduce*`), the random combinations
`sg_zero_test` forms before it reduces them, and normalization. A signature run that hands over
continues in F4, and its final basis reduction is always F4's: both appear in `ZB_COUNT`.
"""
import pathlib
import re
import shutil
import subprocess
import sys
from typing import NamedTuple

COUNTERS = r'''/* zeebra#737 counters: [phase][0] pivot applications, [phase][1] coefficient products.
 * Phase 0: lower rows against known and new pivots. 1: interreduction of new pivots.
 * 2: the final basis reduction. */
#include <stdio.h>
#include <inttypes.h>
uint64_t zb_cnt[3][2];
int zb_phase;
static void zb_report(void) __attribute__((destructor));
static void zb_report(void) {
    fprintf(stderr, "ZB_COUNT forward_apps %" PRIu64 " forward_products %" PRIu64
        " newpiv_apps %" PRIu64 " newpiv_products %" PRIu64
        " final_apps %" PRIu64 " final_products %" PRIu64 "\n",
        zb_cnt[0][0], zb_cnt[0][1], zb_cnt[1][0], zb_cnt[1][1], zb_cnt[2][0], zb_cnt[2][1]);
}
/* #1352: the totals before each echelon call; consecutive lines differ by one call's work. */
static void zb_snapshot(int final) {
    fprintf(stderr, "ZB_ROUND final %d forward_apps %" PRIu64 " forward_products %" PRIu64
        " newpiv_apps %" PRIu64 " newpiv_products %" PRIu64
        " final_apps %" PRIu64 " final_products %" PRIu64 "\n", final,
        zb_cnt[0][0], zb_cnt[0][1], zb_cnt[1][0], zb_cnt[1][1], zb_cnt[2][0], zb_cnt[2][1]);
}
#define ZB_COUNT(len) do { int zp_ = zb_phase; \
    __atomic_fetch_add(&zb_cnt[zp_][0], 1, __ATOMIC_RELAXED); \
    __atomic_fetch_add(&zb_cnt[zp_][1], (uint64_t)(len), __ATOMIC_RELAXED); } while (0)
'''

# 0.12.0 only: the grouped and dense kernels, and the signature engine's accounting.
COUNTERS_0_12 = r'''/* zeebra#2291: one application per lane of an interleaved group that is nonzero in the
 * pivot column. A lane is an integer below 2^63 or, in the 64-bit kernel, a double. */
#define ZB_COUNT_LANES(d, n, len) do { int zr_; \
    for (zr_ = 0; zr_ < (int)(n); ++zr_) { \
        if (((uint64_t)(d)[zr_] << 1) != 0) { ZB_COUNT(len); } } } while (0)
/* the nonzero entries of a dense reducer p[0..n) */
#define ZB_NNZ(out, p, n) do { int64_t zj_; (out) = 0; \
    for (zj_ = 0; zj_ < (int64_t)(n); ++zj_) { (out) += (p)[zj_] != 0; } } while (0)
#define ZB_COUNT_DENSE(p, n) do { uint64_t zn_; ZB_NNZ(zn_, p, n); ZB_COUNT(zn_); } while (0)
/* a dense reducer on the nr rows of a block: one application per nonzero multiplier */
#define ZB_COUNT_BLOCK(p, n, mul, nr) do { uint64_t zn_; int zr_; ZB_NNZ(zn_, p, n); \
    for (zr_ = 0; zr_ < (int)(nr); ++zr_) { \
        if ((mul)[zr_] != 0) { ZB_COUNT(zn_); } } } while (0)
/* the signature engine: [0] applications, [1] products, [2] msolve's own sg->nsubs */
uint64_t zb_sig[3];
#define ZB_SIG(apps, products) do { \
    __atomic_fetch_add(&zb_sig[0], (uint64_t)(apps), __ATOMIC_RELAXED); \
    __atomic_fetch_add(&zb_sig[1], (uint64_t)(products), __ATOMIC_RELAXED); } while (0)
static void zb_sig_print(const char *tag) {
    fprintf(stderr, "%s sig_apps %" PRIu64 " sig_products %" PRIu64 " sig_native %" PRIu64 "\n",
        tag, zb_sig[0], zb_sig[1], zb_sig[2]);
}
static void zb_sig_round(uint64_t nsubs) { zb_sig[2] += nsubs; zb_sig_print("ZB_SIGROUND"); }
static void zb_sig_report(void) __attribute__((destructor));
static void zb_sig_report(void) { zb_sig_print("ZB_SIG"); }
'''

STABLE_SORT = r'''
/* zeebra#1352: a stable top-down merge sort, ties kept in input order, for every sort below. */
static void zb_msort_rec(char *b, size_t n, size_t w,
        int (*c)(const void *, const void *, void *), void *arg, char *t)
{
    if (n <= 1) return;
    size_t n1 = n / 2, n2 = n - n1;
    char *b1 = b, *b2 = b + n1 * w, *out = t;
    zb_msort_rec(b1, n1, w, c, arg, t);
    zb_msort_rec(b2, n2, w, c, arg, t);
    while (n1 > 0 && n2 > 0) {
        if (c(b1, b2, arg) <= 0) { memcpy(out, b1, w); b1 += w; --n1; }
        else { memcpy(out, b2, w); b2 += w; --n2; }
        out += w;
    }
    if (n1 > 0) memcpy(out, b1, n1 * w);
    memcpy(b, t, (n - n2) * w);
}
static void zb_msort_r(void *b, size_t n, size_t w,
        int (*c)(const void *, const void *, void *), void *arg)
{
    char *t = malloc(n * w + 1);
    zb_msort_rec((char *)b, n, w, c, arg, t);
    free(t);
}
#define sort_r(b, n, w, c, a) zb_msort_r((b), (n), (w), (c), (a))
#define qsort(b, n, w, c) \
    zb_msort_r((b), (n), (w), (int (*)(const void *, const void *, void *))(c), NULL)
'''
SORT_GUARD_END = "#endif /* SORT_R_H_ */"


class Edit(NamedTuple):
    """One pattern edit: `expected` is how often `pattern` matches in the pinned release's `file`."""
    file: str
    name: str
    pattern: str
    replacement: str
    expected: int


def _prepend(file, name, anchor, text):
    return Edit(file, name, re.escape(anchor), (text + anchor).replace("\\", r"\\"), 1)


def _after(file, name, pattern, code, count):
    """Put `code` on its own line after each match, at the match's indentation."""
    return Edit(file, name, r"(\n([ \t]*)" + pattern + ")", r"\1\n\2" + code, count)


SITE = r"dts\s*=\s*pivs\[i\];"
SITE_CODE = "ZB_COUNT(dts[LENGTH]);"
BLOCK = r"(\n\s*/\* interreduce new pivots \*/)"
SORT = _prepend("sort_r.h", "sort guard", SORT_GUARD_END, STABLE_SORT)


def _tree_0_11():
    edits = [_prepend("gb.c", "counters", '#include "la_ff_16.c"', COUNTERS), SORT]
    # file -> reducer-row sites; each file has one exact echelon entry point and five
    # new-pivot interreduction blocks
    for name, sites in (("la_ff_16.c", 2), ("la_ff_32.c", 9)):
        edits += [
            _after(name, "reducer sites", SITE, SITE_CODE, sites),
            Edit(name, "echelon entry",
                 r"(static void exact_sparse_reduced_echelon_form_ff_(?:16|32)\([^{]*\{)",
                 r"\1\n    zb_snapshot(st->in_final_reduction_step);"
                 r"\n    zb_phase = st->in_final_reduction_step == 1 ? 2 : 0;", 1),
            Edit(name, "interreduction blocks", BLOCK, r"\n        zb_phase = 1;\1", 5),
        ]
    return edits


def _tree_0_12():
    # The final call interreduces too: it keeps phase 2 (see the module docstring).
    interreduce = "if (zb_phase != 2) zb_phase = 1;"
    lanes = "ZB_COUNT_LANES(d, LA_NR, piv[LENGTH]);"
    grouped = r"const hm_t \* const piv\s*=\s*pivs\[i\];"
    sig = r"(?:\*nsubs|sg->nsubs|(?<![\w>*])subs) \+= (?:\(uint64_t\))?"
    edits = [
        _prepend("gb.c", "counters", '#include "la_ff_8.c"', COUNTERS + COUNTERS_0_12),
        SORT,
        _after("la_ff_8.c", "reducer sites", SITE, SITE_CODE, 1),
        _after("la_ff_16.c", "reducer sites", SITE, SITE_CODE, 1),
        _after("la_ff_32.c", "reducer sites", SITE, SITE_CODE, 8),
        _after("la_ff_32.c", "dense new pivots",
               r"const int64_t mul = \(int64_t\)dr\[i\];(?=\n#if defined HAVE_AVX512_F)",
               "ZB_COUNT_DENSE(pivs[i], ncr - i);", 1),
        _after("la_ff_64.c", "reducer sites", r"const hm_t \* const " + SITE, SITE_CODE, 1),
        _after("la_ff_64.c", "grouped rows", grouped, lanes, 2),
        Edit("la_ff_64.c", "dense new pivots",
             r"(\n([ \t]*)ff64_submul_dense\(dr\+i, pivs\[i\], ncr-i,)",
             r"\n\2ZB_COUNT_DENSE(pivs[i], ncr - i);\1", 1),
        _after("la_ff_64.c", "dense block", r"const cf64_t \* const piv = dm\[cl\] - cl;",
               "ZB_COUNT_BLOCK(piv + cl, ncr - cl, mul, nr);", 1),
        _after("la_ff_small_prime.c", "reducer sites", SITE, SITE_CODE, 1),
        Edit("la_ff_small_prime.c", "dense new pivots, narrow",
             r"(\n([ \t]*)LA_SMALL\(dense_submul\)\(ti\+1, pivs\[i\]\+1,)",
             r"\n\2ZB_COUNT_DENSE(pivs[i], ncr - i);\1", 1),
        _after("la_ff_small_prime.c", "dense new pivots, wide",
               r"const len_t os\s*=\s*\(ncr - i\) % UNROLL;",
               "ZB_COUNT_DENSE(pivs[i], ncr - i);", 1),
        _after("la_ff_common.c", "grouped rows", grouped, lanes, 1),
        _after("la_ff_common.c", "heap rows", r"const len_t plen = pivs\[c\]\[LENGTH\];",
               "ZB_COUNT(plen);", 1),
        _after("la_ff_common.c", "dense block", r"const LA_CF_T \* const piv = dm\[c\] - c;",
               "ZB_COUNT_BLOCK(piv + c, ncr - c, mul, nr);", 1),
        Edit("la_ff_common.c", "echelon entry",
             r"(static void LA_FF\(exact_sparse_linear_algebra\)\([^{]*\{)",
             r"\1\n    zb_snapshot(st->in_final_reduction_step);"
             r"\n    zb_phase = st->in_final_reduction_step == 1 ? 2 : 0;", 1),
        Edit("la_ff_common.c", "dense interreduction",
             r"(static LA_CF_T \*\*LA_FF\(interreduce_dense_matrix\)\([^{]*\{)",
             r"\1\n    " + interreduce, 1),
        Edit("la_ff_common.c", "interreduction blocks", BLOCK,
             r"\n        " + interreduce + r"\1", 5),
        # sigf4.c: beside each statement of msolve's own accounting, and inside sg_band_sub,
        # whose callers add what it returns
        Edit("sigf4.c", "signature, a band of rows",
             r"(\n([ \t]*)" + sig + r"(pl|pc\[k\]\[LENGTH\]) \* nz;)",
             r"\1\n\2ZB_SIG(nz, (uint64_t)\3 * nz);", 4),
        Edit("sigf4.c", "signature, one row",
             r"(\n([ \t]*)" + sig + r"(pl|pc\[k\]\[LENGTH\]);)", r"\1\n\2ZB_SIG(1, \3);", 7),
        Edit("sigf4.c", "signature, band kernel, rows",
             r"(\n([ \t]*)return \(uint64_t\)pl \* nz;)",
             r"\n\2ZB_SIG(nz, (uint64_t)pl * nz);\1", 2),
        Edit("sigf4.c", "signature, band kernel, one row",
             r"(\n([ \t]*)return pl;)", r"\n\2ZB_SIG(1, pl);\1", 2),
        Edit("sigf4.c", "signature round end", r"(\n([ \t]*)sg->psubs = sg->nsubs;)",
             r"\n\2zb_sig_round(sg->nsubs);\1", 1),
    ]
    return edits


TREES = {"0.11.0": _tree_0_11(), "0.12.0": _tree_0_12()}


def apply(edits, neogb: pathlib.Path):
    """The edited files and each edit's match count (None where the file is missing)."""
    texts, counts = {}, []
    for edit in edits:
        if edit.file not in texts:
            path = neogb / edit.file
            texts[edit.file] = path.read_text() if path.is_file() else None
        if texts[edit.file] is None:
            counts.append(None)
            continue
        texts[edit.file], matched = re.subn(edit.pattern, edit.replacement, texts[edit.file])
        counts.append(matched)
    return texts, counts


def identify(neogb: pathlib.Path):
    """`(version, edited files)` for the pinned tree `neogb` is, or exit 1 with the differences."""
    lines = []
    for version, edits in TREES.items():
        texts, counts = apply(edits, neogb)
        wrong = [(e, n) for e, n in zip(edits, counts) if n != e.expected]
        if not wrong:
            return version, texts
        shown = "; ".join(
            f"{e.file} {e.name}: " + ("no such file" if n is None else f"matched {n}")
            + f", pinned {e.expected}" for e, n in wrong[:3])
        more = f"; and {len(wrong) - 3} more" if len(wrong) > 3 else ""
        lines.append(f"not {version}: {shown}{more}")
    print(f"{neogb}: not a pinned msolve tree, nothing written\n  " + "\n  ".join(lines),
          file=sys.stderr)
    sys.exit(1)


def patch(neogb: pathlib.Path) -> str:
    """Edit the tree in place and return its version; a tree that is not pinned is left alone."""
    version, texts = identify(neogb)
    for name, text in texts.items():
        (neogb / name).write_text(text)
    return version


FIELDS = ("forward_apps", "forward_products", "newpiv_apps", "newpiv_products",
          "final_apps", "final_products")
SIG_FIELDS = ("sig_apps", "sig_products", "sig_native")


def _marks(log: str, tags: str) -> list:
    # A line can follow msolve's own round text on the same line, so match anywhere.
    marks = []
    for kind, body in re.findall(rf"\b({tags})((?: \w+ -?\d+)+)", log):
        words = body.split()
        marks.append((kind, dict(zip(words[0::2], words[1::2]))))
    return marks


def rounds(log: str) -> list:
    """One record per echelon call: the difference between its snapshot and the next line's."""
    marks = []
    for kind, values in _marks(log, "ZB_ROUND|ZB_COUNT"):
        if kind == "ZB_COUNT":
            values["final"] = "exit"
        marks.append(values)
    if not marks or marks[-1]["final"] != "exit":
        raise ValueError("no ZB_COUNT exit line: the counting build did not finish")
    out = []
    for start, end in zip(marks, marks[1:]):
        record = {key: int(end[key]) - int(start[key]) for key in FIELDS}
        record["final"] = start["final"] == "1"
        out.append(record)
    return out


def sig_rounds(log: str) -> list:
    """One record per signature round of a 0.12.0 run; empty where the engine did not run."""
    marks = _marks(log, "ZB_SIGROUND|ZB_SIG")
    if not marks or marks[-1][0] != "ZB_SIG":
        raise ValueError("no ZB_SIG exit line: not a finished 0.12.0 counting run")
    out, before = [], dict.fromkeys(SIG_FIELDS, 0)
    for kind, values in marks:
        if kind == "ZB_SIGROUND":
            out.append({key: int(values[key]) - int(before[key]) for key in SIG_FIELDS})
            before = values
    return out


def main() -> None:
    if len(sys.argv) != 3:
        print(__doc__, file=sys.stderr)
        sys.exit(2)
    source, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    if scratch.exists():
        print(f"{scratch} exists; choose a fresh directory", file=sys.stderr)
        sys.exit(2)
    # Refuse before copying: an unknown tree leaves no scratch directory behind.
    version, _ = identify(source / "src" / "neogb")
    shutil.copytree(source, scratch, symlinks=True)
    patch(scratch / "src" / "neogb")
    (scratch / "src" / "neogb" / "gb.c").touch()
    if subprocess.run(["make", "-j8"], cwd=scratch, stdout=subprocess.DEVNULL).returncode != 0:
        print(f"make failed in {scratch} (msolve {version})", file=sys.stderr)
        sys.exit(2)
    print(scratch / ".libs" / "msolve")


if __name__ == "__main__":
    main()
