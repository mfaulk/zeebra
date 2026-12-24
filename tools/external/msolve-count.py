#!/usr/bin/env python3
"""Build a work-counting copy of msolve 0.11.0 (#737) or 0.12.0 (#2257).

`provision.sh` keeps both source trees, the 0.12.0 pin and 0.11.0 beside it (#2256).

Copies the source tree, inserts pivot-application and coefficient-product counters into
the exact sparse linear algebra (`laopt 2`), and runs `make`. The copy is a modified GPL
program: it is a private measurement instrument, never installed, linked or distributed.
This script contains no msolve source; it edits by pattern and refuses if a pattern's
match count differs from the release's. The release is recognised by its files: 0.12.0 has
`la_ff_common.c`.

Usage: python3 -I tools/external/msolve-count.py <configured msolve source> <scratch dir>
Run:   LD_LIBRARY_PATH=<scratch>/src/neogb/.libs <scratch>/.libs/msolve -f in.ms -t 1 -g 2
The counts go to stderr on exit as one `ZB_COUNT ...` line. Each echelon call first writes a
`ZB_ROUND ...` line with the totals so far (#1352); `rounds` turns those into per-call counts.

0.12.0 (#2257) has more than one elimination, and the counts follow each. One thread only:
the phase is a global.
- Sparse pivot rows applied one row at a time, through a heap of columns, or to a group of
  interleaved rows: one application per row with a nonzero multiplier, the pivot's stored
  length in products, as in 0.11.0.
- Dense pivot rows (the D block's echelon form and its interreduction): one application per
  row with a nonzero multiplier and the dense span from the pivot column in products. These
  are in the phase totals and again in `dense_apps` / `dense_products`.
- The signature-based F4 keeps its own multiply-add count per round, by the same convention
  for a sparse pivot. `sig_products` is its sum, and a `ZB_ROUND final 2` line opens each
  signature round.
- `linear_substitutes` and `linear_tails` count the input generators replaced by their
  substitute and the basis elements whose tail a linear element rewrote; `ZB_NO_LINEAR=1` in
  the environment skips both mechanisms. A `ZB_RC` line gives a row cache's tries and hits
  where it is dropped. The cache is read-only to the counts: it serves term positions.

Every `sort_r` and `qsort` becomes one stable merge sort (#1352). msolve's comparators have ties,
and the order the platform's unstable `qsort` leaves them in changes which reducers and rows are
built: macOS's counts 2.5% more forward products on `mq-random-10` than the Linux host does, for
the same basis. The stable sort reproduces that host's counts (#737's) on every platform.
"""
import pathlib
import re
import shutil
import subprocess
import sys

COUNTERS = r'''/* zeebra#737 counters: [phase][0] pivot applications, [phase][1] coefficient products.
 * Phase 0: lower rows against known and new pivots. 1: interreduction of new pivots.
 * 2: the final basis reduction. */
#include <stdio.h>
#include <inttypes.h>
uint64_t zb_cnt[3][2];
/* zeebra#2257: applications of dense pivot rows (also in zb_cnt), and the signature rounds'
 * own multiply-adds. */
uint64_t zb_dense[2];
uint64_t zb_sig;
/* Generators replaced by their substitute, and basis elements whose tail a linear element
 * rewrote. ZB_NO_LINEAR in the environment turns both mechanisms off, for an isolating arm. */
uint64_t zb_lin[2];
int zb_phase;
static void zb_line(const char *head) {
    fprintf(stderr, "%s forward_apps %" PRIu64 " forward_products %" PRIu64
        " newpiv_apps %" PRIu64 " newpiv_products %" PRIu64
        " final_apps %" PRIu64 " final_products %" PRIu64
        " dense_apps %" PRIu64 " dense_products %" PRIu64 " sig_products %" PRIu64
        " linear_substitutes %" PRIu64 " linear_tails %" PRIu64 "\n", head,
        zb_cnt[0][0], zb_cnt[0][1], zb_cnt[1][0], zb_cnt[1][1], zb_cnt[2][0], zb_cnt[2][1],
        zb_dense[0], zb_dense[1], zb_sig, zb_lin[0], zb_lin[1]);
}
static void zb_report(void) __attribute__((destructor));
static void zb_report(void) { zb_line("ZB_COUNT"); }
/* #1352: the totals before each echelon call; consecutive lines differ by one call's work.
 * final is 0 for a round, 1 for a final reduction, 2 for a signature round (#2257). */
static void zb_snapshot(int final) {
    char head[32];
    snprintf(head, sizeof head, "ZB_ROUND final %d", final);
    zb_line(head);
}
/* The macros' own names end in two underscores, so an argument cannot name one of them. */
#define ZB_COUNT_N(n, len) do { int zbp__ = zb_phase; uint64_t zbn__ = (uint64_t)(n); \
    __atomic_fetch_add(&zb_cnt[zbp__][0], zbn__, __ATOMIC_RELAXED); \
    __atomic_fetch_add(&zb_cnt[zbp__][1], zbn__ * (uint64_t)(len), __ATOMIC_RELAXED); } while (0)
#define ZB_COUNT(len) ZB_COUNT_N(1, len)
#define ZB_DENSE_N(n, len) do { uint64_t zbd__ = (uint64_t)(n); ZB_COUNT_N(zbd__, len); \
    __atomic_fetch_add(&zb_dense[0], zbd__, __ATOMIC_RELAXED); \
    __atomic_fetch_add(&zb_dense[1], zbd__ * (uint64_t)(len), __ATOMIC_RELAXED); } while (0)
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

# 0.11.0: file -> (reducer-row sites, exact echelon entry points, new-pivot interreduction blocks)
EXPECTED = {"la_ff_16.c": (2, 1, 5), "la_ff_32.c": (9, 1, 5)}

REDUCER_SITE = (r"(\n(\s*)dts\s*=\s*pivs\[i\];)", r"\1\n\2ZB_COUNT(dts[LENGTH]);")


def install_counters(neogb: pathlib.Path, anchor: str) -> None:
    gb = neogb / "gb.c"
    text = gb.read_text()
    if text.count(anchor) != 1:
        sys.exit(f"{gb}: expected one {anchor!r}")
    gb.write_text(text.replace(anchor, COUNTERS + anchor))
    sort_h = neogb / "sort_r.h"
    text = sort_h.read_text()
    if text.count(SORT_GUARD_END) != 1:
        sys.exit(f"{sort_h}: expected one {SORT_GUARD_END!r}")
    sort_h.write_text(text.replace(SORT_GUARD_END, STABLE_SORT + SORT_GUARD_END))


def patch(neogb: pathlib.Path) -> None:
    install_counters(neogb, '#include "la_ff_16.c"')
    for name, expected in EXPECTED.items():
        path = neogb / name
        text = path.read_text()
        text, sites = re.subn(*REDUCER_SITE, text)
        text, entries = re.subn(
            r"(static void exact_sparse_reduced_echelon_form_ff_(?:16|32)\([^{]*\{)",
            r"\1\n    zb_snapshot(st->in_final_reduction_step);"
            r"\n    zb_phase = st->in_final_reduction_step == 1 ? 2 : 0;",
            text,
        )
        text, blocks = re.subn(
            r"(\n\s*/\* interreduce new pivots \*/)", r"\n        zb_phase = 1;\1", text
        )
        if (sites, entries, blocks) != expected:
            sys.exit(f"{path}: matched {(sites, entries, blocks)}, pinned 0.11.0 has {expected}")
        path.write_text(text)


# 0.12.0: (file, pattern, replacement, matches expected). A phase moves from forward to new-pivot
# interreduction only; a final reduction keeps its phase throughout.
INTERREDUCE = "if (zb_phase == 0) zb_phase = 1;"
NO_LINEAR = r'\1if (getenv("ZB_NO_LINEAR") == NULL) \2'
EDITS_012 = [
    # Sparse pivot rows, one row at a time: the 8-, 16-, 17- and 31-bit kernels.
    ("la_ff_8.c", *REDUCER_SITE, 1),
    ("la_ff_16.c", *REDUCER_SITE, 1),
    ("la_ff_32.c", *REDUCER_SITE, 8),
    ("la_ff_small_prime.c", *REDUCER_SITE, 1),
    # The heap kernel for very sparse rows.
    ("la_ff_common.c", r"(\n(\s*)const len_t plen = pivs\[c\]\[LENGTH\];)",
     r"\1\n\2ZB_COUNT(plen);", 1),
    # A group of interleaved rows: one application per row with a nonzero multiplier.
    ("la_ff_common.c", r"(\n(\s*)const len_t len\s+= piv\[LENGTH\];)(?=\n\s*const hm_t \* const ds)",
     r"\1\n\2{ int zr_, zn_ = 0; for (zr_ = 0; zr_ < LA_NR; ++zr_) zn_ += d[zr_] != 0;"
     r" ZB_COUNT_N(zn_, len); }", 1),
    # Dense rows by a block of dense pivots (the D block's interreduction).
    ("la_ff_common.c", r"(\n(\s*)nz\s+\|= mul\[r\];\n\s*\})",
     r"\1\n        { len_t zr_, zn_ = 0; for (zr_ = 0; zr_ < nr; ++zr_) zn_ += mul[zr_] != 0;"
     r" ZB_DENSE_N(zn_, ncr - c); }", 1),
    # A dense row by the dense new pivots (the D block's echelon form), three kernels.
    ("la_ff_small_prime.c", r"(\n(\s*)/\* the pivot starts with 1 in column i \*/)",
     r"\1\n\2ZB_DENSE_N(1, ncr - i);", 1),
    ("la_ff_small_prime.c", r"(\n(\s*)const len_t os\s+= \(ncr - i\) % UNROLL;)",
     r"\1\n\2ZB_DENSE_N(1, ncr - i);", 1),
    ("la_ff_32.c",
     r"(static cf32_t \*reduce_dense_row_by_dense_new_pivots_31_bit\((?:(?!\n\}\n).)*?"
     r"\n(\s*)const int64_t mul = \(int64_t\)dr\[i\];)",
     r"\1\n\2ZB_DENSE_N(1, ncr - i);", 1),
    # Every exact elimination enters here: the rounds, the input's echelon form, the final
    # reduction.
    ("la_ff_common.c", r"(static void LA_FF\(exact_sparse_linear_algebra\)\([^{]*\{)",
     r"\1\n    zb_snapshot(st->in_final_reduction_step);"
     r"\n    zb_phase = st->in_final_reduction_step == 1 ? 2 : 0;", 1),
    ("la_ff_common.c", r"(\n\s*/\* interreduce new pivots \*/)",
     r"\n        " + INTERREDUCE + r"\1", 5),
    ("la_ff_common.c", r"(\n(\s*)dm\s+= LA_FF\(interreduce_dense_matrix\)\(dm, )",
     r"\n\2" + INTERREDUCE + r"\1", 5),
    # The signature rounds count their own multiply-adds; open a record where a round's count
    # is reset and add the count where the round stores it.
    ("sigf4.c", r"(\n(\s*)sg->nsubs = 0;\n\s*sg->nzero = 0;)", r"\n\2zb_snapshot(2);\1", 1),
    ("sigf4.c", r"(\n(\s*)sg->psubs = sg->nsubs;)", r"\n\2zb_sig += sg->nsubs;\1", 1),
    # The two linear mechanisms: count what each changes, and let ZB_NO_LINEAR skip both.
    ("f4.c", r"(\n\s*)(substitute_linear_generators_p\(bs, md\);)", NO_LINEAR, 1),
    ("f4.c", r"(\n\s*)(reduce_tails_by_linear_elements_p\(bs, md,)", NO_LINEAR, 2),
    ("f4.c", r"(\n(\s*)const len_t nln = \(len_t\)nr;)", r"\1\n\2zb_lin[0]++;", 1),
    ("f4.c", r"(\n(\s*)changed = 1;)", r"\n\2zb_lin[1]++;\1", 1),
    # The row cache's own tries and hits, written where a cache is dropped.
    ("meta_data.c", r"(rc_t \*rc = md->rc;\n\s*if \(rc == NULL\) \{\n\s*return;\n\s*\})",
     r'\1\n    fprintf(stderr, "ZB_RC tries %" PRIu64 " hits %" PRIu64 " rows %" PRIu64'
     r' " bytes %" PRIu64 "\\n", rc->tries, rc->hits, rc->nr, rc->bytes);', 1),
]


def patch_012(neogb: pathlib.Path) -> None:
    install_counters(neogb, '#include "la_ff_8.c"')
    for name, pattern, replacement, expected in EDITS_012:
        path = neogb / name
        text, found = re.subn(pattern, replacement, path.read_text(), flags=re.S)
        if found != expected:
            sys.exit(f"{path}: {pattern!r} matched {found}, 0.12.0 has {expected}")
        path.write_text(text)


FIELDS = ("forward_apps", "forward_products", "newpiv_apps", "newpiv_products",
          "final_apps", "final_products")
# 0.12.0 only (#2257); a 0.11.0 log has none of them and reads as zero.
FIELDS_012 = ("dense_apps", "dense_products", "sig_products")


def rounds(log: str) -> list:
    """One record per echelon call: the difference between its snapshot and the next line's."""
    marks = []
    # A snapshot can follow msolve's own round text on the same line, so match anywhere.
    for kind, body in re.findall(r"(ZB_ROUND|ZB_COUNT)((?: \w+ -?\d+)+)", log):
        words = body.split()
        values = dict(zip(words[0::2], words[1::2]))
        if kind == "ZB_COUNT":
            values["final"] = "exit"
        marks.append(values)
    if not marks or marks[-1]["final"] != "exit":
        raise ValueError("no ZB_COUNT exit line: the counting build did not finish")
    out = []
    for start, end in zip(marks, marks[1:]):
        record = {key: int(end[key]) - int(start[key]) for key in FIELDS}
        record.update({key: int(end.get(key, 0)) - int(start.get(key, 0)) for key in FIELDS_012})
        record["final"] = start["final"] == "1"
        record["signature"] = start["final"] == "2"
        out.append(record)
    return out


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    source, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    if scratch.exists():
        sys.exit(f"{scratch} exists; choose a fresh directory")
    shutil.copytree(source, scratch, symlinks=True)
    neogb = scratch / "src" / "neogb"
    (patch_012 if (neogb / "la_ff_common.c").exists() else patch)(neogb)
    (neogb / "gb.c").touch()
    subprocess.run(["make", "-j8"], cwd=scratch, check=True, stdout=subprocess.DEVNULL)
    print(scratch / ".libs" / "msolve")


if __name__ == "__main__":
    main()
