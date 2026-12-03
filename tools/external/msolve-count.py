#!/usr/bin/env python3
"""Build a work-counting copy of the provisioned msolve 0.11.0 (#737).

Copies the source tree, inserts pivot-application and coefficient-product counters into
the exact sparse linear algebra (`laopt 2`), and runs `make`. The copy is a modified GPL
program: it is a private measurement instrument, never installed, linked or distributed.
This script contains no msolve source; it edits by pattern and refuses if a pattern's
match count differs from the pinned release's.

Usage: python3 -I tools/external/msolve-count.py <msolve-0.11.0 source> <scratch dir>
Run:   LD_LIBRARY_PATH=<scratch>/src/neogb/.libs <scratch>/.libs/msolve -f in.ms -t 1 -g 2
The counts go to stderr on exit as one `ZB_COUNT ...` line. Each echelon call first writes a
`ZB_ROUND ...` line with the totals so far (#1352); `rounds` turns those into per-call counts.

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

# file -> (reducer-row sites, exact echelon entry points, new-pivot interreduction blocks)
EXPECTED = {"la_ff_16.c": (2, 1, 5), "la_ff_32.c": (9, 1, 5)}


def patch(neogb: pathlib.Path) -> None:
    gb = neogb / "gb.c"
    text = gb.read_text()
    anchor = '#include "la_ff_16.c"'
    if text.count(anchor) != 1:
        sys.exit(f"{gb}: expected one {anchor!r}")
    gb.write_text(text.replace(anchor, COUNTERS + anchor))
    sort_h = neogb / "sort_r.h"
    text = sort_h.read_text()
    if text.count(SORT_GUARD_END) != 1:
        sys.exit(f"{sort_h}: expected one {SORT_GUARD_END!r}")
    sort_h.write_text(text.replace(SORT_GUARD_END, STABLE_SORT + SORT_GUARD_END))
    for name, expected in EXPECTED.items():
        path = neogb / name
        text = path.read_text()
        text, sites = re.subn(
            r"(\n(\s*)dts\s*=\s*pivs\[i\];)", r"\1\n\2ZB_COUNT(dts[LENGTH]);", text
        )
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


FIELDS = ("forward_apps", "forward_products", "newpiv_apps", "newpiv_products",
          "final_apps", "final_products")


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
        record["final"] = start["final"] == "1"
        out.append(record)
    return out


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    source, scratch = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
    if scratch.exists():
        sys.exit(f"{scratch} exists; choose a fresh directory")
    shutil.copytree(source, scratch, symlinks=True)
    patch(scratch / "src" / "neogb")
    (scratch / "src" / "neogb" / "gb.c").touch()
    subprocess.run(["make", "-j8"], cwd=scratch, check=True, stdout=subprocess.DEVNULL)
    print(scratch / ".libs" / "msolve")


if __name__ == "__main__":
    main()
