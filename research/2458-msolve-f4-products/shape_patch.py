#!/usr/bin/env python3
"""#2458: make a `tools/external/msolve-count.py` copy of msolve 0.12.0 print each matrix's split.

    python3 -I shape_patch.py <counting copy>     # then `make` runs in the copy

After the counting copy's own snapshot line in the exact elimination's entry point it writes
`ZB_SHAPE nru U nrl L ncl A ncr B nnz_upper X nnz_lower Y` to stderr: reducer rows, rows to be
reduced, pivot columns, the other columns, and the stored entries of each block of rows. The copy
stays a private measurement instrument (see `msolve-count.py`); this file holds no msolve source.
"""
import pathlib
import subprocess
import sys

ANCHOR = "    zb_phase = st->in_final_reduction_step == 1 ? 2 : 0;\n"
SHAPE = r'''    { /* zeebra#2458 */
        unsigned long long zbu__ = 0, zbl__ = 0;
        for (len_t zbi__ = 0; zbi__ < mat->nru; ++zbi__) zbu__ += mat->rr[zbi__][LENGTH];
        for (len_t zbi__ = 0; zbi__ < mat->nrl; ++zbi__) zbl__ += mat->tr[zbi__][LENGTH];
        fprintf(stderr, "ZB_SHAPE nru %llu nrl %llu ncl %llu ncr %llu nnz_upper %llu nnz_lower %llu\n",
            (unsigned long long)mat->nru, (unsigned long long)mat->nrl,
            (unsigned long long)mat->ncl, (unsigned long long)mat->ncr, zbu__, zbl__);
    }
'''


def main():
    copy = pathlib.Path(sys.argv[1])
    path = copy / "src/neogb/la_ff_common.c"
    text = path.read_text()
    if "zeebra#2458" not in text:
        if text.count(ANCHOR) != 1:
            raise SystemExit(f"{path}: expected the snapshot anchor once, found {text.count(ANCHOR)}")
        path.write_text(text.replace(ANCHOR, ANCHOR + SHAPE))
    subprocess.run(["make", "-j8"], cwd=copy, check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
