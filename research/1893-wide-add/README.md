# #1893: the wide fields' modular add on x86-64, base against the branch-free form

The finding is
[`docs/research/field-ops-vs-arkworks.md`](../../docs/research/field-ops-vs-arkworks.md), section
*4-limb add after #1893*.

**Measured at:** Zeebra `0153ff9fb1f17adf71fc2e754ebdac9c5adaed1a` (the change) against its base
`825111ec5a437a7c36a8b8026065e95f7b693d5e` (`main`). `ark-ff` and `ark-poly` 0.6.0. AMD
Threadripper PRO 5995WX, Linux 7.3.3, rustc 1.99.1, `--release`, `CARGO_INCREMENTAL=0`, both arms
built in one private target directory, the base first. 2026-12-12.
**Mode:** development. Pinned to CPU 60 with `taskset`, no CCD reservation and no bench lock; other
sessions were building on other cores, and this session's own lint ran on CPUs 104-127 during
rounds 2 and 3. Load average 1.4 to 2 at the end.

## Files

| File | What |
|---|---|
| `raw/field-{base,new}-{1,2,3}.tsv` | `examples/field_vs_arkworks.rs`, no arguments, one process per file |
| `raw/poly-{base,new}-{1,2,3}.tsv` | `examples/poly_vs_arkworks.rs`, no arguments, one process per file |
| `raw-double/field-{base,double}-{1,2,3}.tsv` | the same harness at `0e6c4f3501b3f17e34c225a74ec822866d738a8f` (`FiniteField::double`, and an `add_self` row) against the same base binary; CPU 60, base first in rounds 1 and 3 |
| `aarch64/{bn254_fr,bls12_381_fr}.{1,2,3}.tsv` | the harness with `<field> quick` at `a3624ac2` plus the `double` callers' pull request, Apple M4 Pro, macOS, unpinned, load average near 15: the aarch64 development read of 2026-12-24 |
| `summarize.py` | `python3 summarize.py raw --all > tables.txt` |
| `tables.txt` | generated |
| `shapes.rs` | nine shapes of a 4-limb add in one file, timed in the harness's loop, and four of them on `x + x`: `rustc --edition 2021 -C opt-level=3 shapes.rs` |

The arms alternate: base then new in rounds 1 and 3, new then base in round 2. A cell in
`tables.txt` is the median over an arm's three processes of the harness's minimum time (ns for the
field rows, the row's own unit for the others); `new/base` is the ratio of those medians and
`vs ark` the median of each process's `zeebra / ark`.
