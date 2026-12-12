# #1364: field operations, transforms and polynomials against arkworks, on the bench host

The finding is
[`docs/research/field-ops-vs-arkworks.md`](../../docs/research/field-ops-vs-arkworks.md), section
*Bench-host read*.

**Measured at:** Zeebra `6f22e1e76cce3726cb87d61c2221fd2126ea1025` (`main`, 0.8.0), `ark-ff` and
`ark-poly` 0.6.0. AMD Threadripper PRO 5995WX (64 cores, 8 CCDs), Linux 7.3.3, rustc 1.99.1,
`--release` (thin LTO), `CARGO_INCREMENTAL=0`, each build in an empty private target directory.
2026-12-12.
**Mode:** pinned, inside a CCD reservation (`tools/bench-reserve.sh`, CCDs 1–2, later 1–4), every
process started with `tools/bench-reserve.sh run`, which holds the per-CCD bench lock. The rest of
the machine was in use by other sessions (load average 5–24, recorded in each `.err`). Not a
`tools/bench-job` publication job.

## Files

| File | What |
|---|---|
| `raw/field-p{1,2,3}.tsv` | `examples/field_vs_arkworks.rs`, the root crate's ISA floor, cpu 8 |
| `raw/asm-p*.tsv`, `raw/noasm-p*.tsv` | `tools/external/ark-asm-driver` with and without `ark-ff`'s `asm`, both built with `-C target-cpu=native`, cpu 8, the two binaries alternating |
| `raw/poly-p{1,2,3}.tsv` | `examples/poly_vs_arkworks.rs max=24 poly-max=20`, both stages, serial, cpu 8 |
| `raw/par-w{1,8,16}-p*.tsv` | `tools/external/ark-poly-driver` (`ark-poly` with `parallel`), `stage3 bn254_fr max=22 poly-max=20`, `RAYON_NUM_THREADS` 1, 8 and 16 on cpus 8, 8–15 and 8–23. One process at 1 worker, three at 8 and 16 |
| `raw/par24-w{8,16}-p1.tsv` | the same driver, `min=24 max=24`, one process each |
| `raw/square-p{1,2,3}.tsv` | `examples/field_square.rs`, cpu 32: the shipped squaring against `mul(a, a)` and `ark-ff` (#1392) |
| `raw/*.err` | each process's header: label, cpu list, start and end time, load average, the harness's own build line |
| `summarize.py` | `tables.md` from `raw/` |
| `tables.md` | generated: `python3 summarize.py raw > tables.md` |

A cell in `tables.md` is the median over a row's processes of the per-process minimum time, and a
ratio is the median of the per-process median-round ratios, `zeebra / ark`, so below 1 means Zeebra
is faster. `ahead` and `behind` start at 5%.

## Reproduction

On the bench host, inside a reservation that covers the cpu lists above, with `$T` a scratch
directory outside the checkout:

```sh
export RUSTC_WRAPPER= CARGO_INCREMENTAL=0
CARGO_TARGET_DIR=$T/main cargo build --locked --release \
  --example field_vs_arkworks --example poly_vs_arkworks --example field_square
(cd tools/external/ark-asm-driver &&
  RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR=$T/asm cargo build --release &&
  RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR=$T/noasm cargo build --release --no-default-features)
(cd tools/external/ark-poly-driver && CARGO_TARGET_DIR=$T/poly cargo build --release)

run() { tools/bench-reserve.sh run zb-1364 "$@"; }
run 8 $T/main/release/examples/field_vs_arkworks                      > raw/field-p1.tsv
run 8 $T/asm/release/field_vs_arkworks_asm                            > raw/asm-p1.tsv
run 8 $T/noasm/release/field_vs_arkworks_asm                          > raw/noasm-p1.tsv
run 8 $T/main/release/examples/poly_vs_arkworks max=24 poly-max=20    > raw/poly-p1.tsv
run 8-15 env RAYON_NUM_THREADS=8 $T/poly/release/poly_vs_arkworks_parallel \
  stage3 bn254_fr max=22 poly-max=20                                  > raw/par-w8-p1.tsv
run 32 $T/main/release/examples/field_square                          > raw/square-p1.tsv
```

One `poly_vs_arkworks` process to `2^24` takes about 50 minutes.
