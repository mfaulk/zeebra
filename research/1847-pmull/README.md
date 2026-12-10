# #1847: GF(2^k) carry-less multiplication on aarch64 through PMULL

**Measured at:** before `8e2843b2` (`main`), after `ead28065` (`perf/1847-pmull`, the same tree
plus the `PMULL` branch in `src/fields/binary_field.rs`). No other library file differs.

Apple M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB, macOS arm64), rustc 1.95.0,
release build with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`,
2026-12-10. Unpinned, with other agents building on the machine: every time here is a development
figure. Before and after were interleaved, three repetitions each (`run.sh`). The counts
(targets, zero rows, products) are machine-independent and identical on both sides, and every
row's basis was checked at the planted point (`verified`).

The instrument is #1791's `research/1791-binary-extension-fields/rows.rs`, copied into
`examples/binary_extension_rows.rs` and built with `--features research-sigf4`; there is no
finding note, the figures are here and on #1847.

## Scalar multiply-subtract loop (`--kernel`), ns per product, median of three

| Kernel | Field | before | after |
|---|---|--:|--:|
| `axpy`, the field type | GF(16) `BinaryFieldElement<0b10011>` | 63.85 | 1.23 |
| `axpy`, the field type | GF(256) `Gf256Mq` (0x11D) | 92.76 | 1.22 |
| `axpy`, the field type | GF(256) `Gf256` (0x11B) | 90.41 | 1.23 |
| `axpy`, the field type | GF(31) `Zp31` (control) | 0.51 | 0.51 |
| `pmull-barrett`, #1791's scratch loop | GF(16) | 1.32 | 1.34 |
| `table-row`, #1791's scratch loop | GF(16) | 0.45 | 0.45 |

The field type now runs at the speed of #1791's scratch `PMULL` + Barrett loop, which is the
same arithmetic. The 256-entry product-table row stays about 2.7 times faster (#1791's note, §4).

## One GF(16) row through the signature engine

`mq-n12-m24-s1`, `--field gf16 --engine sig`, one worker. ns per product divides the elimination
clock by `SigF4Statistics::coefficient_products` (59,212,985 on both sides).

| | before | after |
|---|--:|--:|
| process wall (ms), median | 4,158.9 | 87.9 |
| elimination (ms), median | 4,151.0 | 80.0 |
| ns per product, range of three | 69.77–70.18 | 1.35–1.37 |
| elimination share of the engine | 99.8% | 91.1–91.5% |

## Files

| File | What |
|---|---|
| `run.sh` | the interleaved run, given a `before` and an `after` binary |
| `kernel.jsonl` | `--kernel` lines, tagged with `side` and `rep` |
| `rows.jsonl` | the row lines, tagged with `side` and `rep` |
