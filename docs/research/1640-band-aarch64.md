# The four-row band on aarch64: the fallback step loses on Katsura, a NEON step gains (#1640)

**Verdict:** adopted. The aarch64 band uses the NEON step.

**Measured at:** `55a8b08c` (tag `measured/1640-band-neon`, `main` at `55320494` plus the NEON
step), `examples/m34_matrix`, binary SHA-256 `1c3abb99b90de115…`; and `main` at `55320494`,
`dae80a3acd0f0560…`. Both built `CARGO_INCREMENTAL=0 cargo build --release --locked` (Thin LTO,
16 codegen units), rustc 1.95.0, aarch64-apple-darwin.

**Mode:** an Apple M4 Pro laptop (macOS 15.7.3), 2026-12-05, **unpinned** (macOS has no
`taskset`) and not idle: the one-minute load was 2 to 9 over the read. Every figure is a
Zeebra ÷ Zeebra ratio paired inside a repetition, one fresh process a solve, arm order rotated.
A development read that tells a gain from a loss; no time here is a publication figure, and
nothing here was read on x86-64.

**Data:** [`research/1640-band-aarch64/`](../../research/1640-band-aarch64/README.md).

## Outcome

The band has been on by default since #1610. Its step was one AVX2 register, and on any other CPU
a fallback that ran the one-row step on each of a cell's four rows: tested equal, never timed.
Every aarch64 build took that fallback.

- **The fallback is not a gain on aarch64 as a whole.** It is 2% slower than the band off on
  Katsura-12, interval wholly below 1, and 15% faster on Eco-12.
- **A NEON step gains on three rows and costs nothing on the other two**: 1.28× on Katsura-12 and
  Eco-12, 1.14× on Chandrasekhar-H 12, dense MQ-11 and Noon-9 within noise of 1.
- **The NEON step is adopted** and the default stays on. aarch64 takes it wherever the CPU reports
  NEON.

## The read

`m34_matrix --engine adaptive --workers 1` at 2³¹ − 1, nine repetitions. Ratio = the time with
the band off (`--no-band`, the NEON binary) ÷ the arm's time, above 1 faster: the median of the
nine paired ratios with a paired-bootstrap 95% interval.

| Row | band off (s) | `main`, band off | `main`, band on: the fallback step | NEON step |
|---|--:|--:|--:|--:|
| Katsura-12 | 0.985 | 1.005 (0.989–1.010) | **0.981** (0.968–0.985) | **1.278** (1.263–1.288) |
| Eco-12 | 0.654 | 1.006 (0.984–1.020) | 1.150 (1.143–1.169) | **1.283** (1.272–1.310) |
| Chandrasekhar-H 12 | 2.132 | 0.996 (0.995–1.001) | 1.017 (1.015–1.018) | **1.136** (1.124–1.139) |
| dense MQ-11 | 0.706 | 1.000 (0.988–1.009) | 0.998 (0.989–1.007) | 1.003 (0.988–1.007) |
| Noon-9 | 0.562 | 1.013 (0.987–1.031) | 1.006 (0.996–1.031) | 0.999 (0.985–1.029) |

- The basis digest is the same on every arm of every row.
- With the band off, the NEON binary and `main` agree within the interval on every row: the
  change reaches nothing but the band's step.
- Two earlier reads the same day, nine pairs each, agree with this one: `main` alone, band on
  against off (Katsura-12 0.976, Eco-12 1.142), and the NEON step from the uncommitted tree
  (Katsura-12 1.287, Eco-12 1.289, Chandrasekhar-H 12 1.136). Their records are not kept.
- Dense MQ-11 and Noon-9 do not move on any arm. How many of their rows the band sweeps was not
  counted here. x86-64 reads dense MQ-12 and Noon-9 within 2% of 1 as well
  ([`m39-b-band.md`](m39-b-band.md), *Outcome*), and #1639 counts dense MQ.
- The gains are smaller than x86-64's against the same switch (1.22× Chandrasekhar-H, 1.53–1.54×
  Katsura-12 and Eco, [`m39-b-band.md`](m39-b-band.md) §5). The two are different machines and
  sessions, and neither figure says which CPU is faster.

## The step

A band cell is four `u64`, one per row, on a 32-byte boundary. The NEON step loads it as two
128-bit halves and does each in three operations: a widening multiply-add of the pivot value by
the two rows' multipliers (`vmlal_u32`), an unsigned compare against the lane's bound
(`vcgeq_u64`), and a subtract of the bound under that mask. AVX2 has no unsigned 64-bit compare
and needs a sign flip; NEON has one.

The fallback's loop over a cell's four lanes is the lane's own step, `sum.min(sum - bound)` on
`u64`. NEON has no 64-bit minimum, and what the compiler makes of that loop is slower than the
one-row pass on Katsura-12. Its instructions were not read here.

## Tests

- `linalg::lane::band::tests::test_the_detected_step_equals_the_portable_step_cell_for_cell`:
  the detected step against the fallback on sparse and dense pivots, with cells at both ends of
  the lane's range, zero multipliers and a sum that lands on the bound. It runs the AVX2 step on
  x86-64 and the NEON step on aarch64.
- `test_a_band_takes_the_neon_step_on_aarch64`: detection.
- The band's existing tests run every check on the detected step and on the fallback, so on
  aarch64 they now hold the NEON step to the one-row pass: the three sweep tests of
  `linalg::lane::band::tests`, and under `research-sigf4`
  `sigf4::tests::test_the_band_keeps_the_batches_counters_and_basis` (batches, nineteen counters
  and the basis, switch on against off).

## What is not read

- **x86-64.** The NEON step is behind `cfg(target_arch = "aarch64")`; x86-64 compiles the code
  it compiled before, apart from one test. No bench-host read was made and the issue asks for
  none.
- **x86-64 without AVX2, and other targets.** They take the fallback, still untimed. On aarch64 it
  loses on one row of five; whether it does on such a CPU is not known.
- **More than one worker, BabyBear and KoalaBear on aarch64.** One worker at 2³¹ − 1 only.
- **aarch64 Linux.** The step is the same code; the read is one Apple core design.
