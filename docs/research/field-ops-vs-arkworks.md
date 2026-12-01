# Field operations, transforms and polynomials against arkworks: a laptop development read (#1364)

**Measured at:** stage 1 at `3cc32d41` (`src/` as on `origin/main`; the harness,
`examples/field_vs_arkworks.rs`, is the only addition). Stages 3–4 at `f2ca942e` for `src/`, with
the harness `examples/poly_vs_arkworks.rs` as merged here (it has not changed since the run).
`ark-ff` and `ark-poly` 0.6.0, features `std` only (no `asm`), except the `parallel` rows, which
come from `tools/external/ark-poly-driver`.
**Mode:** development, on a laptop (Apple M4 Pro, 14 cores, macOS). Unpinned, unreserved. Built
with `--release` (thin LTO, 16 codegen units), not the repository's `release-fat` publication
profile. The stage 3–4 runs shared the machine with other agents' jobs at a load average of 16–21,
so only the paired ratios carry over, and the absolute times do not. **No figure here decides
anything;** the deciding run is the bench host's (below).
**Issue:** #1364, under the arkworks tracker #1363.

## Scope

Stage 1 of #1364: every field operation the two libraries share, over BN254 Fr and BLS12-381 Fr,
both declared to `ark-ff` from their moduli through `MontConfig`. Stage 2, the `asm` arm, is the
harness and build path in *The `asm` arm* below; its timings need an x86-64 host. Stage 3, the
`ark-poly` transforms and dense polynomials, is *Transforms and polynomials*. Stage 4, the word-size
fields, is *Word-size fields*.

Every operation is checked against the other implementation on random and boundary operands
(0, 1, -1) before timing, and the same checks run as the example's unit tests in CI:
`cargo test --example field_vs_arkworks`.

## Method

`examples/field_vs_arkworks.rs` times both arms of a row back to back inside each round, so load
drift lands on both alike. Each arm's figure is its minimum over at most 31 samples of at least
0.2 ms. The **ratio** is `zeebra / ark` per round, so below 1 means Zeebra is faster. The table
gives the median across the three processes of each process's median-round ratio, and the median
ns/op. The three processes agreed to within 0.05 on every row.

```text
cargo run --release --example field_vs_arkworks            # both fields, batch sizes to 2^20
cargo run --release --example field_vs_arkworks -- quick   # batch sizes to 2^14
```

## Results

ns per operation (batch inversion: per element inverted).

| Op | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| `mul_chain` (latency) | 11.3 | 12.6 | 0.89 | 10.5 | 11.5 | 0.84 | ahead |
| `mul` (throughput) | 9.5 | 9.3 | 1.02 | 9.3 | 9.4 | 0.98 | parity |
| `square` | 8.3 | 8.7 | 0.96 | 8.8 | 9.4 | 0.95 | ahead, slightly |
| `add` | 1.3 | 1.3 | 1.03 | 1.3 | 1.2 | 1.14 | behind, ≤ 1.14x |
| `sub` | 2.0 | 1.8 | 1.09 | 2.0 | 1.9 | 1.10 | behind, 1.10x |
| `neg` | 1.7 | 1.2 | 1.44 | 1.8 | 1.2 | 1.45 | **behind, 1.45x** |
| `double` (Zeebra: `a + a`) | 1.6 | 1.5 | 1.03 | 1.6 | 1.6 | 1.04 | parity |
| `inverse` | 686 | 1 694 | 0.41 | 698 | 1 785 | 0.38 | ahead, 2.5x |
| `pow` (254-bit exponent) | 4 961 | 4 973 | 1.00 | 4 831 | 4 847 | 0.98 | parity |
| `sqrt` (squares only) | 26 057 | 7 752 | 3.36 | 28 352 | 8 496 | 3.29 | **behind, 3.3x** |
| `batch_inverse/2^8` | 40.0 | 38.7 | 1.04 | 39.7 | 37.9 | 1.03 | parity |
| `batch_inverse/2^10` | 38.1 | 34.2 | 1.08 | 38.1 | 34.7 | 1.10 | behind |
| `batch_inverse/2^12` | 37.8 | 33.2 | 1.13 | 38.2 | 34.3 | 1.12 | behind, 1.13x |
| `batch_inverse/2^14` | 37.6 | 32.6 | 1.15 | 38.3 | 33.9 | 1.13 | behind, 1.14x |
| `batch_inverse/2^16` | 38.1 | 33.3 | 1.15 | 39.4 | 34.9 | 1.13 | behind, 1.14x |
| `batch_inverse/2^18` | 39.4 | 34.3 | 1.14 | 40.5 | 35.6 | 1.14 | behind, 1.14x |
| `batch_inverse/2^20` | 38.2 | 33.4 | 1.13 | 39.2 | 34.6 | 1.14 | behind, 1.14x |

## What the rows say

- **Multiplication, squaring, exponentiation:** at or ahead of `ark-ff`. The latency chain is
  10–16% faster, which is the CIOS kernel; throughput is at parity.
- **Inversion:** 2.5x ahead, the batched-step binary GCD of #1366.
- **`sqrt`, 3.3x behind.** Structural, not noise: `fields::sqrt` raises to `m` and to `(m+1)/2`
  separately (two exponentiations where `ark-ff` takes one, `a^((m-1)/2)`, and derives both), then
  draws a fresh quadratic non-residue by rejection on every call (each candidate a Legendre symbol,
  that is another exponentiation, plus `z^m`). `ark-ff` reads `g^m` from its precomputation. At about
  5 µs per 254-bit exponentiation, that is roughly five against one and a half.
- **`neg`, 1.45x behind.** `Neg` is `ZERO - self`, a full borrow-propagating subtraction and
  conditional add-back; `ark-ff` computes `p - a` on a nonzero `a`.
- **`add`, `sub`, 1.03–1.14x behind** at about 1–2 ns per operation, where a laptop's noise floor is
  a material fraction. The bench host decides whether these are rows at all.
- **Batch inversion, 1.13x behind from 2^12 up,** although Zeebra's single inversion is 2.5x
  faster. The difference is per element, about 4.5 ns of the 38, so it is the prefix and backward
  loops of `fields::batch_inverse`, not the one inversion.

## The `asm` arm (stage 2)

`ark-ff` 0.6 has hand-written x86-64 assembly for Montgomery `mul` and `square` at 2–6 limbs. Its
`asm` feature also routes the big-integer add-with-carry through `_addcarry_u64`, so `add`, `sub`
and `double` change too, and everything built on `mul` follows. The arm is
`tools/external/ark-asm-driver`, which builds `examples/field_vs_arkworks.rs` unchanged as the
binary `field_vs_arkworks_asm`, with the `asm` feature on by default.

**What #1364 assumed and what holds in 0.6.0:**

- **No nightly toolchain.** The macros emit `core::arch::asm!`, which has been stable since Rust
  1.59. The driver builds on the stable toolchain the root crate uses.
- **A separate crate is required, not just a separate binary.** `#[derive(MontConfig)]` emits
  `cfg(feature = "asm")` into the crate that *declares* the field, so the feature has to belong to
  that crate. The root crate should not grow a feature of that name. It also could not switch one
  on, because the root's `ark-ff` is a dev-dependency.
- **The declaring crate must depend on `ark-std`.** The macros expand to an unqualified
  `ark_std::arch::asm!`. Without `ark-std` the asm build fails with `E0433`, while the plain build
  compiles because it never expands them.
- **`bmi2` and `adx` are compile-time conditions** (`target_feature`), not runtime detection. A
  default x86-64 build compiles the assembly out without any warning. The harness therefore
  refuses to run, exiting with status 2, when the `asm` feature is on but the assembly is not live.
  Its header prints `asm (live)` when it is.

**Build and run, on the bench host:**

```text
cd tools/external/ark-asm-driver
RUSTFLAGS="-C target-cpu=native" cargo build --profile release-fat                        # asm
RUSTFLAGS="-C target-cpu=native" cargo build --profile release-fat --no-default-features  # same flags, no asm
```

The paired read is the asm binary against the `--no-default-features` binary. Both are built with
the same `RUSTFLAGS`, so the `ark` column moves only because of the assembly. The `zeebra` column in
both is Zeebra built for `native`, not for the root's ISA floor, and the header says so ("RUSTFLAGS
probably displaced the ISA floor"). Compare Zeebra with the asm arm only inside one binary, as
every row already does.

**On this laptop, nothing in the asm arm can be timed.** An arm64 build compiles the assembly out
and refuses to run, as intended. Under Rosetta 2, an `x86_64-apple-darwin` build with
`+bmi2,+adx` dies with `SIGILL` (exit 132): Rosetta exposes no leaf-7 CPUID features, so it has no
BMI2, ADX or AVX2 (`arch -x86_64 sysctl machdep.cpu.features`). A static
`x86_64-unknown-linux-musl` build with `+bmi2,+adx` links with `rust-lld`, but it has not been run:
QEMU user mode (`-cpu max`), the one local emulator with ADX, was out of reach because Docker's
daemon hung.

**The assembly path agrees with Zeebra on the bench host** (Threadripper PRO 5995WX, rustc 1.99.1,
this branch rebased onto `b0655a74`). With `RUSTFLAGS="-C target-cpu=native"`, the driver's
`cargo test --release` passes both field checks in the asm build, and the binary's header prints
`asm (live)`. Built without those flags, the same binary exits with status 2 and the rebuild
message, so the refusal works on x86-64 too. No timing was taken: that run was not under a
reservation.

## Transforms and polynomials (stage 3)

`examples/poly_vs_arkworks.rs` pairs Zeebra's public transform and polynomial API with `ark-poly`
0.6.0 over the same two fields, at `n = 2^10` to `2^24` for the transforms and `2^10` to `2^20` for
the polynomial operations. The laptop stopped there because of time, not memory (it has 48 GB). At
`2^24`, one transform takes 5–9 s per arm. The one process over both fields at `2^20` and above
took about 45 minutes under the load above, and a `2^22` division would take about 40 s per call.

| Row | Zeebra | `ark-poly` |
|---|---|---|
| `fft` | `evaluate` over an `FFTDomain` | `Radix2EvaluationDomain::fft` |
| `ifft` | `interpolate` | `ifft` |
| `coset_fft` | scale coefficient `i` by `g^i`, then `evaluate` | `fft` over `get_coset(g)` |
| `eval_domain` | `evaluate`, `n / 2` coefficients over `n` points | `evaluate_over_domain_by_ref` |
| `mul` | `&a * &b`, `n / 2` coefficients each | `&a * &b` |
| `divrem` | `Polynomial::div_with_remainder`, `n` by `n / 2` | `DenseOrSparsePolynomial::divide_with_q_and_r` |

- **Interpolation is the `ifft` row.** `Evaluations::interpolate` is `ifft_in_place` on the same
  vector, and Zeebra's `interpolate` is its inverse transform, so a separate row would time the
  same code twice.
- **Zeebra has no coset transform.** Its `coset_fft` arm is the composition a caller would write on
  the public API. That composition pays a copy that `ark-poly` does not, because
  `UnivariatePolynomial::new` copies its slice and the owning constructor is crate-private.
- **Domains are built outside the timed region in both arms.** Zeebra's `FFTDomain` holds all `n`
  powers, which are its twiddle table. `ark-poly`'s domain is a few scalars, and it recomputes its
  twiddles on every call. Both arms use the same root: Zeebra's domain is built from ark's
  `group_gen`. `mul` builds its domain inside the call in both libraries.
- **Every row is cross-checked before it is timed.** Each output is compared element by element
  with the other arm's, quotient and remainder separately. The unit tests repeat the checks at
  `2^2`, `2^4` and `2^10`, where ark's division takes its Hensel route.

**Method.** This follows stage 1, with one change: the rounds interleave inside a row rather than
across rows, and they alternate which arm goes first. A row's ratio is the median of its per-round
`zeebra / ark` ratios. Sizes up to `2^18` come from three fresh processes of five rounds, and the
table gives the median across them. Sizes `2^20` and up come from one process of five rounds at
`2^20` and three above. Times are the median of each process's per-arm minimum. Under this load
they can disagree with the paired ratio, which is the figure to read. **Read** averages the two
fields: *ahead, 1.2x* means Zeebra takes 1/1.2 of ark's time. Bold marks a gap of 1.2x or more.

```text
cargo run --release --example poly_vs_arkworks -- stage3 max=18 poly-max=18    # x3
cargo run --release --example poly_vs_arkworks -- stage3 min=20 max=24 poly-max=20
```

**`fft`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 74 µs | 89 µs | 0.83 | 74 µs | 88 µs | 0.85 | ahead, 1.19x |
| 2^12 | 419 µs | 447 µs | 0.95 | 370 µs | 452 µs | 0.84 | ahead, 1.12x |
| 2^14 | 2.7 ms | 2.3 ms | 1.18 | 2.5 ms | 2.3 ms | 1.09 | behind, 1.14x |
| 2^16 | 13.4 ms | 11.0 ms | 1.21 | 12.7 ms | 11.1 ms | 1.15 | behind, 1.18x |
| 2^18 | 74.2 ms | 79.5 ms | 1.12 | 78.0 ms | 64.7 ms | 1.05 | behind, 1.08x |
| 2^20 | 367.1 ms | 305.1 ms | 1.20 | 294.3 ms | 327.0 ms | 1.26 | **behind, 1.23x** |
| 2^22 | 1.86 s | 1.41 s | 1.31 | 1.67 s | 1.25 s | 1.30 | **behind, 1.30x** |
| 2^24 | 8.18 s | 5.17 s | 1.46 | 7.38 s | 5.00 s | 1.46 | **behind, 1.46x** |

**`ifft`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 127 µs | 91 µs | 1.39 | 126 µs | 90 µs | 1.39 | **behind, 1.39x** |
| 2^12 | 636 µs | 466 µs | 1.36 | 584 µs | 453 µs | 1.29 | **behind, 1.33x** |
| 2^14 | 3.5 ms | 2.4 ms | 1.45 | 3.4 ms | 2.4 ms | 1.43 | **behind, 1.44x** |
| 2^16 | 17.1 ms | 11.8 ms | 1.62 | 16.8 ms | 11.7 ms | 1.48 | **behind, 1.55x** |
| 2^18 | 111.9 ms | 81.6 ms | 1.26 | 107.3 ms | 77.0 ms | 1.56 | **behind, 1.41x** |
| 2^20 | 453.3 ms | 333.9 ms | 1.37 | 374.9 ms | 339.3 ms | 1.27 | **behind, 1.32x** |
| 2^22 | 2.20 s | 1.50 s | 1.47 | 1.88 s | 1.33 s | 1.43 | **behind, 1.45x** |
| 2^24 | 8.90 s | 5.69 s | 1.57 | 8.33 s | 5.10 s | 1.69 | **behind, 1.63x** |

**`coset_fft`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 103 µs | 112 µs | 0.92 | 103 µs | 112 µs | 0.92 | ahead, 1.09x |
| 2^12 | 532 µs | 543 µs | 0.97 | 482 µs | 551 µs | 0.88 | parity to ahead |
| 2^14 | 3.1 ms | 2.6 ms | 1.21 | 3.0 ms | 2.7 ms | 1.12 | behind, 1.16x |
| 2^16 | 15.4 ms | 12.6 ms | 1.20 | 14.9 ms | 12.6 ms | 1.21 | behind, 1.20x |
| 2^18 | 102.0 ms | 81.7 ms | 1.19 | 98.0 ms | 78.7 ms | 1.23 | behind, 1.21x |
| 2^20 | 443.4 ms | 349.6 ms | 1.27 | 414.0 ms | 298.2 ms | 1.18 | behind, 1.22x |
| 2^22 | 2.06 s | 1.54 s | 1.34 | 1.75 s | 1.35 s | 1.30 | **behind, 1.32x** |
| 2^24 | 8.88 s | 5.56 s | 1.48 | 8.11 s | 5.46 s | 1.50 | **behind, 1.49x** |

**`eval_domain`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 73 µs | 89 µs | 0.82 | 74 µs | 88 µs | 0.81 | ahead, 1.23x |
| 2^12 | 407 µs | 444 µs | 0.91 | 367 µs | 445 µs | 0.82 | ahead, 1.16x |
| 2^14 | 2.6 ms | 2.3 ms | 1.15 | 2.4 ms | 2.3 ms | 1.08 | behind, 1.12x |
| 2^16 | 12.6 ms | 11.0 ms | 1.15 | 12.2 ms | 11.0 ms | 1.12 | behind, 1.14x |
| 2^18 | 74.5 ms | 66.7 ms | 1.29 | 81.2 ms | 69.4 ms | 1.11 | behind, 1.20x |
| 2^20 | 370.3 ms | 322.5 ms | 1.15 | 372.7 ms | 279.5 ms | 1.22 | behind, 1.19x |

**`mul`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 335 µs | 284 µs | 1.23 | 328 µs | 283 µs | 1.16 | behind, 1.20x |
| 2^12 | 1.9 ms | 1.5 ms | 1.29 | 1.8 ms | 1.5 ms | 1.12 | behind, 1.21x |
| 2^14 | 9.6 ms | 7.3 ms | 1.31 | 9.4 ms | 7.4 ms | 1.27 | **behind, 1.29x** |
| 2^16 | 59.8 ms | 38.8 ms | 1.48 | 54.1 ms | 42.3 ms | 1.28 | **behind, 1.38x** |
| 2^18 | 346.3 ms | 253.5 ms | 1.24 | 327.2 ms | 252.1 ms | 1.31 | **behind, 1.27x** |
| 2^20 | 1.26 s | 961.5 ms | 1.30 | 1.01 s | 792.8 ms | 1.27 | **behind, 1.29x** |

**`divrem`**

| n | BN254 Zeebra | BN254 ark | BN254 ratio | BLS12-381 Zeebra | BLS12-381 ark | BLS12-381 ratio | Read |
|---|---:|---:|---:|---:|---:|---:|---|
| 2^10 | 3.3 ms | 2.5 ms | 1.30 | 3.3 ms | 2.5 ms | 1.29 | **behind, 1.29x** |
| 2^12 | 17.6 ms | 12.5 ms | 1.41 | 18.0 ms | 13.5 ms | 1.39 | **behind, 1.40x** |
| 2^14 | 119.9 ms | 76.3 ms | 1.43 | 115.8 ms | 77.3 ms | 1.39 | **behind, 1.41x** |
| 2^16 | 631.5 ms | 450.9 ms | 1.43 | 612.8 ms | 458.6 ms | 1.38 | **behind, 1.40x** |
| 2^18 | 2.91 s | 2.05 s | 1.40 | 2.96 s | 2.17 s | 1.39 | **behind, 1.40x** |
| 2^20 | 10.38 s | 7.41 s | 1.40 | 8.69 s | 6.33 s | 1.38 | **behind, 1.39x** |


### What the stage-3 rows say

- **Forward transform: ahead at `2^10`–`2^12`, behind from `2^14`,** by 1.1–1.2x up to `2^20` and
  1.46x at `2^24`. The small-size lead is the precomputed domain: ark computes its twiddles on
  every call, and Zeebra reads them. The large-size loss is a hypothesis, not a measurement. Zeebra
  reads its `n`-element table at stride `n / m` on every pass, and at `2^24` that table is another
  512 MiB on top of the data. `ark-poly` compacts its twiddles to a contiguous vector once the
  stride is large (`MIN_NUM_CHUNKS_FOR_COMPACTION` in its `radix2/fft.rs`). This row is #1367's
  single-thread half.
- **Inverse transform: behind at every size, 1.3–1.6x,** including the sizes where the forward
  transform is ahead. `interpolate` rebuilds the inverse domain with a batch inversion on every
  call (`FFTDomain::inverse`). At `2^10` that inversion is about the whole difference between
  Zeebra's `ifft` and `fft`. Filed as **#1465**: for a power-sequence domain the inverse table is
  the same table reversed, so no inversion is needed.
- **Coset evaluation and evaluation over a domain follow the forward transform.** The coset row
  also pays the scaling pass and the extra copy. Zeebra is ahead only at `2^10`, where ark's coset
  path also scales and computes its twiddles.
- **Dense multiply: behind at every size, 1.2–1.4x.** Each product makes two forward transforms
  and one inverse, and builds its `n`-power domain inside the call. So it carries #1465 once and
  the forward transform's large-size gap twice.
- **Division with remainder: behind at every size, about 1.4x, and flat.** Zeebra picks long
  division or Newton iteration by its measured crossover. `ark-poly` takes its Hensel (Newton)
  route for every divisor here, since all have degree 256 or more. Both Newton routes are built
  from products, so the gap is likely the multiply's, plus a little more. Re-read it after #1465
  and #1367 before treating it as a row of its own.

### `ark-poly` with `parallel` (BN254 Fr)

The same harness built by `tools/external/ark-poly-driver`, which turns on `ark-poly`'s and
`ark-ff`'s `parallel` features. One process per worker count, five rounds (three from `2^22`), over
BN254 Fr only, to `2^22` for the transforms and `2^20` for the polynomial rows. Zeebra is serial in
both, and its column is from the 1-worker process. `coset_fft` and `eval_domain` follow `fft` here
too and are left out. At 8 workers, the other jobs on the machine (load 12–15) were competing for
the same cores, so the 8-worker ratios understate what `ark-poly` gets from 8 idle cores.

```text
cd tools/external/ark-poly-driver
RAYON_NUM_THREADS=1 cargo run --release -- stage3 bn254_fr max=22 poly-max=20
RAYON_NUM_THREADS=8 cargo run --release -- stage3 bn254_fr max=22 poly-max=20
```

| Op | n | Zeebra (serial) | ark, 1 worker | ratio | ark, 8 workers | ratio | Read at 8 |
|---|---|---:|---:|---:|---:|---:|---|
| `fft` | 2^10 | 74 µs | 205 µs | 0.38 | 147 µs | 0.46 | ahead, 2.20x |
| `ifft` | 2^10 | 125 µs | 301 µs | 0.43 | 137 µs | 0.67 | ahead, 1.50x |
| `mul` | 2^10 | 326 µs | 821 µs | 0.37 | 586 µs | 0.51 | ahead, 1.97x |
| `divrem` | 2^10 | 3.2 ms | 7.7 ms | 0.42 | 5.9 ms | 0.53 | ahead, 1.88x |
| `fft` | 2^12 | 371 µs | 1.2 ms | 0.30 | 468 µs | 0.77 | ahead, 1.31x |
| `ifft` | 2^12 | 587 µs | 1.4 ms | 0.41 | 575 µs | 0.95 | parity |
| `mul` | 2^12 | 1.8 ms | 4.1 ms | 0.43 | 1.7 ms | 0.98 | parity |
| `divrem` | 2^12 | 16.8 ms | 33.8 ms | 0.51 | 17.1 ms | 0.94 | ahead, 1.06x |
| `fft` | 2^14 | 2.5 ms | 4.7 ms | 0.52 | 1.2 ms | 1.96 | **behind, 1.96x** |
| `ifft` | 2^14 | 3.3 ms | 5.5 ms | 0.59 | 1.3 ms | 2.51 | **behind, 2.51x** |
| `mul` | 2^14 | 9.4 ms | 16.9 ms | 0.55 | 4.2 ms | 2.15 | **behind, 2.15x** |
| `divrem` | 2^14 | 81.4 ms | 140.1 ms | 0.63 | 42.9 ms | 1.82 | **behind, 1.82x** |
| `fft` | 2^16 | 12.7 ms | 18.9 ms | 0.65 | 4.0 ms | 2.99 | **behind, 2.99x** |
| `ifft` | 2^16 | 16.6 ms | 19.5 ms | 0.75 | 4.2 ms | 3.77 | **behind, 3.77x** |
| `mul` | 2^16 | 44.3 ms | 69.1 ms | 0.60 | 13.4 ms | 3.19 | **behind, 3.19x** |
| `divrem` | 2^16 | 400.9 ms | 574.5 ms | 0.75 | 129.8 ms | 2.82 | **behind, 2.82x** |
| `fft` | 2^18 | 61.9 ms | 76.2 ms | 0.82 | 17.8 ms | 3.32 | **behind, 3.32x** |
| `ifft` | 2^18 | 75.9 ms | 73.9 ms | 0.94 | 18.8 ms | 3.85 | **behind, 3.85x** |
| `mul` | 2^18 | 206.3 ms | 182.2 ms | 0.89 | 57.4 ms | 3.43 | **behind, 3.43x** |
| `divrem` | 2^18 | 1.98 s | 2.17 s | 0.92 | 485.3 ms | 3.36 | **behind, 3.36x** |
| `fft` | 2^20 | 289.6 ms | 237.4 ms | 1.06 | 67.1 ms | 3.85 | **behind, 3.85x** |
| `ifft` | 2^20 | 337.2 ms | 283.4 ms | 1.22 | 70.3 ms | 4.55 | **behind, 4.55x** |
| `mul` | 2^20 | 872.8 ms | 655.3 ms | 1.33 | 212.8 ms | 4.08 | **behind, 4.08x** |
| `divrem` | 2^20 | 7.57 s | 5.24 s | 1.44 | 1.82 s | 4.10 | **behind, 4.10x** |
| `fft` | 2^22 | 1.29 s | 947.3 ms | 1.37 | 231.7 ms | 5.43 | **behind, 5.43x** |
| `ifft` | 2^22 | 1.52 s | 986.4 ms | 1.54 | 242.5 ms | 6.18 | **behind, 6.18x** |

- **`ark-poly`'s `parallel` build is slower at one worker than its serial build,** by 2–3x at
  `2^10`–`2^14`, and it gets back to the serial build's figures only from `2^18`. The extra cost
  is rayon's, paid even with one thread. So a caller who builds `ark-poly` with `parallel` and
  transforms small vectors loses time, and Zeebra is ahead of it there.
- **At 8 workers, `ark-poly` passes Zeebra between `2^12` and `2^14`.** From `2^16` on, Zeebra is
  3–6x behind, and the gap widens with `n`. This is #1367's multicore half, and it is the largest
  gap in the whole comparison. It was expected, since Zeebra's transform has no parallel path.

## Word-size fields (stage 4)

One confirming arm at each word size, from the same harness. BabyBear (`2^31 - 2^27 + 1`,
`BabyBear`) and Goldilocks (`2^64 - 2^32 + 1`, `Zp18446744069414584321`) are each paired with two
`ark-ff` 0.6.0 representations. One is the one-limb Montgomery `Fp64<MontBackend<_, 1>>`. The other
is `SmallFp`, which 0.6.0 does have: `#[derive(SmallFpConfig)]` stores a `u32` for BabyBear and a
`u64` for Goldilocks. Each arm is cross-checked against Zeebra on multiplication and on every
stage-3 operation.

The rows are `mul_chain` (a dependent chain, which measures latency), `mul` (independent products,
which measures throughput, over 4096 operands) and `fft`. Each pairing has its own Zeebra figure;
the table shows the one from the `Fp64` pairing. Sizes up to `2^18` come from three processes, and
`2^20` and `2^22` from one.

| Field | Op | n | Zeebra | ark `Fp64` | ratio | ark `SmallFp` | ratio | Read |
|---|---|---|---:|---:|---:|---:|---:|---|
| BabyBear | `mul_chain` | 4096 | 3.45 ns | 3.47 ns | 0.99 | 3.98 ns | 0.86 | parity / ahead |
| BabyBear | `mul` | 4096 | 0.56 ns | 0.61 ns | 0.93 | 0.61 ns | 0.95 | ahead, slightly |
| BabyBear | `fft` | 2^10 | 6.4 µs | 8.2 µs | 0.78 | 8.5 µs | 0.76 | ahead, 1.3x |
| BabyBear | `fft` | 2^12 | 30 µs | 37 µs | 0.80 | 38 µs | 0.78 | ahead, 1.3x |
| BabyBear | `fft` | 2^14 | 132 µs | 175 µs | 0.75 | 170 µs | 0.79 | ahead, 1.3x |
| BabyBear | `fft` | 2^16 | 675 µs | 874 µs | 0.78 | 807 µs | 0.84 | ahead, 1.2x |
| BabyBear | `fft` | 2^18 | 3.7 ms | 4.2 ms | 0.87 | 3.8 ms | 0.95 | ahead, 1.1x |
| BabyBear | `fft` | 2^20 | 17.5 ms | 20.0 ms | 0.89 | 18.4 ms | 0.93 | ahead, 1.1x |
| BabyBear | `fft` | 2^22 | — | 95 ms | 1.41 | 79 ms | 1.54 | **unsettled** |
| Goldilocks | `mul_chain` | 4096 | 3.26 ns | 4.02 ns | 0.81 | 3.55 ns | 0.92 | ahead, 1.1–1.2x |
| Goldilocks | `mul` | 4096 | 0.74 ns | 0.83 ns | 0.90 | 0.77 ns | 0.95 | ahead, slightly |
| Goldilocks | `fft` | 2^10 | 8.7 µs | 10.5 µs | 0.85 | 9.4 µs | 0.89 | ahead, 1.15x |
| Goldilocks | `fft` | 2^12 | 40 µs | 47 µs | 0.85 | 42 µs | 0.96 | ahead / parity |
| Goldilocks | `fft` | 2^14 | 192 µs | 221 µs | 0.84 | 199 µs | 0.97 | ahead / parity |
| Goldilocks | `fft` | 2^16 | 1.06 ms | 1.07 ms | 0.98 | 0.97 ms | 1.09 | parity / behind |
| Goldilocks | `fft` | 2^18 | 5.0 ms | 5.0 ms | 0.99 | 4.4 ms | 1.14 | parity / behind |
| Goldilocks | `fft` | 2^20 | 25.7 ms | 24.1 ms | 1.06 | 21.7 ms | 1.20 | behind, 1.06–1.2x |
| Goldilocks | `fft` | 2^22 | 132 ms | 131 ms | 1.12 | 103 ms | 1.43 | **behind, 1.1–1.4x** |

- **Multiplication is at or ahead of both `ark-ff` representations at both widths,** as #1363
  expected. Zeebra's Goldilocks multiply uses the special form's reduction, and BabyBear's is a
  32-bit Montgomery product.
- **The BabyBear transform is ahead to `2^20`.** The `2^22` row is left unread. Zeebra's own time
  differed 1.8x between its two pairings in the same process (147 ms and 81 ms), and the ratio of
  minima disagrees with the median ratio (1.55 against 1.41, and 1.03 against 1.54). That is load,
  not a result.
- **The Goldilocks transform loses its lead at `2^16`** against `SmallFp`, and at `2^20` against
  `Fp64`. The wide fields cross at about `2^14`, and at 8 bytes per element `2^16` is the same
  512 KiB working set that `2^14` is at 32 bytes. BabyBear's lead also narrows from `2^18`, which
  is 1 MiB. That is consistent with a memory-layout cause, the twiddle-layout hypothesis in #1367,
  and not with anything specific to a field.

## Left for the bench host

1. The same harness under `tools/bench-reserve.sh run`, built with `--profile release-fat`, for the
   absolute figures and the verdicts #1364's gate names.
2. The asm pair above, under the same reservation, giving a `zeebra / ark-asm` ratio for each row.
3. `examples/poly_vs_arkworks.rs` under the same reservation, at `--profile release-fat`, three
   processes from `2^10` to `2^24` for both stages. That includes the `2^20`–`2^24` rows the laptop
   read once, and the BabyBear `2^22` row it could not read.
4. `tools/external/ark-poly-driver` at `--profile release-fat` with `RAYON_NUM_THREADS` set to 1, 8
   and 16, under a reservation large enough that 16 workers do not share cores. These are the
   worker counts #1367's gate names.
5. A perf issue under #1363 for each row the bench host confirms behind by more than noise. `sqrt`
   and `neg` are expected to be among them on any machine, given the causes above. Already filed
   from stage 3: #1465 (`interpolate`'s per-call inversion), and the transform rows belong to
   #1367.
