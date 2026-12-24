# Field operations, transforms and polynomials against arkworks (#1364)

**Verdict:** reference — on the bench host, serial Zeebra is at or ahead of `ark-ff` and `ark-poly` 0.6.0 on multiplication, inversion (2.4×), batch inversion, the transforms (1.06–1.14×) and dense polynomials. It is behind on `add` (3.6×, #1893), `sqrt` (3.9×, #1894), `pow` (1.30×) and `square` (1.15×, both #1392), and 3–7× behind `ark-poly` with `parallel` at 8–16 workers from 2¹⁴ up (#1367).

**Measured at:** the bench-host read, which decides, at `6f22e1e76cce3726cb87d61c2221fd2126ea1025`
(`main`, 0.8.0), `ark-ff` and `ark-poly` 0.6.0, AMD Threadripper PRO 5995WX, `--release`, pinned
inside a CCD reservation, 2026-12-12: see *Bench-host read*. The laptop stages below it: stage 1 at `3cc32d41` (`src/` as on `origin/main`; the harness,
`examples/field_vs_arkworks.rs`, is the only addition). Stages 3–4 at `f2ca942e` for `src/`, with
the harness `examples/poly_vs_arkworks.rs` as merged here (it has not changed since the run).
`ark-ff` and `ark-poly` 0.6.0, features `std` only (no `asm`), except the `parallel` rows, which
come from `tools/external/ark-poly-driver`. The #1465 re-read (2026-12-01) is `a8717c50` against
its base `246d258c`, with the same harness and build.
**Mode (laptop sections):** development, on a laptop (Apple M4 Pro, 14 cores, macOS). Unpinned, unreserved. Built
with `--release` (thin LTO, 16 codegen units), not the repository's `release-fat` publication
profile. The stage 3–4 runs shared the machine with other agents' jobs at a load average of 16–21,
so only the paired ratios carry over, and the absolute times do not. **No laptop figure decides
anything;** where the two machines disagree, the bench-host section holds.
**Issue:** #1364, under the arkworks tracker #1363.

## Bench-host read (2026-12-12)

The same harnesses, unchanged, at `6f22e1e7`. Every process ran under `tools/bench-reserve.sh run`
on reserved cores (one core for the serial reads, cpus 8–15 and 8–23 for 8 and 16 `ark-poly`
workers). Builds are `--release` with `CARGO_INCREMENTAL=0` in empty target directories. The rest
of the machine was busy (load average 5–24), so read the paired ratios first and the absolute
times second. Three processes a row unless stated. Raw files, the generator and every table in
full: [`research/1364-arkworks-bench-host/`](../../research/1364-arkworks-bench-host/README.md),
[`tables.md`](../../research/1364-arkworks-bench-host/tables.md).

A ratio is `zeebra / ark`: below 1 means Zeebra is faster. A row is *ahead* or *behind* from 5%.

### Field operations

| Op | BN254 Zeebra | BN254 ark | ratio | BLS12-381 Zeebra | BLS12-381 ark | ratio | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `mul_chain` | 16.8 ns | 17.6 ns | 0.92 | 18.5 ns | 19.1 ns | 0.97 | ahead, 1.06× |
| `mul` | 16.4 ns | 18.8 ns | 0.96 | 19.0 ns | 19.5 ns | 0.97 | parity |
| `square` | 20.7 ns | 16.4 ns | 1.18 | 20.4 ns | 18.0 ns | 1.13 | behind, 1.15× |
| `neg` | 1.41 ns | 1.32 ns | 1.05 | 1.55 ns | 1.51 ns | 1.03 | parity |
| `double` | 1.41 ns | 1.26 ns | 1.11 | 1.55 ns | 1.38 ns | 1.08 | behind, 1.10× |
| `add` | 5.62 ns | 1.55 ns | 3.63 | 6.36 ns | 1.76 ns | 3.60 | **behind, 3.61×** |
| `sub` | 1.87 ns | 1.57 ns | 1.05 | 1.83 ns | 1.76 ns | 1.04 | parity |
| `inverse` | 1.50 µs | 3.62 µs | 0.41 | 1.71 µs | 4.15 µs | 0.41 | ahead, 2.42× |
| `pow` | 8.04 µs | 6.18 µs | 1.30 | 9.61 µs | 7.49 µs | 1.30 | **behind, 1.30×** |
| `sqrt` | 41.1 µs | 9.88 µs | 3.98 | 51.4 µs | 13.3 µs | 3.88 | **behind, 3.93×** |
| `batch_inverse`, 2⁸–2¹⁰ | 50–59 ns | 55–61 ns | 0.85–0.92 | 61–62 ns | 62–68 ns | 0.91–0.97 | ahead, 1.06–1.14× |
| `batch_inverse`, 2¹²–2²⁰ | 50–73 ns | 54–76 ns | 0.94–0.96 | 61–79 ns | 61–77 ns | 0.99–1.01 | parity |

- **`add`, 3.6× behind, is new and specific to x86-64** (the laptop read 1.03–1.14).
  `montgomery_256::add` ends in a branch on whether the sum reached p, which random operands make
  unpredictable; 4 ns is about one misprediction every other call. `sub`, `neg` and `double` on
  the same run are within 1.10. The cause is inferred from the code, not yet confirmed with a
  counter. Filed as #1893.
- **`sqrt`, 3.9× behind,** for the structural reasons the laptop section gives (two
  exponentiations where one serves, and a non-residue search on every call). Filed as #1894.
- **`square` and `pow` are behind because the dedicated squaring loses on x86-64.**
  `examples/field_square.rs`, three processes on cpu 32, BN254 Fr / BLS12-381 Fr in ns:

  | Kernel | `mul(a, a)` | shipped `square` | `ark-ff` |
  |---|---:|---:|---:|
  | `square_chain` | 19.09 / 17.59 | 17.43 / 16.90 | 17.88 / 18.97 |
  | `square_map` | 17.44 / 17.78 | 20.64 / 20.16 | 17.67 / 18.36 |
  | `pow` | 6832 / 7948 | 9302 / 10597 | 7238 / 8083 |

  The override wins the latency chain and loses the throughput map (1.18, 1.13) and `pow` (1.36,
  1.33). With `mul(a, a)` in the walk, `pow` would be 0.94 and 0.98 of `ark-ff`. This is the
  bench-host confirmation #1392 asked for, and by its rule the override should not ship on
  x86-64. The evidence is posted there; the change is #1392's.
- **`neg` is at parity here** (the laptop read 1.45× behind), and **batch inversion is at parity
  or ahead** (the laptop read 1.13× behind). Neither is a row on this machine.
- **`inverse` is 2.4× ahead,** which is the `ark-ff` half of #1396's gate.

### The `asm` arm

Both binaries built with `-C target-cpu=native`; the asm binary's header prints `asm (live)`.
`ark asm / ark` is the asm binary's `ark` time over the no-asm binary's.

| Op | BN254 `zeebra / ark-asm` | BN254 `ark asm / ark` | BLS12-381 `zeebra / ark-asm` | BLS12-381 `ark asm / ark` |
|---|---:|---:|---:|---:|
| `mul_chain` | 1.02 | 0.91 | 1.04 | 0.94 |
| `mul` | 1.05 | 1.03 | 1.06 | 0.89 |
| `square` | 1.11 | 1.09 | 1.10 | 0.95 |
| `add` | 3.85 | 1.02 | 3.45 | 1.03 |
| `sub` | 1.19 | 0.97 | 1.13 | 0.92 |
| `inverse` | 0.45 | 1.05 | 0.46 | 0.93 |
| `pow` | 1.30 | 1.14 | 1.29 | 1.03 |
| `sqrt` | 4.06 | 1.02 | 3.78 | 1.02 |
| `batch_inverse`, 2¹⁰–2²⁰ | 1.04–1.07 | 0.90–0.94 | 1.09–1.12 | 0.89–0.92 |

**The assembly buys `ark-ff` 6–11%** on the multiplication chain and on batch inversion, and
nothing consistent elsewhere (on BN254, `square` and `pow` are slower with it). Against the asm
arm Zeebra's multiplication is 1.02–1.06 and its batch inversion 1.04–1.12: behind by the
assembly's margin. No issue is filed for a 5% row against an opt-in feature.

### Transforms and polynomials, serial

`poly_vs_arkworks max=24 poly-max=20`, three processes of about 50 minutes each. Ratios, BN254
Fr / BLS12-381 Fr:

| Op | 2¹⁰ | 2¹⁴ | 2¹⁸ | 2²⁰ | 2²² | 2²⁴ | Verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| `fft` | 0.88 / 0.88 | 0.92 / 0.89 | 0.93 / 0.91 | 0.95 / 0.93 | 0.91 / 0.90 | 0.92 / 0.91 | ahead, 1.06–1.14× |
| `ifft` | 0.89 / 0.89 | 0.90 / 0.90 | 0.90 / 0.91 | 0.92 / 0.93 | 0.91 / 0.90 | 0.91 / 0.91 | ahead, 1.08–1.13× |
| `coset_fft` | 0.92 / 0.94 | 0.94 / 0.93 | 0.95 / 0.95 | 1.05 / 1.04 | 1.01 / 1.00 | 1.00 / 1.01 | ahead to 2¹⁶, then parity |
| `eval_domain` | 0.87 / 0.87 | 0.91 / 0.87 | 0.92 / 0.90 | 0.93 / 0.92 | | | ahead, 1.08–1.15× |
| `mul` | 1.03 / 1.00 | 1.03 / 0.92 | 1.04 / 0.95 | 1.00 / 0.99 | | | parity |
| `divrem` | 1.13 / 1.10 | 1.05 / 1.00 | 1.07 / 1.04 | 1.04 / 1.03 | | | parity; behind 1.11× at 2¹⁰ |

Absolute, BN254 Fr `fft`: 102 µs at 2¹⁰, 13.7 ms at 2¹⁶, 343 ms at 2²⁰, 6.38 s at 2²⁴, against
117 µs, 14.9 ms, 360 ms and 7.21 s.

**The laptop's serial deficit does not carry to x86-64.** The laptop had `ark-poly` ahead from
2²⁰ (1.06–1.54×); here Zeebra's serial transform leads at every size to 2²⁴. So #1367's
single-thread half is met on the bench host for `fft`, `ifft` and `eval_domain`, and `coset_fft`
is level from 2¹⁸.

**Word-size fields** (`fft` ratio against `ark-ff`'s `Fp64` Montgomery / `SmallFp`):

| Field | 2¹⁰ | 2¹⁴ | 2¹⁸ | 2²² | 2²⁴ |
|---|---:|---:|---:|---:|---:|
| BabyBear | 0.77 / 0.73 | 0.42 / 0.77 | 0.46 / 0.87 | 0.49 / 0.99 | 0.56 / 1.03 |
| Goldilocks | 0.87 / 0.79 | 0.36 / 0.86 | 0.37 / 0.90 | 0.48 / 1.09 | 0.50 / 0.98 |

Ahead of `Fp64` by 1.8–2.8× from 2¹², and ahead of `SmallFp` to 2²⁰, then level; the one row
behind is Goldilocks at 2²² against `SmallFp` (1.09). The BabyBear 2²² row the laptop could not
read is here. Scalar `mul` throughput: BabyBear 0.23 of `Fp64` and 0.96 of `SmallFp`, Goldilocks
1.01 and 0.59. The dependent chain is behind `Fp64` (1.18 BabyBear, 1.28 Goldilocks, about 0.8 ns
a step) and ahead of `SmallFp` (0.93, 0.95).

### `ark-poly` with `parallel`

BN254 Fr, Zeebra serial throughout. One process at 1 worker, three at 8 and at 16, one for each
2²⁴ row. Ratios:

| Op | n | 1 worker | 8 workers | 16 workers |
|---|---|---:|---:|---:|
| `fft` | 2¹⁰ | 0.70 | 0.77 | 0.67 |
| | 2¹² | 0.79 | 2.29 | 1.56 |
| | 2¹⁴ | 0.89 | 4.18 | 3.08 |
| | 2¹⁶ | 0.93 | 5.61 | 4.77 |
| | 2¹⁸ | 0.95 | 6.31 | 5.92 |
| | 2²⁰ | 0.94 | 4.79 | 4.76 |
| | 2²² | 0.94 | 4.15 | 5.10 |
| | 2²⁴ | | 3.83 | 5.02 |
| `mul` | 2¹² | 0.85 | 2.57 | 1.70 |
| | 2¹⁶ | 1.03 | 6.19 | 5.20 |
| | 2²⁰ | 1.01 | 5.27 | 5.36 |
| `divrem` | 2¹² | 0.86 | 2.02 | 1.32 |
| | 2¹⁶ | 1.10 | 5.11 | 4.24 |
| | 2²⁰ | 1.09 | 5.06 | 5.01 |

`ifft`, `coset_fft` and `eval_domain` follow `fft` (in `tables.md`). At 2²⁴ the transform is
5.98 s in Zeebra against 1.56 s at 8 workers and 1.19 s at 16.

- **Zeebra is ahead only at 2¹⁰,** where rayon's overhead costs `ark-poly` more than it gains.
  `ark-poly` passes it by 2¹² and leads by 3–7× from 2¹⁴ on. This is #1367's multicore half, and
  it is the largest gap in the comparison.
- **`ark-poly` gets little from 16 workers over 8:** it is slower at 16 to 2¹⁸, level at 2²⁰, and
  1.2–1.3× faster at 2²²–2²⁴. Its best is about 6× over its own serial build (2¹⁸, 8 workers), so
  a parallel transform in Zeebra has to reach about 5–6× on 8 cores to draw level, not 8×.
- **The 1-worker `parallel` build is 30–40% slower than the serial build** at 2¹⁰–2¹² and level
  from 2¹⁴. The laptop's 2–3× penalty at small sizes does not reproduce.

### Verdicts and where each row goes

| Row | Bench-host verdict | Owner |
|---|---|---|
| `mul`, `mul_chain`, `neg`, `sub` | parity or ahead | none |
| `inverse`, `batch_inverse` | ahead or parity | #1396 for the remaining half of its gate |
| `add` | behind 3.6× | #1893 |
| `sqrt` | behind 3.9× | #1894 |
| `square`, `pow` | behind 1.15×, 1.30× | #1392 |
| `double` | behind 1.10×, 0.15 ns | none; re-read with #1893 |
| serial `fft`, `ifft`, `eval_domain`, `coset_fft` | ahead or parity to 2²⁴ | #1367, single-thread half met |
| serial `mul`, `divrem` | parity from 2¹² | none |
| against `asm` | `mul` 1.05, `batch_inverse` 1.04–1.12 | none filed |
| against `parallel`, 8–16 workers | behind 3–7× from 2¹⁴ | #1367, multicore half |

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
  the same table reversed, so no inversion is needed. Fixed there; see *Inverse transform after
  #1465* below.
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

## Inverse transform after #1465 (2026-12-01)

**Measured at:** `a8717c50` (the #1465 branch) against `246d258c` (its base on `origin/main`),
the same laptop and the same thin-LTO `--release` build. Unpinned laptop reads at a load average
of 2.4–5.7, so only the paired ratios carry over.

#1465 stops `interpolate` from building an inverse domain. A domain now records whether it is a
power sequence from one, and over one the inverse transform is the forward transform over `w`
itself, with output `k` read from index `(n - k) mod n` (since `w^{-i} = w^{n-i}`). That read
shares its pass with the `1/n` scaling. `FFTDomain::new` and the odd half of `split` keep the
batch-inversion route.

The two builds ran as alternating processes: three of each from `2^10` to `2^18` (polynomial rows
to `2^16`), then one of each at `2^20` and one at `2^22`, transforms only.
```text
poly_vs_arkworks stage3 max=18 poly-max=16          # x3 per build, alternating
poly_vs_arkworks stage3 min=20 max=20 poly-max=0    # x1 per build
poly_vs_arkworks stage3 min=22 max=22 poly-max=0    # x1 per build
```

The ratio is `zeebra / ark`, the median of the per-round ratios, then the median across processes.
The time is Zeebra's median per-arm minimum. *ifft / fft* divides Zeebra's own `ifft` time by its
`fft` time at the same commit. `ark-poly`'s own figure for the same quotient is 1.02–1.13 in these
runs, because its `ifft` also pays a `1/n` scaling pass.

| BN254 Fr | `fft` ratio | `ifft` before | `ifft` after | ratio before | ratio after | ifft / fft before | ifft / fft after |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 0.85 | 113 µs | 77 µs | 1.37 | 0.93 | 1.64 | 1.15 |
| 2^12 | 1.07 | 581 µs | 399 µs | 1.32 | 1.08 | 1.54 | 0.95 |
| 2^14 | 1.19 | 3.2 ms | 2.5 ms | 1.44 | 1.17 | 1.30 | 1.06 |
| 2^16 | 1.21 | 15.0 ms | 12.1 ms | 1.45 | 1.16 | 1.30 | 1.05 |
| 2^18 | 1.24 | 68.6 ms | 57.8 ms | 1.42 | 1.21 | 1.25 | 1.05 |
| 2^20 | 1.24 | 297.4 ms | 257.2 ms | 1.41 | 1.22 | 1.21 | 1.04 |
| 2^22 | 1.31 | 1.39 s | 1.21 s | 1.45 | 1.27 | 1.17 | 1.04 |

| BLS12-381 Fr | `fft` ratio | `ifft` before | `ifft` after | ratio before | ratio after | ifft / fft before | ifft / fft after |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^10 | 0.85 | 113 µs | 71 µs | 1.39 | 0.93 | 1.76 | 1.06 |
| 2^12 | 0.81 | 535 µs | 383 µs | 1.29 | 0.94 | 1.60 | 1.15 |
| 2^14 | 1.10 | 3.1 ms | 2.4 ms | 1.43 | 1.14 | 1.34 | 1.06 |
| 2^16 | 1.14 | 14.8 ms | 11.7 ms | 1.45 | 1.16 | 1.32 | 1.05 |
| 2^18 | 1.18 | 67.6 ms | 56.9 ms | 1.41 | 1.20 | 1.26 | 1.06 |
| 2^20 | 1.21 | 295.9 ms | 252.4 ms | 1.40 | 1.20 | 1.22 | 1.04 |
| 2^22 | 1.27 | 1.37 s | 1.19 s | 1.45 | 1.25 | 1.18 | 1.03 |

The `fft` ratio is the #1465 build's. The base build's agrees with it to within 0.03 everywhere
except `2^12`, where the two builds read 0.93 and 1.07 (BN254) and 0.91 and 0.81 (BLS12-381). Its
forward transform is unchanged code, so that spread is the noise at `2^12`.

The products and divisions carry the inverse transform, so they gain less:

| | `mul` ratio before | `mul` ratio after | `divrem` ratio before | `divrem` ratio after |
|---|---:|---:|---:|---:|
| BN254 2^10 | 1.17 | 1.03 | 1.30 | 1.25 |
| BN254 2^12 | 1.26 | 1.16 | 1.38 | 1.26 |
| BN254 2^14 | 1.30 | 1.19 | 1.39 | 1.27 |
| BN254 2^16 | 1.31 | 1.23 | 1.39 | 1.29 |
| BLS12-381 2^10 | 1.13 | 1.02 | 1.30 | 1.24 |
| BLS12-381 2^12 | 1.23 | 1.09 | 1.35 | 1.23 |
| BLS12-381 2^14 | 1.26 | 1.17 | 1.36 | 1.26 |
| BLS12-381 2^16 | 1.28 | 1.19 | 1.36 | 1.27 |

- **The inverse transform now tracks the forward one.** From `2^14` to `2^22` Zeebra's `ifft`
  costs 1.03–1.06x its `fft`, against `ark-poly`'s 1.04–1.10x for the same quotient. The `ifft`
  ratio is within 0.05 of the `fft` ratio at every size from `2^14`. At `2^10` and `2^12` the
  quotient spreads from 0.95 to 1.15, and the `fft` row there moved by 0.14 between two builds of
  the same code. The issue's gate (`ifft` within noise of `fft`) holds on this laptop from `2^10`
  to `2^22`. `2^24` was not run here.
- **What is left of the `ifft` gap is the forward transform's.** At `2^10` Zeebra's `ifft` is now
  ahead of `ark-poly`'s, as its `fft` is, and at `2^12` both are within noise of parity. From
  `2^14` both are behind by the same 1.1–1.3x, which is #1367.
- **Dense multiply gains 7–21%, and division 4–9%.** Each product makes one inverse transform
  against two forward ones, so the products still carry the forward transform's large-size gap
  twice. Division keeps a gap of about 1.25x at every size, which the multiply alone does not
  account for at `2^10`.

## 4-limb add after #1893 (2026-12-12)

**Measured at:** `0153ff9fb1f17adf71fc2e754ebdac9c5adaed1a` (the #1893 branch) against
`825111ec5a437a7c36a8b8026065e95f7b693d5e` (its base on `main`), bench host, `--release`,
rustc 1.99.1. Development reads: pinned to one core with `taskset`, no reservation, three
processes per arm, the arms alternating. Record:
[`research/1893-wide-add/`](../../research/1893-wide-add/README.md).

**The cause was not only the branch.** On x86-64 the portable `add` compiled to a compare loop, a
branch, and a borrow chain built from `setb` in place of `sbb`. Replacing the branch with a mask
left the row at 4.36 ns, because the compiler turned the mask back into a branch.
`select_unpredictable` alone read 2.6 ns in a standalone file. The form that reaches `ark-ff`
subtracts p through `_addcarry_u64` and `_subborrow_u64`, which is what `ark-ff` does, and then
selects. It is used on x86-64 only; other targets keep the portable form.

| Row (ns) | Base | #1893 | New / base | Zeebra / ark, base | Zeebra / ark, #1893 |
|---|--:|--:|--:|--:|--:|
| BN254 Fr `add` | 5.617 | 1.657 | 0.295 | 3.64 | 1.11 |
| BLS12-381 Fr `add` | 5.597 | 1.665 | 0.297 | 3.61 | 1.07 |
| BN254 Fr `double` (`x + x`) | 1.346 | 1.545 | 1.148 | 1.11 | 1.27 |
| BLS12-381 Fr `double` (`x + x`) | 1.376 | 1.545 | 1.123 | 1.13 | 1.22 |

- **`add` is 3.4 times faster.** Against #1893's gate of 1.10 of `ark-ff`, BLS12-381 Fr passes and
  BN254 Fr reads 1.11.
- **`double` is 12–15% slower.** The harness's `double` arm was `x + x` at this commit. The
  compiler saw through the portable form there and does not see through the intrinsics. Zeebra
  had no dedicated doubling then; see *A doubling* below.
- **Nothing else moved.** The other 30 field rows are within 0.993–1.009 of the base. Of the 98
  transform and polynomial rows the median is 1.000; the five outside 3% are 0.954–1.075, and
  three of those are word-size fields this change does not touch, so that is the spread of the
  read.
- **Not read:** aarch64, which compiles the same code as before, and the 6-limb field, which
  takes the same change and has no row in either harness.

### A doubling, read at `0e6c4f35`

**Measured at:** `0e6c4f3501b3f17e34c225a74ec822866d738a8f` against the same base, same
conditions, three processes per arm. Files: `raw-double/` in the record.

`FiniteField::double` now exists, and on the 4- and 6-limb fields it is the portable sum of an
operand with itself, which is the code the base ran for `x + x`. The harness's `double` row calls
it; `add_self` keeps `x + x`.

| Row (ns) | Base | `0e6c4f35` | New / base | Zeebra / ark, base | Zeebra / ark, new |
|---|--:|--:|--:|--:|--:|
| BN254 Fr `double` | 1.341 | 1.322 | 0.986 | 1.10 | 1.05 |
| BLS12-381 Fr `double` | 1.378 | 1.403 | 1.018 | 1.10 | 1.15 |
| BN254 Fr `add` | 5.587 | 1.712 | 0.306 | 3.60 | 1.14 |
| BLS12-381 Fr `add` | 5.595 | 1.662 | 0.297 | 3.58 | 1.06 |
| BN254 Fr `add_self` (`x + x`) | 1.341 | 1.544 | 1.151 | | 1.17 |
| BLS12-381 Fr `add_self` (`x + x`) | 1.378 | 1.544 | 1.120 | | 1.27 |

- **`double` is back at its base**, within 2% either way.
- **A hand-written doubling was worse.** A one-bit shift, a subtraction of p through
  `_subborrow_u64` and the branch-free select read 2.64 ns on both fields, twice `x + x`.
- **`x + x` written with `+` stays 12–15% slower** than the base. A caller that doubles should call
  `double`.
- **BN254 Fr `add` reads 1.14 of `ark-ff` in this binary** and 1.11 in the one above, from the same
  `add`; BLS12-381 Fr reads 1.06 and 1.07. #1893's gate is 1.10, so BN254 Fr is at or just past
  it and the read does not settle which.
- The other 30 field rows are within 0.979–1.013 of the base.

### aarch64 after #1893, and the `x + x` callers (2026-12-24)

**Measured at:** `a3624ac2` plus this section's pull request, which changes no field code. Apple M4
Pro, macOS, `--release`, `field_vs_arkworks <field> quick`, three processes a field. Development
read: unpinned, and at a load average near 15 from another session's 8-worker runs, so only the
paired ratios mean anything. Files: `aarch64/` in the record.

| Row | Zeebra (ns) | ark-ff (ns) | Zeebra / ark, median | range of three |
|---|--:|--:|--:|--:|
| BN254 Fr `add` | 1.325 | 1.301 | 1.03 | 1.01–1.04 |
| BN254 Fr `add_self` | 1.616 | 1.554 | 1.03 | 1.02–1.04 |
| BN254 Fr `double` | 1.635 | 1.564 | 1.04 | 1.04–1.05 |
| BN254 Fr `sub` | 2.042 | 1.874 | 1.08 | 1.07–1.09 |
| BN254 Fr `neg` | 1.800 | 1.249 | 1.44 | 1.44–1.44 |
| BLS12-381 Fr `add` | 1.304 | 1.292 | 1.02 | 1.01–1.02 |
| BLS12-381 Fr `add_self` | 1.622 | 1.584 | 1.01 | 1.00–1.03 |
| BLS12-381 Fr `double` | 1.625 | 1.572 | 1.03 | 1.01–1.03 |
| BLS12-381 Fr `sub` | 2.071 | 1.914 | 1.07 | 1.07–1.08 |
| BLS12-381 Fr `neg` | 1.800 | 1.247 | 1.44 | 1.44–1.44 |

- **No regression on aarch64**, which is the last clause of #1893's gate that a laptop can read.
  `add` is 1.01–1.04 of `ark-ff` on both fields, inside the 1.03–1.14 the laptop read before
  #1893, as expected of code the change did not touch on this target.
- **`double` and `add_self` are the same row here**, 1.00–1.05: aarch64 has no doubling override
  and compiles `x + x` as before. `sub` and `neg` are where the laptop sections above left them.
- **The crate's own `x + x` on a field element now calls `double`**: the binomial extension's
  squaring, `eq_evaluate`, and four double-and-add loops (`integer_in_field` in the multivariate
  GCD, the Reed–Solomon evaluator, and the range lowerings of the halo2 and ACIR readers). On
  x86-64 that takes them off the sum that reads 12–15% slower when written with `+`. None of them
  is timed here: the callers a profile would show are the first two, and their read belongs with
  the reserved one below.
- **Still open for #1893:** the reserved bench-host read of BN254 Fr `add` against the 1.10 gate.

## Left for the bench host

Done on 2026-12-12: see *Bench-host read* at the top. Two departures from the list this section
used to carry. The builds are `--release`, not `release-fat` (#1459). The `parallel` read is BN254
Fr to 2²² in three processes with single 2²⁴ processes at 8 and 16 workers, since a full ladder to
2²⁴ at three worker counts is about eight hours.
