# Field operations against ark-ff: a laptop development read (#1364, stage 1)

**Measured at:** `3cc32d41` (`src/` as on `origin/main`; the harness, `examples/field_vs_arkworks.rs`,
is the only addition). `ark-ff` 0.6.0, features `std` only: no `asm`, no `parallel`.
**Mode:** development, on a laptop (Apple M4 Pro, macOS). Unpinned, unreserved, three fresh
processes of five interleaved rounds each. Built with `--release` overridden to thin LTO and 16
codegen units, not the repository's `release-fat` publication profile. **No figure here decides
anything;** the deciding run is the bench host's (below).
**Issue:** #1364, under the arkworks tracker #1363.

## Scope

Stage 1 of #1364: every field operation the two libraries share, over BN254 Fr and BLS12-381 Fr,
both declared to `ark-ff` from their moduli through `MontConfig`. Stage 2, the `asm` arm, is the
harness and build path in *The `asm` arm* below; its timings need an x86-64 host. Stages 3
(`ark-poly` transforms and polynomials) and 4 (small fields) are not covered here.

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

## Left for the bench host

1. The same harness under `tools/bench-reserve.sh run`, built with `--profile release-fat`, for the
   absolute figures and the verdicts #1364's gate names.
2. The asm pair above, under the same reservation, giving a `zeebra / ark-asm` ratio for each row.
3. A perf issue under #1363 for each row the bench host confirms behind by more than noise. `sqrt`
   and `neg` are expected to be among them on any machine, given the causes above.
4. Stages 3–4 of #1364.
