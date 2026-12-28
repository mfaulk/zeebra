# Fast univariate algorithms: the wide-field root of unity, and what each stage costs

**Verdict:** adopted. The note records the measured production crossovers and preserves the individual rejected alternatives.

**Measured at:** publication bound `29ce42b4`…`b9c104be` for everything but §4.3.3 — the commits
that published those figures, recovered from git rather than recorded at the time
([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)). **§4.3.3
was taken at `1154bf5b` plus the change it measures**, recorded at the time rather than recovered;
its `from_zeros` subsection at `bccad1fc` plus that change, and §4.5's `#527` subsection at
`66acfed2` plus that change. **§4.3.5 was taken at `2ec9d3af` plus the change it measures** (the pre-rebase branch commit `646fe1d8`, not on `main`), both arms in that one binary. §4.5’s #194 sweep was measured at `abba625c`, with the caller comparison against `cbc0fa5b`. Its in-place step A/B was measured at `7e7de67e` against `810b29c3`. Its #850 planted, call-site and caller A/B were measured at `f3de297b`, the caller A/B against that tree with the dispatch disabled. Its lifted-reduction crossover sweep was measured at `8c51a8c6` against `92077561`, and its caller comparison at `8f2771a7` against `92077561` — pre-rebase branch commits, not on `main`, whose rebased equivalents are `713a102c` and `d1ffa39e` (the rebase added only an unrelated `[[example]]` entry). **§4.3.6 was taken at `e7bef01c`** (the #783 branch commit) against `810b29c3` (`origin/main` it was branched from), two binaries. §4.5's #1207 subsection was measured at `dbba0700`, both kernels in one binary. **§4.1.3 was taken at `6ac0337b`** (the pre-rebase #1225 branch commit, not on `main`; its rebased equivalent is `c308244f`, and the rebases onto `3879a2be` and `2e0f3cd0` did not touch the in-field path) against `d1f863f2` (`origin/main` at the time), two binaries, unpinned on an Apple M4 Pro laptop. Its multi-modular rows were taken at `995a366e` against `d1f863f2`, the same way.

Reference for D2 (#83), a child of the #68 epic and a prerequisite for D3.

Both routes into #68 end in the same place: one univariate polynomial of very large degree over a
large prime field, whose roots are wanted. This records what Zeebra's univariate layer can actually
do there — measured, not estimated — and what it would need to go further.

The original scaling sweep comes from

```text
cargo run --release --example univariate_scaling
cargo run --release --example univariate_scaling -- koalabear points=250,500,1000,2000,4000,8192,13123
```

on the development workstation (64 cores, 300 GB RAM; the measurements are single-threaded). The
sweeps shown used `budget=1.0`, one second of wall clock per measurement. The release profile is
the one in `Cargo.toml` — `lto = "fat"`, `codegen-units = 1` — with `-C target-cpu=x86-64-v3` from
`.cargo/config.toml`. Figures added by #162 stage 1 were taken on the same workstation, pinned to
cores 0–7 with `taskset` per `tools/scoreboard.sh` (moved out in #668), with the before and after binaries built from
one tree and run interleaved.

**Figures marked superseded are kept rather than overwritten.** Where a later issue re-measures a
stage, the earlier number stays with a pointer to the newer one, because the rest of the table it
sits in was taken in the same run. §3, §3.1, §3.2, §4.1, §4.1.1, §4.1.2, §5 and §6 all carry such
markers, from #118, #161, #162, #185, #189, #193 and #244 — the marker names the issue that
re-measured, so the enumeration here is a pointer rather than the record.

## 1. The blocker, cleared

`primitive_element` and `root_of_unity` aborted the process for `PrimeFieldElement256`, because
finding a generator of the multiplicative group means factoring a 254-bit `q - 1`
(`MILESTONE-LARGE-PRIME-FIELDS.md` §7, open item 6). **There was therefore no NTT over either wide
field**, and the FFT's only callers were its own tests.

The way out needs no factorization. The multiplicative group of GF(q) is cyclic of order
`q - 1 = 2^s * m` with m odd, so its 2-Sylow subgroup is cyclic of order `2^s`: a primitive
`2^k`-th root of unity exists for `k <= s` and for no larger k. For any non-square z, `z^m`
generates that subgroup, and `z` is a non-square exactly when `(z^m)^(2^(s-1)) != 1` — one test,
passed by half the field, so two draws on average. Both s and m are read off `q - 1` by shifting.

That is `src/fields/two_adic.rs`. `KnownOrder` gained `two_adicity()` and
`two_adic_root_of_unity(log_n, rng)`, `FiniteField` gained `pow_limbs` (the exponent m is 226 bits
for BN254, so `pow`'s `u128` cannot hold it), and `PrimeFieldElement256::root_of_unity` now serves
any power-of-two order. A non-power-of-two order still needs the factorization and still panics;
`primitive_element` is still `unimplemented!()`, because nothing needs it.

### 1.1 The two-adicity figures, verified rather than quoted

§7's note records 28 for BN254 and 32 for BLS12-381. Those values are no longer taken on trust:
`two_adicity()` derives s from the compiled-in modulus, and three independent checks pin the
derivation.

| field | q | s | odd part m | element |
|---|---|---|---|---|
| Mersenne-31 | `2^31 - 1` | **1** | 30 bits | 8 B |
| BabyBear | `2^31 - 2^27 + 1` | **27** | 4 bits | 8 B |
| KoalaBear | `2^31 - 2^24 + 1` | **24** | 7 bits | 8 B |
| Goldilocks | `2^64 - 2^32 + 1` | **32** | 32 bits | 8 B |
| BN254 `Fr` | 254 bits | **28** | 226 bits | 32 B |
| BLS12-381 `Fr` | 255 bits | **32** | 223 bits | 32 B |

1. `test_decomposition_reconstructs_the_group_order` recomputes `2^s * m` with `BigUInt` shifting
   and compares it to `q - 1`, and asserts m odd. It shares no code with the limb walk.
2. `test_two_adicity_agrees_with_the_oracle` compares both wide-field values against
   `ark_ff::FftField::TWO_ADICITY`, which `ark-ff`'s own derive computes from the same decimal
   modulus. This is the oracle check, in the role `ark-ff` already plays for the arithmetic.
3. `test_the_powers_of_a_root_sum_to_zero` checks the cyclotomic identity
   `1 + w + ... + w^(n-1) = 0` and the distinctness of the n powers over BN254 — the property the
   transform actually depends on, which a non-primitive n-th root would fail.

**Mersenne-31 has two-adicity 1.** The field almost every F4 benchmark in this crate runs over
admits no power-of-two transform above size two. That is why the sweep includes KoalaBear. #62's
"equivalent small NTT-friendly prime field" turned out to need no new mathematics: #62 is about
storage width, and `two_adicity` is a property of the order, so `fields::KoalaBear` and
`fields::BabyBear` (now 32-bit backed, s = 24 and 27) report the same values as the 64-bit-backed
types of the same moduli. The sweep uses the 64-bit backing throughout so that
`size_of::<F>()` is 8 across all three narrow fields and the byte figures are comparable; over the
32-bit types every peak figure halves and nothing else changes, since each stage is linear in
`size_of::<F>()`.

### 1.2 The transform is now real over the wide fields

Three new tests exercise what was previously impossible:

- `fft::evaluate::tests::test_evaluate_agrees_with_direct_evaluation_over_bn254_fr` — the
  transform against Horner evaluation at each point, one at a time. No shared code.
- `fft::interpolate::tests::test_evaluate_then_interpolate_over_the_wide_fields` — the round trip
  over both BN254 and BLS12-381.
- `prime_field_256::tests::test_root_of_unity_over_a_wide_field` — exact order `2^k` for
  `k <= 12`, and a panic beyond `2^28`.

Finding the root of unity itself is free relative to the transform it enables: a primitive
`2^20`-th root took **9 µs** and 64 peak bytes over BN254, 1 µs over KoalaBear.

## 2. A defect found by the measurement: division was cubic

The first sweep returned a measured scaling exponent of **2.99** for `div_with_remainder` against
a predicted 2. The cause was in the source rather than in the mathematics: each long-division step
formed `c * x^e` as a polynomial and multiplied it by the divisor through the generic operator, so
the schoolbook product ran over all `e + 1` coefficients of a term that has one. A step cost
`(e + 1) * (deg(divisor) + 1)` rather than `deg(divisor) + 1`, and the sum over e was `d^3 / 2`.

`pow_mod_limbs` reduces once per squaring, so every caller inherited it — root finding over a
254-bit field paid `254 * d^3 / 2`. It is now in-place long division at `d^2`, with one inversion
for the whole division instead of one per step. What it bought:

| field | div reached, before | after | roots reached, before | after |
|---|---|---|---|---|
| KoalaBear | 1 024 | **32 768** (32x) | 512 | **4 096** (8x) |
| Goldilocks | 1 024 | **32 768** (32x) | 256 | **2 048** (8x) |
| BN254 `Fr` | 512 | **8 192** (16x) | 64 | **256** (4x) |

The regression guard is `test_division_at_a_degree_the_cubic_implementation_could_not_reach`:
degree 6 000 by degree 3 000, which does not finish in a 180-second test run against the old code
and takes milliseconds against the new one. A wall-clock assertion would be flaky and nothing in
the suite can count field multiplications, so size is the guard; the `exponent` column of the
example is the direct evidence.

## 3. Measured cost curves

The **exponent** column is `log2(t_i / t_(i-1))` at a doubling size: 1 is linear, 2 quadratic, 3
cubic. It is what makes each complexity claim below a measurement rather than a reading of the
source.

| stage | measured exponent | what it is |
|---|---|---|
| mul | 1.93 – 2.14 → **2** | schoolbook, which is what `Mul` does |
| fftmul | 1.03 – 1.27 → **1** | `multiply` through the transform — **measured separately and re-taken after #189**, below |
| div | 1.63 – 2.12 → **2** | in-place long division, after §2 — **superseded, see §4.5** |
| ntt | 0.97 – 1.18 → **1** (n log n) | `fft::evaluate`, recursive — **superseded, see §3.3** |
| intt | 0.92 – 1.18 → **1** | `fft::interpolate`; §3 on what #118 then removed — **superseded, see §3.3** |
| lagrange | 2.68 – 2.98 → **3** | arbitrary abscissae — **superseded twice, see §4.3.1 then §4.3.3** |
| roots | 1.64 – 2.01 → **2** | `roots`, dominated by `x^q mod f` — **superseded, see §4.5** |

**The `div` and `roots` rows are superseded by #193.** Division now dispatches to Newton inversion
of the reversed divisor above a measured crossover, which takes `div` to **1.52 – 1.61** over
KoalaBear and **1.57 – 1.62** over BN254 `Fr`. `roots` is `O(log q)` multiplications *and*
divisions at the working degree, so it moved with it, to **1.51 – 1.78** and **1.63 – 1.87**. The
figures above are the pre-#193 ones, kept because the rest of the table was taken in the same run.
§4.5 has the new curves, the crossover and the dispatch rule.

**The `lagrange` row is superseded.** #162 stage 1 rewrote `lagrange_interpolate` around one
numerator product and synthetic division; the exponent is now **1.86 – 2.12 → 2** and the figure
above is the pre-#162 measurement, kept because every other row in this table was taken in the same
run. §4.3 has the new curves.

**The `fftmul` row was not taken in that run**, since the stage did not exist then, and it has
been re-taken twice. §4.1 has the crossover, which is the measurement that matters for this stage
and which a doubling sweep is too coarse to resolve.

**The first `fftmul` figure was checker-limited, and is kept labelled as such.** It was a
`budget=0.25` sweep over KoalaBear backed by a `u64`, reaching size `2^18`, exponent
**0.90 – 1.15**. The budget was small by necessity rather than by choice: the stage asserted its
product against `&a * &b`, so its *verification* was `O(n^2)` while its subject is quasi-linear, and
`budget=1.0` drove the check past operand `2^20` — on the order of `10^12` field multiplications,
which never finished. **`2^18` is therefore where the checker stopped, not where the multiply did**,
and the defect got worse as the code improved: #161 made the transform 3.7–6.1x faster on the
narrow fields, so the quadratic check dominated one doubling earlier each time.

**#189 fixed the instrument**: the stage now checks against schoolbook only up to `n = 2^12`,
where that check is milliseconds, and above it checks evaluation agreement at four random points,
`O(n)` a point. The sweep states which it performed, on the line under each curve. Re-taken:

| `fftmul` over KoalaBear in a `u64` | budget | reached | seconds there | peak bytes | exponent | what set the ceiling |
|---|---:|---:|---:|---:|---|---|
| before #189 | 0.25 s | `2^18` | — | — | 0.90 – 1.15 | **the schoolbook check** |
| after #189 | 1.0 s | **`2^22`** | 1.60 | 402 653 184 | 1.03 – 1.27 | the budget, on the multiply |

`2^22` = 4 194 304, a **16x** larger operand than the checker-limited figure, and the stop is
`4194304 exceeded the budget` — the multiply's own 1.60 s, with the two-adicity ceiling of `2^23`
for this stage over this field still unreached. The exponent range excludes the `n = 128` row,
whose 14 µs is dominated by fixed overhead; from `n = 256` up it is 1.03 – 1.27 and the claim the
row makes is unchanged. Peak is exactly `96` bytes per operand element throughout, i.e. `12 n B` at
`size_of::<F>() = 8`.

Correctness coverage is not reduced. Full schoolbook agreement still runs on every row to
`n = 4096`, which is far past the degrees the unit tests use, and
`src/fft/multiply.rs`'s own suite covers the identity directly:
`test_the_transform_agrees_with_schoolbook` checks `try_multiply_via_fft` against `&a * &b` over
five fields including the power-of-two product-length boundary, and
`test_the_dispatcher_agrees_with_schoolbook_either_side_of_the_crossover` covers the route choice.
Above `n = 4096` a wrong product differs from the true one by a nonzero polynomial of degree at
most `2n - 2`, so four independent random points miss the error with probability below `2^-40` at
`n = 2^20` over a 31-bit field.

Protocol for the re-take: the 128-logical-core / 500 GB development workstation, one core
(`taskset --cpu-list 8`), release profile with the repository's default `Cargo.toml` settings (fat
LTO, `codegen-units = 1`) and `-C target-cpu=x86-64-v3` from `.cargo/config.toml`,
`RUSTC_WRAPPER=""` and a private `CARGO_TARGET_DIR`, under [`tools/benchlock.sh`](../../tools/benchlock.sh) — the run
queued 59 s behind another holder and its `START`..`END` window overlaps no other, per the lock's
log. Single-shot: the figure being reported is a 16x change in reach and a scaling exponent, not a
ratio this machine's ~6% run-to-run variation could move.

```sh
tools/benchlock.sh agentD env CARGO_TARGET_DIR="$PWD/target" RUSTC_WRAPPER="" \
  timeout --signal=INT --kill-after=60s 1800 \
  taskset --cpu-list 8 target/release/examples/univariate_scaling koalabear budget=1.0
```

### 3.1 Largest size reached in one second per measurement

| stage | Mersenne-31 | KoalaBear | Goldilocks | BN254 `Fr` |
|---|---|---|---|---|
| mul | 32 768 | 32 768 | 32 768 | 8 192 |
| div | 32 768 | 32 768 | 32 768 | 8 192 |
| ntt | **2** — s = 1 | 8 388 608 | 8 388 608 | 2 097 152 |
| intt | **2** — s = 1 | 4 194 304 | 2 097 152 | 262 144 |
| lagrange | 1 024 | 1 024 | 1 024 | 512 |
| roots | 4 096 | 4 096 | 2 048 | **256** |

**The `lagrange` row is superseded by #162 stage 1**, re-measured in the same way and on the same
workstation. The figures above are the pre-#162 ones; they are kept rather than overwritten because
the rest of the table was taken in the same run:

| stage | Mersenne-31 | KoalaBear | Goldilocks | BN254 `Fr` |
|---|---|---|---|---|
| lagrange, before #162 | 1 024 | 1 024 | 1 024 | 512 |
| lagrange, after #162 stage 1 | **16 384** | **16 384** | **16 384** | **4 096** |
| factor | 16x | 16x | 16x | 8x |

**And again after #162 stage 2**, the subproduct tree. Only the two fields the absolute-cost table
below reports were re-taken:

| stage | KoalaBear | BN254 `Fr` |
|---|---|---|
| lagrange, after stage 1 | 16 384 | 4 096 |
| lagrange, after stage 2 | **65 536** | **16 384** |
| factor against stage 1 | 4x | 4x |
| factor against the cubic form | **64x** | **32x** |

`roots` is unchanged at 8 192 and 512 by stage 2, because interpolation is not in it — see §4.3.3.

**The `div` and `roots` rows are superseded by #193**, likewise re-measured on the same workstation
under the same protocol. Only the two fields the absolute-cost table below reports were re-taken:

| stage | KoalaBear | BN254 `Fr` |
|---|---|---|
| div, before #193 | 32 768 | 8 192 |
| div, after #193 | **65 536** | **32 768** |
| factor | 2x | **4x** |
| roots, before #193 | 4 096 | 256 |
| roots, after #193 | **8 192** | **512** |
| factor | 2x | 2x |

`roots` doubling is the result the issue was filed for. It is `O(log q)` multiplications **and
divisions** at the working degree — 31 of each over KoalaBear, 254 over BN254 — so division is half
of what the binding stage does, and halving its exponent had to move the stage or the premise was
wrong.

Absolute cost at the largest size reached, and the peak bytes there:

| field | stage | size | seconds | ns/element | peak bytes |
|---|---|---|---|---|---|
| KoalaBear | mul | 2^15 | 2.19 | 66 821 | 1 048 560 |
| KoalaBear | div | 2^15 | 2.30 | 70 109 | 1 572 848 |
| KoalaBear | div, after #193 | 2^16 | 1.07 | 16 302 | 5 242 496 |
| KoalaBear | ntt | 2^23 | 1.94 | **232** | 469 762 016 |
| KoalaBear | intt | 2^22 | 2.03 | 485 | 301 989 856 |
| KoalaBear | lagrange | 2^10 | 2.74 | 2 677 318 | 65 544 |
| KoalaBear | lagrange, after #162 | 2^14 | 2.39 | 146 044 | 655 368 |
| KoalaBear | lagrange, after stage 2 | 2^16 | 2.80 | 42 688 | 19 661 568 |
| KoalaBear | roots | 2^12 | 1.72 | 418 695 | 393 176 |
| KoalaBear | roots, after #193 | 2^13 | 1.25 | 152 537 | 1 048 512 |
| BN254 `Fr` | mul | 2^13 | 1.59 | 193 550 | 1 048 512 |
| BN254 `Fr` | div | 2^13 | 1.64 | 199 615 | 1 572 800 |
| BN254 `Fr` | div, after #193 | 2^14 | 1.00 | 61 011 | 5 242 112 |
| BN254 `Fr` | ntt | 2^21 | 2.16 | **1 032** | 469 761 920 |
| BN254 `Fr` | intt | 2^18 | 1.89 | 7 209 | 75 497 344 |
| BN254 `Fr` | lagrange | 2^9 | 3.16 | 6 167 733 | 131 104 |
| BN254 `Fr` | lagrange, after #162 | 2^12 | 1.34 | 327 072 | 655 392 |
| BN254 `Fr` | lagrange, after stage 2 | 2^14 | 2.87 | 175 084 | 15 467 760 |
| BN254 `Fr` | roots | 2^8 | 1.04 | 4 074 934 | 98 144 |
| BN254 `Fr` | roots, after #193 | 2^9 | 1.87 | 3 650 070 | 262 464 |

The NTT is the stage in good shape: 232 ns per element over a 31-bit field at size 2^23, 1 032 ns
over a 254-bit one at 2^21 — a 4.5x ratio against the 4x element-width ratio, so the transform is
paying for the wider arithmetic and almost nothing else.

At a matched size of `2^18`, `intt` cost **2.4x** `ntt` over KoalaBear, 5.2x over Goldilocks and
**8.6x** over BN254 when these rows were taken. The gap was inversions: `FFTDomain::inverse`
inverted every one of the n powers individually, and `interpolate` divided each of the n
coefficients by n — which, since `Div` is `mul` by `inverse`, is a second inversion per
coefficient. 2n inversions where two would do, and inversion is the operation whose cost relative
to multiplication grows most with field width, which is why the penalty was largest on the wide
field.

**#118 has since removed it.** Batch inversion in `FFTDomain::inverse` and one hoisted `1/n` in
`interpolate` bring that ratio to **1.02x, 1.07x and 1.10x** respectively, and the largest `intt`
this budget reaches to `2^23`, `2^23` and `2^20`. The `intt` rows in §3.1 are therefore the
pre-#118 figures, kept because every other row in the table was taken in the same run; peak bytes
are unchanged at `9 n B`. See [`batch-inversion.md`](batch-inversion.md) §2.3.

**#161 has since replaced the transform itself.** Every `ntt` and `intt` figure in §3.1 and §3.2
is therefore a pre-#161 figure, kept here because the other four stages' rows were taken in the
same run and are unaffected. §3.3 is the current measurement.

### 3.2 Memory as a function of degree, in bytes

The measured peak is exactly proportional to `n * size_of::<F>()` in every stage, with an integer
constant:

| stage | peak bytes | 64-bit field | BN254 `Fr` |
|---|---|---|---|
| mul | `4 n B` | 32 n | 128 n |
| div | `6 n B` | 48 n | 192 n |
| ntt | `7 n B` — **superseded, now `1 n B`; see §3.3** | 56 n | 224 n |
| intt | `9 n B` — **superseded, now `2 n B`; see §3.3** | 72 n | 288 n |
| lagrange | `8 n B` | 64 n | 256 n |
| roots | `12 n B` | 96 n | 384 n |

The `lagrange` row is **superseded by #162 stage 1 at `5 n B`** — 40 n over a 64-bit field and
160 n over BN254 — and the constant is still exactly integral. It falls rather than rises because
the cubic form held a growing numerator polynomial and its quotient per basis polynomial, where the
quadratic form holds the one numerator product `M` of degree n, the n denominators, the result, and
a copy of the input points. Memory was not the constraint before and is not now; the row is updated
only so that the constant is not quoted stale.

`B = size_of::<F>()`, which is **8 bytes for a 64-bit field and 32 for a 254-bit one — 4x**. That
is deliberately not the **2.5x** `MILESTONE-LARGE-PRIME-FIELDS.md` §5.2 records for the sparse
`(usize, F)` entries the F4 budgets are written in: there the 8-byte index word is paid whatever
the field is, and it dilutes the ratio. A dense univariate coefficient array has no index word, so
the wide field costs the full 4x. **Any byte budget carried over from the F4 side will
under-estimate the univariate layer by 1.6x.**

The constants are unsurprising once named — `mul` holds two inputs and a product of twice the
length, and `UnivariatePolynomial::new` copies the product once; `ntt`'s 7 is the recursive split's
live coefficient and domain vectors summing to a geometric series over the recursion path. They
are reported as measured rather than derived because the measurement is the claim.

**#161 has since removed the transform's share of this.** The two `n B` constants above were the
recursion's, and §3.3 records what replaced them, measured the same way.

### 3.3 The iterative transform (#161), measured against the recursion it replaced

The recursive Cooley–Tukey split in `src/fft/evaluate.rs` was replaced by an iterative in-place
radix-2 kernel: a bit-reversal permutation, then `log n` passes of butterflies over `FFTDomain`'s
own powers read with a stride. `evaluate` and `interpolate` share that kernel, the inverse
direction being the same pass over the batch-inverted domain.

Three costs went with the recursion. Two `i % k` operations per output element per level, where
`k = n / 2` is a runtime value LLVM cannot see is a power of two; `n` twiddle multiplications per
level where `n / 2` suffice, since `w[i + k] = -w[i]`; and an allocation per level, per split half,
and per `UnivariatePolynomial::new` copy.

**Protocol.** Two instances built from one tree — `origin/main` at `418d080` and the same tree with
the kernel replaced — run interleaved as `before, after, before, after`, each `cargo run --release
--example univariate_scaling` with `budget=1.0`, pinned with `taskset --cpu-list 0-7` per
`tools/scoreboard.sh` (moved out in #668), `RUSTC_WRAPPER=""` and a private `CARGO_TARGET_DIR`. Release profile,
`-C target-cpu=x86-64-v3` from `.cargo/config.toml`. Each cell below is the **minimum of the two
rounds**, the convention `examples/batch_inversion.rs` already uses: on a shared workstation the
minimum is the least contaminated estimate. `mul`, `div`, `lagrange` and `roots` reached identical
sizes on both sides in both rounds, which is the control.

The pair sits at `418d080` rather than at the merge commit because the two sides have to differ only
by the kernel. Nothing merged after `418d080` touches the measured path: #124 adds `src/fft/multiply.rs`
as a new file and does not rewire `DensePolynomial`'s `Mul`, #165 adds `src/poly/univariate/karatsuba.rs`
and likewise does not, and #159 is linear algebra. The `ntt` and `intt` stages call neither.

#### Peak live heap bytes — measured, not estimated

From the counting global allocator in the example, attributed to the measured call alone. The
constant is exact in every row, as it was before:

| field | stage | before B/element | after B/element | before | after |
|---|---|---|---|---|---|
| KoalaBear (`u64`-backed) | ntt | 56.0 | **8.0** | `7 n B` | **`1 n B`** |
| KoalaBear (`u64`-backed) | intt | 72.0 | **16.0** | `9 n B` | **`2 n B`** |
| Goldilocks | ntt | 56.0 | **8.0** | `7 n B` | **`1 n B`** |
| Goldilocks | intt | 72.0 | **16.0** | `9 n B` | **`2 n B`** |
| BN254 `Fr` | ntt | 224.0 | **32.0** | `7 n B` | **`1 n B`** |
| BN254 `Fr` | intt | 288.0 | **64.0** | `9 n B` | **`2 n B`** |

`1 n B` for `evaluate` is the one `vec![F::zero(); n]` that is zero-padded, transformed in place,
and returned — the output buffer and the only allocation. `2 n B` for `interpolate` is that buffer
plus the inverse domain, which `FFTDomain::inverse` still produces by batch inversion; the
inversion is taken *before* the coefficient buffer exists, so `batch_invert`'s prefix-product
scratch never becomes the maximum. The old `7` and `9` are §3.2's, kept there.

**Estimated, for contrast, and reported separately because it is not a measurement:** a dense
coefficient array of `n` elements is `n * size_of::<F>()` bytes, so a forward transform that writes
into one buffer has a floor of `1 n B` and an inverse that also holds the inverse domain a floor of
`2 n B`. The measured figures are exactly those floors. Nothing above the floor remains to remove
without changing `FFTDomain` — see the follow-up note at the end of this section.

#### Time, and the local scaling exponent

Seconds, and the speedup as the ratio. A dash is a size the side did not reach inside the budget.

| field | log2 n | ntt before | ntt after | speedup | intt before | intt after | speedup |
|---|---|---|---|---|---|---|---|
| KoalaBear | 18 | 0.0472 | 0.0077 | **6.13x** | 0.0414 | 0.0110 | **3.76x** |
| KoalaBear | 19 | 0.0971 | 0.0162 | **5.99x** | 0.0850 | 0.0232 | **3.66x** |
| KoalaBear | 20 | 0.1983 | 0.0358 | **5.54x** | 0.1917 | 0.0444 | **4.32x** |
| KoalaBear | 21 | 0.4046 | 0.0778 | **5.20x** | 0.3914 | 0.1037 | **3.77x** |
| KoalaBear | 22 | 0.8505 | 0.2004 | **4.24x** | 0.8606 | 0.2707 | **3.18x** |
| KoalaBear | 23 | 1.7392 | 0.4536 | **3.83x** | 1.9688 | 0.6110 | **3.22x** |
| KoalaBear | 24 | — | 1.0157 | — | — | 1.3437 | — |
| Goldilocks | 18 | 0.0410 | 0.0076 | **5.39x** | 0.0412 | 0.0104 | **3.96x** |
| Goldilocks | 19 | 0.0915 | 0.0159 | **5.75x** | 0.0925 | 0.0230 | **4.02x** |
| Goldilocks | 20 | 0.1847 | 0.0372 | **4.97x** | 0.1817 | 0.0498 | **3.65x** |
| Goldilocks | 21 | 0.4090 | 0.0838 | **4.88x** | 0.3854 | 0.1077 | **3.58x** |
| Goldilocks | 22 | 0.8236 | 0.2033 | **4.05x** | 0.8363 | 0.2810 | **2.98x** |
| Goldilocks | 23 | 1.7348 | 0.4705 | **3.69x** | 2.0329 | 0.6241 | **3.26x** |
| Goldilocks | 24 | — | 1.0399 | — | — | 1.3648 | — |
| BN254 `Fr` | 18 | 0.1974 | 0.0755 | **2.61x** | 0.2034 | 0.1016 | **2.00x** |
| BN254 `Fr` | 19 | 0.4252 | 0.1607 | **2.65x** | 0.4436 | 0.2145 | **2.07x** |
| BN254 `Fr` | 20 | 0.9169 | 0.3505 | **2.62x** | 0.9861 | 0.4751 | **2.08x** |
| BN254 `Fr` | 21 | 1.9630 | 0.7377 | **2.66x** | 2.2704 | 0.9897 | **2.29x** |
| BN254 `Fr` | 22 | — | 1.5558 | — | — | 2.0691 | — |

The local exponent is unchanged, as it should be — the asymptotic class was never the problem:

| field | stage | before | after |
|---|---|---|---|
| KoalaBear | ntt | 1.03 – 1.21 | 1.07 – 1.37 |
| KoalaBear | intt | 0.91 – 1.19 | 0.94 – 1.38 |
| Goldilocks | ntt | 1.01 – 1.21 | 1.04 – 1.28 |
| Goldilocks | intt | 0.97 – 1.28 | 1.07 – 1.38 |
| BN254 `Fr` | ntt | 0.93 – 1.12 | 1.06 – 1.15 |
| BN254 `Fr` | intt | 1.03 – 1.20 | 1.06 – 1.15 |

Over `2^16` and above, so that the timer resolution does not dominate. The upper end rises on the
narrow fields: at 30 to 60 ns per element the transform is now close enough to memory-bandwidth
bound that the last few doublings cost slightly more than a doubling. That is the right problem to
have next, and it is not this one.

The gain is **3.7x to 6.1x on the narrow fields and 2.0x to 2.7x on BN254**, and the ratio between
those is the point: the recursion's overhead was index arithmetic and allocation, which is a fixed
cost per element, so it is a larger fraction of a cheap field multiplication than of a 254-bit one.
BN254 was already paying mostly for arithmetic, exactly as §3.1 read off the 4.5x-against-4x ratio.

#### Largest size reached in one second

§3.1's figures for the other stages stand; these are the `ntt` and `intt` rows re-measured. The
budget is one second and the reported size is the first one to exceed it.

| field | stage | before | after |
|---|---|---|---|
| Mersenne-31 | ntt / intt | **2** — s = 1 | **2** — s = 1, unchanged |
| KoalaBear | ntt | 2^23 | **2^24** — the field's whole two-adic range, in 1.02 s |
| KoalaBear | intt | 2^23 | **2^24** |
| Goldilocks | ntt | 2^23 | **2^24** |
| Goldilocks | intt | 2^23 | **2^24** |
| BN254 `Fr` | ntt | 2^21 | **2^22** |
| BN254 `Fr` | intt | 2^21 | **2^22** |

KoalaBear's forward transform no longer stops on the budget at all: it stops because
`two_adicity()` is 24 and there is no primitive `2^25`-th root of unity, and `2^24` lands within a
percent of the one-second budget either way. Goldilocks straddles the budget at `2^24` — 1.04 s in
one round and 0.97 s in the other, so the sweep went on to `2^25` in the second. `2^24` is the
figure to quote and the straddle is the honest qualification on it.

The sweep starts at `2^6`, which is above Mersenne-31's maximum transform size of 2, so the example
reports that field as unreachable rather than measuring it. `src/fft/transform.rs`'s tests derive
the highest size from `F::two_adicity()` and so do cover Mersenne-31 at sizes 1 and 2; a request for
a primitive 4th root of unity there panics in `two_adic_root_of_unity`, which is where the bound
belongs.

#### The instruction census

The issue's first claim is about an instruction, not a time, so it is checked the way
`MILESTONE-SIMD-PARALLELISM.md` §4.1 checks for `__umodti3`: disassemble the release artifact,
split it by symbol, and count. `tools/div_census.sh` does it, restricted to symbols under
`zeebra::fft` because a whole-binary count also sees divisions in unrelated code and would not be
attributable.

Over `target/release/examples/univariate_scaling`:

| | `div`/`idiv` under `zeebra::fft` |
|---|---|
| before | **4** — one in each of the four `evaluate` monomorphizations |
| after | **0**, over 17 matching symbols |

One instruction per monomorphization, not two: x86's `div` yields quotient and remainder together,
so LLVM computes `i / k` and `i % k` with a single 32-bit `div` and derives the rest. It sits in the
output loop, so it executes `n` times per level — `n log n` divisions over the transform, about 193
million at `n = 2^23`. The symbols after the change include the four `evaluate` instances and four
new `transform_in_place` instances, so the kernel is a real out-of-line symbol in each
monomorphization and the count is looking at the code that does the work. The counts were taken on
`574a53c`, after #124; the four before-side divisions are the same four at every base since
27cc999.

#### The multiplication crossover moves down one doubling

`fft_multiplication_crossover<F>()` (#124) is a width-indexed threshold on *product* degree —
16384 for a 4-byte element, 2048 for 5–8 bytes, 512 above — and its own doc comment attributes the
lateness to the transform being "bound by allocation and recursion rather than by field
arithmetic". That is the property this change removes, so the threshold is now too high. Measured
the same way #124 measured it, from the example's `mul` and `fftmul` rows:

```text
cargo run --release --example univariate_scaling -- koalabear budget=0.02
cargo run --release --example univariate_scaling -- bn254 budget=0.02
```

A small budget deliberately, and at the time necessarily: the `fftmul` stage then asserted its
product against `&a * &b`, so its verification was quadratic in the operand degree and a
one-second budget pushed that verification past operand `2^20`, which does not finish. **#189 has
since removed that constraint** — the stage checks against schoolbook only to `n = 2^12` and by
evaluation agreement above it — so this table's budget is no longer forced, but the figures are
kept as taken. The crossover is a small-degree measurement and a larger budget would not have
changed it. Milliseconds, minimum of two interleaved rounds, `taskset --cpu-list 0-7`:

| element | side | operand `2^8` | `2^9` | `2^10` | `2^11` | crossing |
|---|---|---|---|---|---|---|
| 8 B (KoalaBear in `u64`) | before | 0.10 / 0.20 | 0.50 / 0.40 | 1.80 / 0.80 | 7.70 / 1.90 | product degree **1022** |
| 8 B | after | 0.10 / 0.00 | 0.50 / 0.10 | 2.10 / 0.10 | 8.00 / 0.30 | product degree **510** |
| 8 B (Goldilocks) | before | 0.20 / 0.20 | 0.50 / 0.40 | 2.20 / 0.90 | 8.60 / 1.80 | product degree **1022** |
| 8 B (Goldilocks) | after | 0.10 / 0.00 | 0.50 / 0.10 | 2.10 / 0.10 | 8.60 / 0.30 | product degree **510** |
| 32 B (BN254 `Fr`) | before | 1.50 / 0.80 | 6.10 / 1.50 | 24.80 / 3.20 | — | product degree **510** |
| 32 B (BN254 `Fr`) | after | 1.50 / 0.30 | 6.00 / 0.60 | 23.20 / 1.30 | — | product degree **254** |

Each cell is `mul / fftmul`. The `mul` column is unchanged code and agrees between the two sides to
within the print precision, which is the control for this table.

**The crossing moves down exactly one doubling on every field measured.** Rounded up to the next
power of two as #124 does, so the dispatcher never picks the slower route, the thresholds become
**512** for a 5–8 byte element (from 2048) and **256** above 8 bytes (from 512). The 4-byte row is
not measurable from this example — it sweeps the `u64`-backed narrow fields so that
`size_of::<F>()` is 8 throughout — so 16384 is left for whoever re-measures `fields::KoalaBear`
directly. Recalibrating the constant is #124's number and is not changed here; #185's
schoolbook → Karatsuba → NTT dispatch depends on it, and its Karatsuba band narrows at the top by
the same doubling.

> **#185 recalibrated it, and only one of these two figures survived.** The thresholds above are
> the right answer to *schoolbook* against the transform, and the dispatcher's question turned out
> to be Karatsuba against the transform — a different comparand, moving two of the three tiers in
> directions this note could not predict. 8 bytes did land at 512; 32 bytes did **not** go to 256
> but stayed at 512, because Karatsuba is still 1.18x ahead at product degree 254 over BN254; and
> the 4-byte row this note left open measures **4096**, not 16384. §4.1.2 has the measurement.

#### What is left, and what it would need

`FFTDomain::inverse` is now the only remaining `n`-element allocation in `interpolate`, and
[`batch-inversion.md`](batch-inversion.md) §4 already names the way to remove it: for a domain that
really is the `n` powers of a primitive `n`th root, `w^-i = w^(n-i)`, so the inverse is a
permutation of the domain — zero inversions and zero multiplications. That note recorded the
identity as unavailable "because `FFTDomain` does not record whether it is geometric". The kernel
now *requires* it to be, and checks a necessary condition (`w^(n/2) = -1`) in O(1), so the argument
has changed; making the domain inverse free is a change to a public type's shape and belongs to
whatever next needs `intt` faster. It would take `interpolate` from `2 n B` to `1 n B`.

## 4. The gap list

### 4.1 Multiplication: a quasi-linear path, and a very late crossover

**Closed by #124.** `multiply`, `multiply_above` and `multiply_over_domain` in `src/fft/multiply.rs`
pad to a power of two, transform both inputs, multiply pointwise and invert. The sweep's `fftmul`
row measures exponent 0.90–1.15, against 1.93–2.14 for schoolbook — 1.03–1.27 on §3's re-take
after #189, against 1.95–2.01 for schoolbook in the same run.

> **#185 joined the three routes.** `multiply` now dispatches schoolbook → Karatsuba → transform,
> and the fallback for a field that cannot host a domain is Karatsuba rather than schoolbook. The
> schoolbook-versus-transform crossings in this subsection are therefore **no longer the thresholds
> the dispatcher uses**; they are kept because they are what §4.1.1's and §3.3's figures were taken
> against. §4.1.2 has the thresholds that replaced them and the measurement that produced them.

> **#1225: it now does**, through the deterministic root #783 added; §4.1.3. The paragraph below
> is the state before that.

`Mul` cannot reach the transform, and that part has not changed: choosing a domain needs a
primitive `2^k`-th root of unity, so it needs `KnownOrder` and a source of randomness, neither of
which `Mul`'s signature can carry — and `KnownOrder` is exactly what the Gröbner core refuses to
require of a coefficient type (`test_the_grobner_stack_needs_no_field_cardinality`). Karatsuba
carries no such obstacle, and **since #231 the operator dispatches to it**; §4.1.2 has the
measurement and the two things that had to be fixed first. Mersenne-31, whose two-adicity of 1 rules the transform out
entirely, needs no CRT or Kronecker fallback for correctness: `multiply` falls back on precisely
that failure.

**The crossover is much later than the asymptotics suggest, and it is not one number.** Medians of
21 interleaved runs pinned to one core, as the ratio of schoolbook time to transform time against
the degree of the product:

| product degree | KoalaBear (4 B) | Zp65537 (8 B) | Goldilocks (8 B) | BN254 `Fr` (32 B) |
|---:|---:|---:|---:|---:|
| 256 | 0.03x | 0.23x | 0.20x | 0.61x |
| 1024 | 0.10x | 0.84x | 0.73x | **2.1x** |
| 2048 | 0.19x | **1.5x** | **1.4x** | 4.1x |
| 8192 | 0.70x | 5.7x | 5.5x | 12.7x |
| 16384 | **1.3x** | 11.7x | 10.4x | 23.6x |

Schoolbook wins until degree ~460 over a 254-bit field, ~1500 over a 64-bit one and ~12000 over a
32-bit one — a 26x spread. `fft_multiplication_crossover::<F>()` is therefore indexed by
`size_of::<F>()`, at 512, 2048 and 16384, each rounded up from the measurement so the dispatcher
never picks the slower route.

**The spread is a finding about the transform, not about the fields.** At degree 16384 it takes the
same 13 ms over KoalaBear, Zp65537 and Goldilocks, three fields whose schoolbook times there differ
by 9x. So this NTT is bound by allocation and recursion rather than by field arithmetic: `evaluate`
rebuilds coefficient vectors and re-splits the domain at every level of the recursion. `fftmul`'s
peak is **208 bytes per element** — 26 `n B` — against 32 for schoolbook and 56 for a single
`evaluate`, for a computation that is three transforms. An in-place iterative transform would move
all three crossovers at once, and is now the highest-value piece of work in the layer.

**#161 did that, and the byte figure moved with it.** §3's re-take measures `fftmul`'s peak at
**96 bytes per operand element** — `12 n B` — flat across every row from `n = 64` to `n = 2^22`.
The 208-byte figure above is the pre-#161 measurement, kept because the rest of this subsection's
argument was built on it.

**#165 adds the third route, between the two.** Karatsuba is `n^log2(3)`: subquadratic, not
quasi-linear, so the heading above still holds and the transform is still the only quasi-linear
path. What it does is own the band `fft_multiplication_crossover` leaves to schoolbook. Its own
crossover is 48 coefficients at 4 bytes an element, 16 at 8 and 4 above that, against the
transform's 16384, 2048 and 512 as those stood here — so the band Karatsuba owns is **three orders
of magnitude wide on the narrow fields** and it includes every degree `pow_mod`, `gcd` and
`separate_equal_degree` reach today. It also needs nothing from the field but a ring, so unlike the
transform it is available over Mersenne-31 without falling back. §4.1.1 measures it.

> #185 narrowed the band at the top, by re-measuring the transform's thresholds against Karatsuba
> rather than against schoolbook: 4096 / 512 / 512. The band is still **85x** wide in degree at 4
> bytes and 32x at 8, and over Mersenne-31 it is unbounded above, since no transform exists there at
> any degree. §4.1.2.

The transform-size ceiling is worth stating as a real bound rather than an asymptotic one: `2^24`
for KoalaBear, `2^28` for BN254, `2^32` for Goldilocks and BLS12-381. At `7 n B`, BN254's full
`2^28` ceiling was **60 GB** and, extrapolating from 1 032 ns/element, about **5 minutes** — so
even then the two-adicity bound, not this workstation, was what bound BN254; BLS12-381's `2^32`
would have needed 962 GB, so there memory bound first, at roughly `2^30`.

**Both figures are superseded by §3.3.** At `1 n B` and 366 ns/element, BN254's `2^28` ceiling is
**8.6 GB** and about **100 seconds**, and BLS12-381's `2^32` is **137 GB** — which fits on this
workstation, so **memory no longer binds anywhere**: every field's transform is bound by its own
two-adicity. KoalaBear's whole range now runs in under a second (§3.3).

#### 4.1.1 Karatsuba, measured per element width (#165)

> **Superseded as a statement about what runs, not as a measurement.** The sentence below that the
> helper "is a standalone helper, called from nothing yet" was true when written and is false after
> #185: `multiply_dense` is now reached from `fft::multiply`'s two fallbacks. The figures in this
> subsection are unaffected — they measure the kernel, which did not change — and §4.1.2 measures
> the dispatched path.

`src/poly/univariate/karatsuba.rs` multiplies two coefficient slices by recursive three-way
Karatsuba down to a schoolbook base case. It is a standalone helper, called from nothing yet:
`Mul` is untouched and `fft::multiply`'s two `a * b` call sites — below its crossover, and on the
no-suitable-domain fallback — are where it belongs and are left for the follow-up. So every
`mul`, `div` and `roots` figure in §3 stands unchanged and is **not** superseded. What follows
measures the helper directly.

`examples/karatsuba_crossover.rs` is the instrument. Both arms are the same code differing only in
the base case — `usize::MAX` never recurses and so is plain schoolbook — so the inner kernel is
identical on both sides and the measured difference is the recursion and nothing else. Each
figure is an arm's fastest over up to 9 interleaved passes, `taskset`-pinned to cores 0–7, release
profile (fat LTO, one codegen unit, `-C target-cpu=x86-64-v3`):

```
cargo run --release --example karatsuba_crossover
```

The base case is **not one number**, and that is the result worth recording:

| field | element | base case = crossover | first measured win | speedup at `2^14` | `(n/B)^0.415` predicts |
|---|---|---|---|---|---|
| Mersenne-31 / KoalaBear (`u32`) | 4 B | **48** | n = 64, 1.14x | **10.7x** | 11.3x |
| Mersenne-31 (`u64`) | 8 B | **16** | n = 16, 1.18x | **17.9x** | 17.8x |
| Goldilocks | 8 B | **16** | n = 16, 1.10x | **16.9x** | 17.8x |
| BN254 `Fr` | 32 B | **4** | n = 16, 1.70x | **22.9x** | 31.6x |

The crossover *is* the base case, by construction rather than by measurement: below it the helper
takes the schoolbook branch and is the same code, so there is nothing to cross. The column beside
it is the smallest **measured** size at which the fastest Karatsuba arm beat schoolbook; the sweep
doubles, so it brackets rather than lands on the base case.

The base case falls **12x** across the widths, in the direction the cost of one field
multiplication predicts: a 4-byte multiply is cheap and its schoolbook inner loop vectorizes, so
the extra additions have to be amortized over a much larger leaf than they do over a 254-bit
field, where the measurement wants to recurse almost all the way down. Carrying one threshold
across the widths is not free — at `2^14`, using 16 everywhere costs **1.53x** on the 4-byte field
and 1.21x on BN254; using 48 everywhere costs 1.46x on the 8-byte fields and **1.84x** on BN254.

Scaling exponents, least-squares over `2^9 … 2^14` at the base case above:

| field | schoolbook | Karatsuba |
|---|---|---|
| Mersenne-31 (4 B) | 2.001 | **1.595** |
| Mersenne-31 (8 B) | 1.989 | **1.589** |
| Goldilocks | 1.990 | **1.584** |
| BN254 `Fr` | 2.015 | **1.613** |

Against schoolbook's 2.00 and `log2(3) = 1.585`. The exponent has moved, and the measured
speedups track `(n/B)^(2 - log2(3))` to within 5% on three of the four fields, which is the check
that the recursion is firing all the way down rather than being a constant-factor win mislabelled.
BN254 is 28% under its prediction, and that residue is the per-level additions and the
`z1 = t - z0 - z2` passes, which are relatively dearer there because a base case of 4 makes the
recursion 12 levels deep rather than 10.

Peak live heap bytes, same counting allocator as §3.2, measured at `n = 1024`:

| path | estimated | measured at `n = 1024` |
|---|---|---|
| slice schoolbook | `2 n B` | 2.00 `n B` |
| slice Karatsuba | `6 n B` | 5.93–5.96 `n B` |
| `Mul` (§3.2's `mul` row) | `4 n B` | 4.00 `n B` |
| Karatsuba through `UnivariatePolynomial::new` | `6 n B` | 5.93–5.96 `n B` |

The measured column approaches the estimate from below and reaches it: 5.47 `n B` at n = 128,
5.93 at 1 024, 6.00 at 16 384, the shortfall being the `-1` per recursion level.

The `6 n B` is the `2 n B` output plus a `4 n B` scratch arena: one allocation for the whole
recursion rather than a `Vec` per node, with each level carving `4 ceil(m/2) - 1` elements for
`a0 + a1`, `b0 + b1` and their product, and the series summing to `4 m`. It is **1.5x** `Mul`'s
`4 n B`, not more, because the arena is freed before `UnivariatePolynomial::new` copies — so the
two peaks do not stack. Whole-process peak resident for the sweep over all four fields was 7.7 MB.

No null result to report: Karatsuba wins on every field measured, including the 4-byte narrow one,
once the base case is the measured one. The honest limit is the one the issue stated in advance —
at the degrees this crate reaches today the gain is a constant-factor 10–23x, not a change in
which degrees are reachable, and `div` is not Karatsuba and will not move.

> **The last clause is superseded, and by this kernel.** `div` is Karatsuba now: #231 put the
> dispatcher on `Mul`, which is the condition #193 was waiting on, and #193's Newton inversion
> calls the kernel above. `div`'s exponent moved from 2 to 1.59 and its reachable degree doubled
> over KoalaBear and quadrupled over BN254 `Fr` — so this section's "not a change in which degrees
> are reachable" is also narrower than it reads. See §4.5.

#### 4.1.2 The dispatcher, and the threshold that had to be re-measured (#185)

#165's kernel and #124's transform landed without either calling the other. #185 joined them, and
the work turned out to be less about the wiring than about the constant: **`fft_multiplication_crossover`
could not be inherited from any earlier figure, in either of the two forms it was available in.**

##### The correction

Both earlier calibrations measured **schoolbook against the transform** — #124 at 16384 / 2048 / 512
product degree for 4-, 8- and 32-byte elements, and #161 re-measuring the 8- and 32-byte rows one
doubling lower at 512 / 256 (§3.3). Once Karatsuba sits between them the dispatcher's question is
not that one. Below the threshold the route it takes is `multiply_dense`, which is Karatsuba above
its own base case, and §4.1.1 measures Karatsuba at 10.7x–22.9x schoolbook at `2^14`. A threshold
calibrated against schoolbook is calibrated against a route the dispatcher never takes.

The expected consequence was that the crossing would move *up*, since the comparand got faster. It
does on one tier and down on another, which is why this had to be measured rather than reasoned
about:

| element | #124 | #161, schoolbook-vs-transform | **#185, Karatsuba-vs-transform** | moved |
|---|---:|---:|---:|---|
| 4 bytes | 16384 | not measurable from `univariate_scaling` | **4096** | down 4x |
| 8 bytes | 2048 | 512 | **512** | down 4x |
| 32 bytes | 512 | 256 | **512** | unchanged |

Two of the three rows would have been wrong had either earlier figure been carried over:

- **The 4-byte tier was never measured against anything.** §3.3 says so explicitly — the example
  "cannot reach product degree 16 384 on that field within the budget" — so 16384 stood as an
  unverified bound. At product degree 32766 over KoalaBear the transform is **2.98x** ahead of
  Karatsuba, which the old threshold gave away entirely. This is the tier the F4 and resultant
  workloads run over.
- **The 32-byte tier must not fall to 256.** Karatsuba is still **1.18x** ahead at product degree
  254 over BN254 `Fr`, so taking #161's schoolbook crossing would have moved this threshold the
  wrong way and paid the transform's setup on a band Karatsuba owns.

##### The instrument

`examples/multiplication_dispatch.rs`. Three arms per size, all reached through the shipped public
API rather than through a kernel, so what is timed is the dispatched path:

| arm | call | what it is |
|---|---|---|
| schoolbook | `&a * &b` | `DensePolynomial`'s `Mul`, unchanged |
| dense | `multiply_above(a, b, u32::MAX, rng)` | cannot reach the transform, so exactly `multiply_dense` |
| ntt | `multiply_above(a, b, 0, rng)` | always attempts the transform |

Interleaved within each repetition and the minimum taken over up to seven, `taskset --cpu-list 4`,
under the benchmark lock. The three arms are asserted equal to each other once per size outside the
timing. A field whose two-adicity cannot host the domain takes arm 2 as arm 3's fallback by design,
so those rows are marked `(fallback)` and excluded from the crossing rather than read as transforms.

Microseconds, minimum of the interleaved repetitions. Operand lengths; the product degree is
`2 len - 2`:

| field | operand len | product deg | schoolbook | dense | ntt | school/dense | dense/ntt |
|---|---:|---:|---:|---:|---:|---:|---:|
| KoalaBear | 1024 | 2046 | 294.3 | 81.6 | 98.8 | 3.61x | 0.83x |
| KoalaBear | 2048 | 4094 | 1154.0 | 245.9 | 207.3 | 4.69x | **1.19x** |
| KoalaBear | 8192 | 16382 | 18368.9 | 2280.2 | 1065.2 | 8.06x | 2.14x |
| KoalaBear | 16384 | 32766 | 70613.0 | 6498.6 | 2157.0 | 10.87x | 2.98x |
| KoalaBear | 65536 | 131070 | skipped | 59205.8 | 9535.6 | — | 6.21x |
| Zp65537 | 64 | 126 | 13.0 | 6.1 | 7.8 | 2.13x | 0.78x |
| Zp65537 | 128 | 254 | 41.0 | 14.6 | 13.1 | 2.80x | **1.12x** |
| Goldilocks | 128 | 254 | 33.4 | 13.3 | 14.9 | 2.51x | 0.89x |
| Goldilocks | 256 | 510 | 134.4 | 40.6 | 30.8 | 3.31x | **1.32x** |
| BN254 `Fr` | 128 | 254 | 379.6 | 111.6 | 131.2 | 3.40x | 0.85x |
| BN254 `Fr` | 256 | 510 | 1521.1 | 355.7 | 281.0 | 4.28x | **1.27x** |

The crossings, as the bracket between the two adjacent doublings that straddle them — the sweep
doubles, so it brackets rather than lands on them. Reproduced across three separate pinned runs,
the KoalaBear bracket identical in all three:

| field | crossing | rounded up |
|---|---|---:|
| KoalaBear (4 B) | (2046, 4094] | **4096** |
| Zp65537 (8 B) | (126, 254] | 256 |
| Goldilocks (8 B) | (254, 510] | **512** |
| BN254 `Fr` (32 B) | (254, 510] | **512** |

The two 8-byte fields land in adjacent brackets, so the tier is set to the later of them. Rounding
up is #124's convention and errs toward the route that is cheaper at small sizes; the cost of
erring that way is bounded and visible — on Zp65537 between 256 and 512 the transform is at most
1.60x ahead — where erring the other way pays the transform's fixed setup on every product in the
band.

##### The 4-byte figures and the ISA floor they were taken at (#244)

#244 was filed from this section's own measurements, reporting the 4-byte crossing as "contingent
on a codegen decision" because the same commit measured 4096 in one artifact and 1024 in another.
**That diagnosis was wrong, and the real cause is a trap this repository had already documented.**

The two artifacts differed by whether the shell that built them set `RUSTFLAGS`, not by the build
invocation:

```text
cargo build --release                          -> -C target-cpu=x86-64-v3
RUSTFLAGS="-D warnings" cargo build --release  -> no target-cpu at all
RUSTFLAGS="" cargo build --release             -> no target-cpu at all
```

`RUSTFLAGS` **replaces** `target.*.rustflags` rather than adding to it. `MILESTONE-SIMD-PARALLELISM.md`
§3.1 records this costing a silent CI regression once already — "the CI workflow set
`RUSTFLAGS: -D warnings`, which would have discarded the ISA floor entirely" — and
`.cargo/config.toml` warns about it in a comment. CI states both flags and is correct. The
ad-hoc measurement commands behind #185 and #231 set only one, and so measured a baseline
x86-64 build with no AVX2. A 4-byte Montgomery multiply vectorizes and an 8-byte one does not
(§8.3 of that milestone), which is why only the 4-byte figures moved and why it looked like a
property of the 4-byte kernel.

Verified directly: `cargo build -v | grep target-cpu` shows `x86-64-v3` with no `RUSTFLAGS` and
nothing at all with it set, and `tools/vec_census.sh` counts **65 vector multiplies** in the first
artifact and **0** in the second.

**The crossover constant is unaffected.** #185 shipped 4096 / 512 / 512 from runs that happened not
to set `RUSTFLAGS`, which is the shipped configuration. Re-measured at v3 with a corrected
instrument, the crossings are (2046, 4094], (254, 510] and (254, 510] — **4096 / 512 / 512**,
unchanged. The 1024 figure was the artifact of a build with no AVX2 and is not a property of
anything.

**What changed to stop this recurring.** `tools/vec_census.sh` counts vector multiplies in an
artifact and with `--require` exits nonzero when there are none — whole-artifact rather than
symbol-filtered, because under fat LTO the kernels are inlined and no symbol named for them
survives, so a filter reports a false negative. And `util::isa_floor()` is printed in the header of
every measurement example here, so no figure can be recorded without its ISA beside it:

```text
ISA: x86-64-v3 or better (AVX2)
ISA: baseline x86-64, NO AVX2 — RUSTFLAGS probably displaced the ISA floor
```

Not a `#[test]` asserting AVX2: `.cargo/config.toml` applies only when cargo runs in this directory
and is explicitly not inherited by consumers, so such a test would fail for every downstream build.

##### #231's figures, re-taken at the floor

#231's A/B set `RUSTFLAGS=""`, so its figures are baseline-x86-64 ones. Re-run at v3, three
variants from one tree — **A** pre-#231 entirely, **B** main, **C** main's `Mul` with the pre-#231
loop order — interleaved, `taskset`-pinned, minimum of three rounds. The headline holds; two
details do not.

| field | stage | size | A pre-#231 | B main | A/B | C/B |
|---|---|---:|---:|---:|---:|---:|
| KoalaBear | **roots** | 2048 | 56.181 ms | 35.999 ms | **1.56x** | 1.01x |
| KoalaBear | mul | 4096 | 4.005 ms | 0.644 ms | 6.22x | 1.01x |
| KoalaBear | lcm | 4096 | 10.064 ms | 6.647 ms | 1.51x | 1.00x |
| KoalaBear | **from_zeros** | 512 | 0.393 ms | 0.083 ms | **4.71x** | **5.27x** |
| KoalaBear | div *(control)* | 4096 | 4.564 ms | 4.561 ms | 1.00x | 1.00x |
| BN254 `Fr` | **roots** | 256 | 945.206 ms | 544.186 ms | **1.74x** | 1.01x |
| BN254 `Fr` | mul | 1024 | 21.318 ms | 3.014 ms | 7.07x | 1.01x |
| BN254 `Fr` | lcm | 1024 | 46.942 ms | 29.084 ms | 1.61x | 1.00x |
| BN254 `Fr` | from_zeros | 512 | 5.270 ms | 5.561 ms | **0.95x** | 0.94x |
| BN254 `Fr` | div *(control)* | 1024 | 19.773 ms | 21.968 ms | **0.90x** | 1.00x |

**What holds.** `roots` is 1.28x–1.56x over KoalaBear and 1.39x–1.74x over BN254, against the
1.32x–1.67x and 1.44x–1.66x #231 reported — the same conclusion from different numbers. `mul` and
`lcm` likewise.

**Two corrections to #231.**

The **loop swap is worth about 5x, not 2.5x**, and it is not free. The `C/B` column isolates it:
5.27x on KoalaBear `from_zeros` at 512 zeros, where #231 measured 2.5x at baseline — the swapped
shape has a long inner loop, which is the shape that can vectorize, so the gain is larger exactly
where AVX2 exists. But on BN254 the same column is **0.94x**: the swap costs 6% on a 32-byte
element. #231's commit message and `karatsuba.rs`'s doc comment both say BN254 "does not move
either way", which was true at baseline and is false at the floor. The trade is ~5x on 4-byte
against ~6% on 32-byte, and it is worth making — but it is a trade and was reported as free.

The **control is not flat on BN254**: `div_isolated` is 0.90x at two of three sizes, reproducibly,
where #231 reported "flat to within 1% in 12 of 12 cells". `C/B` is 1.00x there, so the swap is not
the cause; `div_with_remainder` contains no polynomial multiplication, so this is the `Mul` change
perturbing its code layout under fat LTO. It is dominated — `roots` contains `div` and is still
1.74x ahead on the same field — but #231's claim that nothing moved was a claim about the wrong
build, and the honest statement is that a 10% layout effect on long division over a 32-byte element
is present and unexplained.

Everything #185 and #231 concluded survives; what does not survive is the precision several of
their figures were quoted to.

##### Mersenne-31: the fallback measured, since it is the only route there

Two-adicity 1, so no domain exists past two points and `multiply_above` takes its
`unwrap_or_else` arm at every size. Before #185 that arm was schoolbook. The `ntt` column below is
that fallback, and its agreement with the `dense` column to within 1% is the check that it *is* the
fallback:

| operand len | product deg | schoolbook us | dense us | ntt us (fallback) | school/dense |
|---:|---:|---:|---:|---:|---:|
| 16 | 30 | 0.3 | 0.1 | 0.2 | 1.80x |
| 256 | 510 | 22.4 | 10.2 | 10.1 | 2.20x |
| 1024 | 2046 | 338.6 | 91.3 | 91.4 | 3.71x |
| 4096 | 8190 | 5297.6 | 830.2 | 830.6 | 6.38x |
| 16384 | 32766 | 80314.3 | 7176.7 | 7237.7 | **11.19x** |

So on the field every F4 benchmark in this crate runs over, where the transform is unavailable at
every degree, the dispatcher's whole gain is this column: **1.80x at operand length 16 rising to
11.19x at 16384**, from a route that was previously unreachable.

##### `DensePolynomial::Mul`: dispatched, and what it cost to get there (#231)

#185 left this as a separate decision and asked for one with measurement behind it. #231 took it,
in the two steps the issue sequenced, and the second step turned up a regression that had to be
fixed in shared code before the operator could land.

**Step one: an oracle that is not the thing under test.** `&a * &b` was the comparand for *every*
test in `fft::multiply` and for five in `karatsuba`. Dispatching `Mul` to `multiply_dense` would
have made the Karatsuba tests compare Karatsuba against itself and the transform tests compare the
transform against Karatsuba — all still green. `test_support::schoolbook_product` is the definition
written out, sharing code with neither route, and it is itself pinned against products computed by
hand. That commit changed no behaviour: the same tests pass before and after.

**Step two, and the thing that was nearly missed.** #185 named the risk precisely — "small products
dominate by *count* in F4 and FGLM even though large ones dominate by time. A change that adds
overhead to the smallest products can lose overall while winning every individual large product."
It does, and the first A/B found it: `from_zeros`, which folds one linear factor at a time and so
multiplies `len x 2` throughout, measured **0.74x** over KoalaBear.

The cause was not the dispatch. `schoolbook_into` iterated the *longer* operand outside and the
shorter inside, so a `512 x 2` product paid the `out[i..].iter_mut().zip(..)` setup 512 times for
two multiplies each. In-process, both routes in one binary so there is no cross-binary variance:

| shape | inline double loop | `multiply_dense`, long outer | after the swap |
|---|---:|---:|---:|
| KoalaBear 8 x 2 | 36.5 ns | 37.8 ns (0.97x) | 19.9 ns (**1.96x**) |
| KoalaBear 32 x 2 | 99.4 ns | 125.6 ns (0.79x) | 45.4 ns (**2.34x**) |
| KoalaBear 128 x 2 | 356.8 ns | 481.7 ns (0.74x) | 147.7 ns (**2.56x**) |
| KoalaBear 512 x 2 | 1406.4 ns | 1902.7 ns (0.74x) | 589.8 ns (**2.54x**) |
| BN254 512 x 2 | 22236 ns | 22433 ns (0.99x) | 21044 ns (1.08x) |

**BN254 does not move in either direction**, and that is the evidence that the cost was the loop
shape and not the arithmetic: a 254-bit multiply is ~19 ns against ~1 ns of setup, so there is
nothing there for the setup to be a fraction of. On a 4-byte field the multiply is ~1.3 ns and the
setup is the larger half.

The swap is in shared code, so Karatsuba's own leaves get it too, and the old inline `Mul` had the
bad order as well — which is why the fixed dispatched path is 2.5x the operator it replaced on that
shape rather than merely even with it.

**The A/B, re-run against the final tree.** Two binaries from one tree differing only in `Mul`'s
body, built into private target directories, `md5sum`-checked distinct, interleaved under
`taskset --cpu-list 4` and the benchmark lock, minimum of three rounds. `examples/univariate_scaling.rs`
cannot serve as the harness until #189 is fixed — its `fftmul` stage verifies against `&a * &b`, so
the verification is quadratic in the operand degree and the sweep does not terminate at any budget
reaching interesting sizes.

| field | stage | size | `Mul` schoolbook | `Mul` dispatching | ratio |
|---|---|---:|---:|---:|---:|
| KoalaBear | **roots** | 256 | 2.035 ms | 1.538 ms | **1.32x** |
| KoalaBear | **roots** | 1024 | 27.418 ms | 17.359 ms | **1.58x** |
| KoalaBear | **roots** | 2048 | 103.901 ms | 62.154 ms | **1.67x** |
| KoalaBear | mul | 1024 | 0.528 ms | 0.143 ms | 3.70x |
| KoalaBear | mul | 4096 | 8.392 ms | 1.292 ms | 6.49x |
| KoalaBear | lcm | 4096 | 17.696 ms | 10.702 ms | 1.65x |
| KoalaBear | from_zeros | 512 | 0.440 ms | 0.155 ms | **2.83x** |
| KoalaBear | div *(control)* | 4096 | 7.644 ms | 7.751 ms | 0.99x |
| BN254 `Fr` | **roots** | 128 | 269.120 ms | 175.231 ms | **1.54x** |
| BN254 `Fr` | **roots** | 256 | 1084.052 ms | 652.755 ms | **1.66x** |
| BN254 `Fr` | mul | 1024 | 25.665 ms | 3.512 ms | 7.31x |
| BN254 `Fr` | lcm | 1024 | 56.007 ms | 33.768 ms | 1.66x |
| BN254 `Fr` | from_zeros | 512 | 5.856 ms | 5.646 ms | 1.04x |
| BN254 `Fr` | div *(control)* | 1024 | 24.483 ms | 24.380 ms | 1.00x |

`roots` is the binding univariate stage per §5, and it is `O(log q)` products at the working degree
through `pow_mod_limbs`. `lcm` and `from_zeros` are the other two `Mul` callers worth naming;
`Polynomial::pow`, `compose` and `shift` are built on the same operator.

> **This subsection's figures are baseline-x86-64 ones**, taken before #244 found that their build
> commands set `RUSTFLAGS` and so discarded the ISA floor. The conclusions hold; the numbers are
> superseded by "#231's figures, re-taken at the floor" above, which is the table to quote.

**#185's control anomaly, and the part of this paragraph that was also wrong.** #185 reported
KoalaBear `div` at 0.89x–0.91x, unexplained. At the time this read as settled: `div_with_remainder`
is identical in both binaries — same instruction count, 1609, and zero `vpmuludq` in both — so there
seemed to be nothing in the artifact for a 10% effect to live in, and re-measured with an isolated
arm the control was flat in 12 of 12 cells.

**The "zero `vpmuludq` in both" was the symptom, not the control.** Both artifacts lacked AVX2
entirely, which is why neither had a vector multiply anywhere; the observation showed only that the
two builds were equally crippled. Re-measured at the floor, the control is flat on KoalaBear
(1.00x, 0.99x, 1.00x) and **0.90x on BN254** at two of three sizes, reproducibly — so a ~10% layout
effect on long division over a 32-byte element is real and still unexplained. It is dominated:
`roots` contains `div` and is 1.74x ahead on the same field. #185's KoalaBear reading does look
environmental, since it does not reproduce in either ISA state; the claim that nothing moved
anywhere does not survive.

**One instrument needed pinning down afterwards.** `examples/univariate_scaling.rs`'s **mul** row
is the quadratic baseline every crossover in §3.1 and §4.1 is quoted against, and it reached that
baseline through `&a * &b`. With the operator dispatching, that row would silently have started
measuring Karatsuba — the A/B above puts the same product at 3.70x and 6.49x faster at operands
1024 and 4096, a ratio growing with size, so the row's documented exponent of 2.00 would have
drifted toward 1.59 and every crossover quoted against it would have moved for no reason anyone
could see. The row now calls `karatsuba_unstable(.., usize::MAX)` — a base case the recursion never
passes, so the plain double loop — and re-measures at exponent 1.93–2.04 and 32.0 bytes an element
over KoalaBear, which is §3.2's `4 n B` unchanged. The **fftmul** stage's comparand is still the
operator, which is still an independent check but is no longer the same implementation as the
**mul** row; the verification line it prints says so rather than claiming schoolbook.

**The blast radius does not reach the Gröbner core.** F4, Buchberger and FGLM are `SparseMultiPoly`
throughout; the only `Mul` sites under `grobner::` are `Monomial * Monomial` in `f4::symbolic` and
multivariate products in tests, and `grobner::resultant`'s `&result * p` is multivariate too.
Checked by grep rather than assumed, which is what #231 asked for. So #185's worry about small
products dominating by count in F4 does not apply to this operator — though it did apply, in a
different place, and §4.1.2's step two is where it showed up.

#### 4.1.3 The operator reaches the transform (#1225)

#1206 found the largest univariate gap to FLINT on every NTT-friendly field was routing: `&a * &b`
stopped at Karatsuba, so Newton `divrem`, `pow_mod`, `compose_mod`, the subproduct trees and
half-GCD, all built on it, climbed at `n^0.58` above the point where `fft::multiply` had long since
switched. #1225 gives the operator, and Newton division's slice products, a third route, in
`src/poly/univariate/product.rs`.

**The obstacle was the signature, and #783 had already removed it.** A domain needs a primitive
`2^k`-th root of unity. `fft::multiply` finds one with `KnownOrder` and an rng, and `Mul` carries
neither. `FiniteField::transform_root_of_unity`, added for the transform tree, returns a
deterministic root with no rng and no `KnownOrder` bound. The operator takes its root from that hook and
multiplies through `multiply_over_domain`, the entry point `fft::multiply` uses, so later work
on the transform reaches both. There is no randomness anywhere in the route, and both routes
compute the exact product, so the output is the Karatsuba output at every size. The tests check
this against `test_support::schoolbook_product` across the crossover on KoalaBear, BabyBear,
Goldilocks, Zp65537 and BN254. Fields with no usable root and no word residue keep Karatsuba
at every degree: `GF(2^8)` and `GF(13^4)`. Mersenne-31, `Zp7` and `Zp12289` past its 4096-point
limit keep it up to the multi-modular crossover. Every primitive named above gives the same
answer with the route on and forced off.

**Word primes without the two-adicity take #1226's multi-modular product.** Mersenne-31 and
`2^64 - 59` are examples. Rebased onto #1229, the dispatcher's fallback arm calls
`try_multiply_multimodular`, which is bounded on `FiniteField` and reads its modulus off
`FiniteField::word_residue`, so it needs no `KnownOrder` either. It is costed and blocked like the
in-field route, anchored at `multimodular_multiplication_crossover` (4096 for 8-byte elements,
32 768 for 4-byte ones). It is considered only when the field's root cannot hold even the
smallest block domain, the same order `fft::multiply` tries them in. Tests check `2^64 - 59`
against the definition across that crossover, Mersenne-31 at its 4-byte crossover against
Karatsuba, and Newton division and `pow_mod` over `2^64 - 59` on both routes.

**The decision is a cost comparison, not `fft::multiply`'s degree rule.** Taking the transform at
every product degree from `fft_multiplication_crossover` measured **0.85x** on a whole BN254
division (dividend 511, divisor 255). Its Newton quotient product is 257 x 257, length 513,
and pays for a 1024-point domain. #185's crossings were taken on power-of-two operands, whose
products nearly fill their domains, so they never showed that padding. The route therefore
compares `blocks * size * log2 size` against Karatsuba's `long * short^(log2 3 - 1)`. The two
scales are set equal where #185 measured them equal: two `c/2` operands on a `c`-point domain,
with `c` the shipped crossover. A product that barely fills its domain stays on Karatsuba until
its operands are about 0.8 of the next power of two.

**Unbalanced products are blocked.** A single domain sized for the whole product loses to
Karatsuba, which cuts the long operand into blocks of the short one's length and so pays `O(n)` in
the long length. The first unblocked version measured **0.85x** on Goldilocks at 513 x 32 769. The
transform now blocks the same way, choosing the power-of-two block domain that minimizes the cost
above. Nothing is costed while the product's degree, or the short operand's own square, is below
the crossover, so `from_zeros`'s `n x 2` fold and every small product run the code they ran
before.

##### Laptop development figures, old route against new

**Unpinned, Apple M4 Pro laptop, shared with other build jobs (load 5–13), so indicative only; they
are not a deciding measurement.** Old is `d1f863f2` (origin/main at the time), new is `6ac0337b`'s library source, both built
`--release` with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` from a
throwaway probe that calls only the public operators. Two interleaved rounds, minimum of 3–7
repetitions per round, minimum kept. `n` is the operand length: `mul` is `n x n`, `mul_unbal` is
`8n x n/8`, `divrem` divides length `2n` by length `n`, `powmod` is `a^(2^32-1) mod b` with `b` of
length `n`, and `compose` is `compose_mod` with all three of length `n`. Ratios are old time over
new.

| field | primitive | ratio by `n` |
|---|---|---|
| KoalaBear | `mul` | 2048: 1.00 · 4096: **4.19** · 16384: 8.69 · 2¹⁸: **29.3** |
| KoalaBear | `mul_unbal` | 8192: 1.00 · 16384: 4.74 · 2¹⁸: 16.0 |
| KoalaBear | `divrem` | 2048: 1.00 · 4096: 1.62 · 16384: 5.19 · 2¹⁸: **20.3** |
| KoalaBear | `powmod` | 2048: 1.02 · 4096: 1.84 · 16384: 5.70 |
| KoalaBear | `compose` | 2048: 1.00 · 4096: 1.83 · 8192: 3.33 |
| Goldilocks | `mul` | 256: 1.00 · 512: 1.29 · 4096: 3.94 · 2¹⁶: 13.4 |
| Goldilocks | `divrem` | 256: 1.00 · 512: 1.12 · 4096: 2.70 · 2¹⁶: 9.24 |
| Goldilocks | `powmod` | 256: 0.98 · 512: 1.13 · 4096: 3.03 |
| Goldilocks | `compose` | 256: 1.01 · 512: 1.16 · 2048: 2.10 |
| BN254 `Fr` | `mul` | 256: 0.97 · 512: 1.76 · 16384: 9.07 |
| BN254 `Fr` | `divrem` | 256: 0.98 · 512: 1.24 · 16384: 6.06 |
| BN254 `Fr` | `powmod` | 256: 0.99 · 512: 1.36 · 1024: 1.92 |
| BN254 `Fr` | `compose` | 256: 1.00 · 512: 1.35 |

The cells at the smallest `n` run identical code in both binaries, so 0.97–1.02 there is this
machine's spread. No cell above the crossover is slower.

The multi-modular rows were taken in the same way after the rebase onto #1229: old `d1f863f2`,
new `995a366e`. The in-field code path above is unchanged by that rebase.

| field | primitive | ratio by `n` |
|---|---|---|
| `2^64 - 59` | `mul` | 2048: 1.00 · 4096: 1.65 · 16384: 3.06 · 2¹⁶: **5.75** |
| `2^64 - 59` | `mul_unbal` | 8192: 1.00 · 16384: 1.79 · 2¹⁶: 3.09 |
| `2^64 - 59` | `divrem` | 2048: 0.97 · 4096: 1.23 · 16384: 2.19 · 2¹⁶: 4.04 |
| `2^64 - 59` | `powmod` | 4096: 1.31 · 8192: 1.81 |
| Mersenne-31 | `mul` | 16384: 1.00 · 32768: 1.86 · 2¹⁷: 3.65 |

##### What this does not establish

- **No pinned figure.** The deciding per-primitive measurement against FLINT and NTL
  (`tools/external/univariate-primitives-compare.sh`, #1206) and a solve-level caller (§4.3.4) are
  bench-host work.
- **The crossover is not re-tuned.** The cost model is anchored on the shipped
  `fft_multiplication_crossover`. On this laptop KoalaBear's transform is already 4.19x ahead at
  `n` = 4096, which suggests the real 4-byte crossing is lower here, as #244 predicts for a build
  without the vectorized schoolbook loop. The model errs toward Karatsuba, as the threshold does.
- **Newton division's crossover rule still assumes Karatsuba's exponent.** Above the transform's
  crossover it overstates Newton's cost. The constants sit far below that degree, so this only
  leaves long division in place at a few large unbalanced shapes, and none of the rows above.
- **The short operand is transformed once per block.** Reusing its transform, and the transform's
  own constant, are #1208's work.
- **Fields with neither a root nor a word residue** keep Karatsuba. These are the binary and
  extension fields, and any prime wider than a word.

### 4.2 Modular composition: absent

`Polynomial::compose` computes `f(g)` **unreduced**, as `sum a_i * g^i` with `g.pow(i)` recomputed
per term. Its output has degree `deg(f) * deg(g)`, so it cannot be used where `f(g) mod h` is
wanted, and its only caller is `shift` (composition with `x + k`). There is no Brent–Kung, no
baby-step/giant-step structure, and no modular composition of any kind. Brent–Kung would need
`sqrt(d)` modular powers of g held at once — `sqrt(d) * d * B` bytes, which at `d = 2^20` over
BN254 is 34 GB against the 0.4 GB a multiplication at that degree needs. The issue's note that
composition's memory profile is worse than multiplication's is borne out by that arithmetic.

### 4.3 Multipoint evaluation and interpolation: quadratic, no longer cubic

Two things exist and neither is quasi-linear:

- `fft::evaluate` / `fft::interpolate` are `O(n log n)` but only over a **geometric power-of-two
  domain** `1, w, w^2, ...`. They cannot evaluate at an arbitrary point set, which is what an
  evaluation–interpolation resultant needs.
- `lagrange_interpolate` handles arbitrary abscissae and is **quadratic**, measured at 1.86 – 2.12
  across the four fields. It was cubic at 2.97 when this section was first written; #162 stage 1
  changed that and §4.3.1 is the measurement.

**All three now exist — #162 stage 2, and §4.3.3 is the measurement.**
`src/poly/univariate/subproduct_tree.rs` builds `prod (x - x_i)` as a balanced binary tree, pushes
remainders down it for multipoint evaluation at an arbitrary point set, and accumulates the
transposed form upward for interpolation. `lagrange_interpolate` dispatches to it above a measured
crossover and `multipoint_evaluate` is the public entry point for the evaluation half.

The paragraph this replaces named "a subproduct tree plus fast division by Newton iteration" as the
pair, and the pairing was the load-bearing part: with long division the tree does not move the
exponent **at all**, because the levels sum to `n^2 * sum_k 2^-k`. #193 supplied the division and
§4.3.3 has the arithmetic. What it reaches is `O(M(n) log n)` with a Karatsuba `M`, measured at
**1.46 – 1.62**, rather than the `O(n log^2 n)` this paragraph predicted: "near 1" is unreachable
under #162's own `FiniteField` bound, so #559 amended that issue's exponent criterion to ask for
the multiplication exponent instead. §4.3.3's exponent-criterion section is the decision and the
reasoning; #606 holds the `KnownOrder` specialization it deferred.

#### 4.3.1 What #162 stage 1 changed, measured

The cubic form built each of the n Lagrange basis polynomials by multiplying up `n - 1` linear
factors against a product that grows to degree `n - 1` — `O(n^2)` apiece, `O(n^3)` for the n of
them. The quadratic form builds `M(x) = prod_i (x - x_i)` **once** and recovers each basis
polynomial as `M(x) / (x - x_j)` by synthetic division by the linear factor, which is `O(n)` each.
The denominator is `M'(x_j)`, taken as the equivalent product `prod_{k != j} (x_j - x_k)` so that
all n of them are in hand before the divisions and can go through `batch_invert` — one field
inversion rather than n, which is worth most over BN254, where the ratio of inversion to
multiplication is largest.

Same command, `budget=1.0`, the two binaries built from the same tree and interleaved:

| field | before | after | exp. before | exp. after | bytes before | bytes after |
|---|---|---|---|---|---|---|
| Mersenne-31 | 2.67 at 1 024 | 2.38 at 16 384 | 2.96 | 1.90 | 65 544 | 655 368 |
| KoalaBear | 2.54 at 1 024 | 2.39 at 16 384 | 2.89 | 2.00 | 65 544 | 655 368 |
| Goldilocks | 2.71 at 1 024 | 2.75 at 16 384 | 2.93 | 2.12 | 65 544 | 655 368 |
| BN254 `Fr` | 2.80 at 512 | 1.34 at 4 096 | 3.03 | 2.00 | 131 104 | 655 392 |

The exponent column is the last row's, `log2(t_i / t_{i-1})` at a doubling size, and the peak-bytes
columns are at each side's own largest n — a 16x larger n at `5 n B` against `8 n B`, so ten times
the bytes for sixteen times the degree. At **matched** n the memory falls: `8 n B` to `5 n B`,
§3.2.

The exponent is the figure that matters, not the speedup: a measured 2.97 moving to a measured
2.00 is what distinguishes this from a constant-factor win that would wash out at larger n. At
n = 1 024 over KoalaBear the speedup is **270x** (2.541 s to 0.0094 s) and it grows with n, which
is what an exponent that moved by one means.

Two things pin correctness. Duplicate abscissae were previously rejected only incidentally, by an
`assert_eq!(remainder, zero)` after dividing by the scalar denominator; the quadratic form divides
by the *product* of the differences and `batch_invert` leaves a zero alone, so the check is now an
explicit pass over the abscissae before any arithmetic, and two tests pin it. And the cubic form is
kept as `interpolate_reference`, `#[cfg(test)]`, which the new tests diff against over all four
fields and exhaustively over GF(7) — and which the subproduct tree of stage 2 can use the same way.

#### 4.3.2 At the point counts the resultant actually needs

`resultant-elimination-findings.md` §4.1 measures this function at 250 / 500 / 1 000 / 2 000 points over
KoalaBear and finds the four-round CICO row needs **13 123**. Those counts are not powers of two,
so they are measured directly:

```text
cargo run --release --example univariate_scaling -- koalabear points=250,500,1000,2000,4000,8192,13123
```

Over the `u32`-backed `KoalaBear` the resultant runs on, two interleaved passes, mean of the two:

| points | §4.1, as recorded | before, here | after | after / before |
|---:|---:|---:|---:|---:|
| 250 | 28.6 ms | 20.7 ms | 0.52 ms | 40x |
| 500 | 219.4 ms | 169.8 ms | 2.05 ms | 83x |
| 1 000 | 1 632 ms | 1 296 ms | 8.30 ms | 156x |
| 2 000 | 12 880 ms | 10 540 ms | 32.1 ms | 328x |
| 13 123 | ~1 hour, extrapolated | 2 978 s, extrapolated | **1.37 s, measured** | **2 170x** |

The `before` column is 20–30% under §4.1's, which was taken on the same workstation at a different
time; the per-doubling factor is the same 7.3x – 8.5x, so the shape agrees and only the constant
differs. The `after` column's per-doubling factor is **3.7x – 4.4x**, i.e. 4x, i.e. an exponent of
2.

The 13 123 row is the useful one, and on the new side it is **measured rather than extrapolated**:
1.37 s. Extrapolating the quadratic growth from 2 000 points predicts 1.38 s, so the extrapolation
and the measurement agree to 1%, which is the check that the curve really is the curve. Over BN254
`Fr` the same count takes **13.2 s** measured, against 48 140 s — 13.4 hours — extrapolated from
the cubic form.

So the hour §4.1 attributes to the interpolation in the four-round row is now **1.4 seconds**, and
its ranked fix-list reorders: the interpolation is no longer first.

#### 4.3.3 Stage 2: the subproduct tree, and the exponent it actually reaches

**Measured at `1154bf5b` plus the change itself.** Both arms of every table below are entry points
in one binary, so there is no before-side tree to name and nothing merged after `1154bf5b` can have
moved one arm relative to the other; `1154bf5b` is a merge commit on `main` and so stays resolvable
(#505). ISA floor `x86-64-v3 or better (AVX2)`, printed in the run's own header by
`examples/subproduct_crossover.rs`.

`src/poly/univariate/subproduct_tree.rs` builds `prod (x - x_i)` as a balanced binary tree and runs
two algorithms on it: multipoint evaluation by simultaneous remaindering down the tree, and
interpolation as the transposed form accumulated upward,
`T_parent = T_left * M_right + T_right * M_left`, with every denominator `M'(x_i)` coming from one
evaluation of the derivative.

##### Why this could not be written before #193

§4.3 said this machinery "is what would make this `O(n log^2 n)`" and named "a subproduct tree plus
fast division by Newton iteration" as the pair. The pairing was the load-bearing part, and the
reason is worth stating because the tree on its own is **worthless**:

```text
  evaluation cost  =  sum_k 2^k * D(n / 2^k)
```

With `D(d) = d^2` — long division, which is what §4.5 was until #193 — that sum is
`n^2 * sum_k 2^-k = O(n^2)`, and the top level alone is `(n/2)^2` twice. The tree bought a constant
factor of about two over `n` Horner passes and **did not move the exponent at all**. #193 made
`D(d) = O(M(d))`, so the sum telescopes to `O(M(n))`; each node's division is exactly the balanced
shape #193's crossover is read off, so the upper levels take the Newton route and the nodes near
the leaves fall back to long division without being told to.

##### The two arms, measured against each other

`examples/subproduct_crossover.rs`, fastest of up to 7 interleaved repetitions, arms checked equal
before the clock starts:

| field | quadratic at n = 8192 | tree at n = 8192 | | quadratic exp. | tree exp. |
|---|---:|---:|---:|---:|---:|
| Mersenne-31, `u32` | 0.5453 s | **0.0293 s** | **18.6x** | 1.989 | **1.460** |
| Mersenne-31, `u64` | 0.6378 s | **0.1192 s** | 5.35x | 1.989 | 1.596 |
| Goldilocks | 0.7732 s | **0.1092 s** | 7.08x | 2.043 | 1.612 |
| BN254 `Fr` | 5.2884 s | **0.9839 s** | 5.37x | 2.001 | 1.620 |

The exponents are least-squares fits over the top half of the sweep. **The tree's is the
multiplication exponent**, 1.46–1.62 against `log2(3) = 1.585`, which is what a `FiniteField` bound
can reach and is discussed below.

And multipoint evaluation, against the `n`-Horner loop it replaces — there is no second algorithm to
compare against, since `fft::evaluate`'s domain must be geometric, which is the whole gap this
stage fills:

| field | Horner exp. | tree exp. | tree first faster by >10% |
|---|---:|---:|---:|
| Mersenne-31, `u32` | 2.026 | 1.515 | n = 256 |
| Mersenne-31, `u64` | 2.012 | 1.626 | n = 1 024 |
| Goldilocks | 2.052 | 1.629 | n = 512 |
| BN254 `Fr` | 2.001 | 1.607 | n = 2 048 |

##### The crossover is nearly flat across widths, unlike every other one here

| element | field | `t` | first clear win | the shipped rule takes the tree from |
|---|---|---:|---:|---:|
| 4 bytes | Mersenne-31 in a `u32` | **64** | n = 128 | n = 128 |
| 8 bytes | Mersenne-31 in a `u64` | **128** | n = 256 | n = 256 |
| 8 bytes | Goldilocks | **128** | n = 256 | n = 256 |
| 32 bytes | BN254 `Fr` | **128** | n = 256 | n = 256 |

Each `t` is the largest swept `n` at which the tree does **not** win by more than 10%; inside 10%
the two cost the same to within this box's spread and the tiebreak is memory, where the quadratic
form's two flat arrays win decisively. The shipped rule lands on the first clear win on all four
fields, which is the check that the constant is the measurement rather than near it.

§4.1.1's base case falls **12x** across these widths and §4.5's Newton crossover falls **8x**. This
one barely moves: 64 at four bytes and 128 everywhere above. Both arms' cost is field
multiplications in roughly the same proportion, so widening the element scales the two sides
together. The 4-byte tier is kept because it genuinely differs, not for symmetry.

##### The `lagrange` row, re-measured

Same command as §4.3.1, `budget=1.0`, so these compose with that table:

| field | before #162 | after stage 1 | after stage 2 | exp. stage 1 | exp. stage 2 |
|---|---:|---:|---:|---:|---:|
| KoalaBear | 1 024 | 16 384 | **65 536** | 1.86 – 2.12 → 2 | **1.49 – 1.72 → 1.6** |
| BN254 `Fr` | 512 | 4 096 | **16 384** | 2.00 | **1.51 – 1.67 → 1.6** |

A further **4x** in reachable point count on both fields, and **64x / 32x** against the cubic form
this issue started from. Absolute cost at the largest size reached: KoalaBear 65 536 points in
2.80 s at 19 661 568 peak bytes; BN254 16 384 in 2.87 s at 15 467 760.

**`roots` did not move, and should not have.** It is still 8 192 on KoalaBear and 512 on BN254 —
the figures #193 left — because interpolation is not in it. §5's binding stage is unchanged by this
change, which is worth saying because the previous two stages both moved it.

**The crossover is visible in the memory column**, which is the cheapest confirmation that the
dispatch fires where it claims. The `lagrange` row's bytes-per-element over KoalaBear is 40.1 at
n = 128 and 237.5 at n = 256 — `5 n B` below the 8-byte tier's constant and `~30 n B` above it,
with the step exactly at the constant; over BN254 it is 160.2 then 722.8 at the same boundary.
Nothing in this change writes that column.

##### The exponent criterion, amended rather than left unmet (#559)

**The decision, in writing: #162's criterion now asks for an exponent near the multiplication
exponent and measurably below 2, and that is met.** #559 listed three ways out of the tension and
took the first — relax the criterion to what the specified bound can deliver. The criterion is
amended in place, on #162 as well as here, so the closed issue does not read as having shipped
with an acceptance criterion unmet. What follows is why that was the available choice.

The criterion as written asks for a `lagrange` exponent "near 1", and says an exponent that does
not move "is the signal that the implementation is not what it claims to be". The exponent moved,
from 2 to 1.6, which is the signal the criterion was really asking for. It is not near 1, and **it
cannot be under #162's own Scope**, which says:

> `KnownOrder` is not required: nothing here needs the field's order, so the bound should stay
> `FiniteField` as it is today.

Near 1 needs the transform; the transform needs a primitive `2^k`-th root of unity, hence
`KnownOrder` and an RNG, which is precisely why `fft::multiply` carries that bound and `Mul` does
not (§4.1). Under `FiniteField` the fastest product is Karatsuba and the best a tree can reach is
`O(M(n) log n)` with `M(d) = d^1.585`. Of the two requirements in tension, the bound is the one
that was specified, implemented and tested, so the criterion is what gives way. The measured
1.46 – 1.62 against `log2(3) = 1.585` is the amended criterion met *exactly* rather than
approximately: the exponent is the multiplication exponent because the algorithm is
multiplication-bound, which is a stronger statement about the implementation than "below 2" is.

**What the other two options were, and why neither was taken.** Recording near-1 as out of reach
and leaving the criterion standing is the paragraph above — it is the reason, not a decision, and
on its own it leaves #162 reading as unmet, which is the thing this was opened to fix. A
`KnownOrder` specialization beside the `FiniteField` path — the same tree, with the node products
and the remainders going through `fft::multiply` and a transform-based division above a measured
crossover — is the only option that would move a figure, and it is **deferred to #606 rather than
rejected**, because what it is worth is not known:

* A transform-based subproduct tree is `O(n log^2 n)`, not `O(n log n)` — the second log is the
  tree's own levels — so against the measured `n^1.6` the asymptotic gap is `n^0.6 / log2(n)^2`
  before any constants: about **1.7x at `n = 2^14`** and about **10x at `n = 2^20`**. The upper
  end of that span is already past where the route stops for a reason this stage cannot fix —
  §5.1 has root finding binding at comparable degrees, and stage 2 did not move it. #559's own
  estimate of ~40x at `n = 16 384`
  compares `n^1.6` against `n log n`, which is one multiplication rather than the tree, and so
  overstates it by a factor of `log n`.
* The constants run the other way. Karatsuba needs no root of unity, no twiddle tables and no
  rounding up to a power-of-two domain, and §4.1's transform crossover is already degree ~460 to
  ~12 000 depending on width — so the tree's own crossover may sit above every degree §5 says is
  reachable.
* It needs the dispatch question #185 answered for *division* the way #231 answered it for
  multiplication, and §4.5's crossover is asymmetric in a way §4.1's is not, so that answer is not
  a copy of this one.
* **The `FiniteField` path stays whatever #606 concludes.** Mersenne-31 has two-adicity 1 (§1.1),
  so a power-of-two transform is ruled out there at every degree above two and Karatsuba is the
  only route that field has.

##### #560: `from_zeros` gets the tree, and its stated justification was wrong

**Measured at `bccad1fc` plus the change itself**, same protocol and instrument as above.

`DensePolynomial::from_zeros` folded the linear factors in one at a time, and that fold is `O(n^2)`
**however good the multiplication gets**: it multiplies a growing product by a *two-coefficient*
operand, which is below every `karatsuba_base_case` tier, so every step is the schoolbook loop
whatever the product has grown to. #231's measured 2.83x on it came from `schoolbook_into`'s loop
order, not from the recursion. The tree's root is the same product at `O(M(n))`.

`examples/subproduct_crossover.rs` grew a third arm for it, because the work is not interpolation's
— this builds the tree and stops:

| field | fold exponent | tree exponent | n = 4096 | first clear win |
|---|---:|---:|---:|---:|
| Mersenne-31 in a `u32` | 1.872 | **1.295** | **5.63x** | n = 512 |
| Mersenne-31 in a `u64` | 1.971 | **1.464** | **10.37x** | n = 64 |
| Goldilocks | 1.977 | **1.481** | **9.55x** | n = 64 |
| BN254 `Fr` | 1.993 | **1.581** | **12.54x** | n = 4 |

**Three tiers, and a single constant would have been a regression.** Interpolation's crossover is
nearly flat across widths (64/128); this one moves by **32x** — 256 / 32 / 8. The first version of
#560 used 32 everywhere, which over a 4-byte element puts the tree in charge from 33 where the fold
is still 1.6x faster at 64 and 1.25x at 128. The sweep starts at `n = 2` for this arm alone, because
over a 32-byte element the tree already wins at 16, which is the other arms' floor.

**The issue's stated justification does not hold, and the measurement is what found it.** #560 says
`roots`, `fglm` and the graeffe path all call `from_zeros`, putting it "on the critical path of the
stage that binds". They do not. Every occurrence in `src/` outside the definition is a doc comment,
a re-export, or inside a `#[cfg(test)] mod tests` — `from_zeros` has **no library caller at all**,
and its only non-test user in the repository is `examples/graeffe_root.rs`. So:

- `roots` is **not** re-measured, because it cannot have changed. That is #560's last acceptance
  criterion and it is void rather than skipped.
- The change is a public-API improvement, not a stage improvement. There is no stage figure to
  report and this section does not imply one.
- It is still worth having: the API is public, the fold was asymptotically wrong, the per-width
  tiers mean no size regresses, and the tree it needs was already here.

##### What this does not establish

* **The answer.** The tree agrees with the quadratic form exhaustively over GF(7) for every
  abscissa subset of size at most three, at every n to 64 over Mersenne-31 and to 40 over BN254,
  and the dispatcher agrees with both either side of its crossover at degrees derived from the
  constant.
* **That `from_zeros` got faster.** It did not: it is still the quadratic fold, left that way
  deliberately so it stays an independent oracle for the tree's own root. **#560** is the issue to
  change it.
* **Anything about #82.** The degrees D1's evaluation–interpolation resultant wants are §5's
  subject and this measures the stage, not the route. §5.1 is where the 1.6 is carried over to that
  route, and it is carried as an exponent rather than as a re-extrapolated table.
* **`O(n log^2 n)`.** §4.3 predicted that figure for this machinery. What it reaches is
  `O(M(n) log n)` with a Karatsuba `M`, which is not the same thing, and the measured 1.6 is the
  honest version of that prediction. #606 is where `O(n log^2 n)` would be reached, if the
  measurement it asks for says the crossover is inside the reachable range.

#### 4.3.4 Transform-tree estimate gate (#606)

**Source audit at `778e1dc9`; no new timings.** Historical figures below retain
this document's publication bound `29ce42b4`…`b9c104be` for §4.1.2 and
`1154bf5b` plus the measured change for §4.3.3. They are evidence about their
original artifacts, not current-default timings. The reproducible
[geometry/sensitivity table](../../research/transform-tree-gate/table.md) and
[analysis commands](../../research/transform-tree-gate/README.md) supply the
estimate-first deliverable. **Decision: defer production specialization;
retain #606 for dispatch design and a bounded arithmetic experiment** — that experiment is §4.3.5,
which found the gain inside the reachable range. The
estimate does not establish an above-reach crossover or justify rejecting NTT.

At the actual four-round reference count `n = 13,123`, the raw asymptotic
ratio `n^(e-1)/log2(n)^2` is **1.370** for `e = log2(3)`, or **1.580** for
`e = 1.6`. At `2^20` it is **8.313 / 10.240** respectively. These are ratios
of normalized growth functions, not speedup ceilings: their relative constants remain
unmeasured without calibration at common sizes. Writing
`T_K = C_K n^e` and `T_N = C_N n log2(n)^2`, the model ratio is that raw ratio
divided by `C_N/C_K`. At 13,123 points it is 0.790 if that unknown constant
ratio is 2, or 0.395 if it is 4; at `2^20`, 5.120 or 2.560. These deliberately
hypothetical constants demonstrate why the exponents alone cannot decide.

The existing width-specific evidence is stronger than asymptotics, but still
only prices some arithmetic kernels:

| field / representation | historical evidence in §4.1.2 | consequence for the gate |
|---|---|---|
| Mersenne31, 4 B | radix-two limit 2; no large transform | no transform-tree arm; retain generic Karatsuba/Newton |
| KoalaBear, 4 B | dense/NTT 0.83 at operand length 1024; 1.19 at 2048; 2.14 at 8192 | multiplication opportunity occurs within reachable sizes; whole-tree/division crossover unknown |
| Goldilocks, 8 B | dense/NTT 0.89 at length 128; 1.32 at 256 | upper levels are candidates, not a measured interpolation gain |
| BN254 Fr, 32 B | dense/NTT 0.85 at length 128; 1.27 at 256 | same candidate status; wider elements price memory separately |

KoalaBear's table does not calibrate every 4-byte field, nor does Goldilocks
calibrate an 8-byte KoalaBear representation. §4.3.3's measured interpolation
controls are Mersenne31 (4/8 B), Goldilocks (8 B) and BN254 (32 B); its separate
reach sweep uses KoalaBear in its historical representation. Mixing those
rows into a synthetic current width-specific runtime would be invalid.

**Tree geometry changes the multiplication question.** A root build over
`2^14` points multiplies degree-8192 monic children: its coefficient length is
16,385 and its NTT domain is **32,768**. A top combine product has degree at
most 16,383 and fits **16,384**. At 13,123 points both fit 16,384, with odd
subtrees carried unchanged; padding the point count first would incorrectly
charge the power-of-two build penalty. At `2^20`, build/combine domains are
`2^21 / 2^20`, within the listed NTT-friendly fields' root limits. One build
domain array costs 8/16/64 MiB at widths 4/8/32 B, before other arrays, tree
storage and scratch. These are algebraic byte estimates, not allocation/RSS
measurements.

Applying the existing product-degree thresholds (4096 for 4 B; 512 for 8/32 B)
at 13,123 points makes **6 build / 6 combine calls** eligible for KoalaBear,
and **50 / 50** for Goldilocks or BN254, out of 13,122 / 26,244 calls.
Mersenne31 has none. Few calls does not mean little work: these are the large
upper-level products. The counts assume maximal dense degrees; ordinate
cancellation can shorten combine products. They exclude derivative,
batch inversion and all Newton/remainder arithmetic, so they cannot be used
as a complete interpolation cost fraction or an Amdahl input.

**Division is the missing price, not just another multiplication threshold.**
The derivative evaluation descends through moduli of varying degrees. Its
quotient precision is `k = len(f)-len(g)+1`; Newton truncates products to that
precision, then recovers the remainder with a differently shaped `q*g`.
`invert_mod_xk` and `multiply_truncated` currently use Karatsuba. Root-level
multiplication wins do not establish that full padded convolution beats these
truncated products. A transform pilot must include both node products and
remainders, and calibrate on actual `(k,m)` shapes including irregular 13,123
points. The existing §4.5 Newton crossover cannot select that new arm unchanged.

**The public signature constraint needs an explicit design.**
`multipoint_evaluate<F: FiniteField>` and `lagrange_interpolate<F: FiniteField>`
provide neither `KnownOrder` nor caller randomness; `fft::multiply` requires
both `KnownOrder` and `RngCore + CryptoRng`. All built-in fields implementing
`KnownOrder` does not add that bound inside generic functions. Stable Rust
cannot provide overlapping blanket arithmetic implementations specialized on
that extra trait. Consequently this is not a one-line dispatch replacement.
An additive default capability hook on `FiniteField` could preserve existing
user implementations and function signatures, but requires a public trait
change, concrete field overrides, and a root/domain/randomness policy. It
must be reviewed rather than silently coupling `FiniteField` to `KnownOrder`.
An internal `KnownOrder` research strategy can test the economics first, but
would not itself satisfy the requested unchanged public dispatch contract.

The next experiment, if the dispatch design is accepted, should retain both
arithmetic strategies in one opt-in instrument, check exact outputs, and
measure build, derivative evaluation/remainders, combination and complete
interpolation at 13,123 and neighboring padded sizes per representation.
Use the existing subproduct/division instruments and serialized bounded
protocol; do not launch an unbounded `2^20` campaign from the growth model.
Include a real resultant caller and root-recovery costs where relevant before
claiming a solve improvement. Historical §5.1 roots and resultant stage shares
cannot establish a current whole-route ceiling: later arithmetic changed them.
#732's existing caller audit remains separate from this unimplemented tree arm.

#### 4.3.5 The transform tree, measured (#606)

**Measured at `2ec9d3af` plus this change** (branch commit `646fe1d8` before rebasing onto #782 / #786), `examples/transform_tree_ab.rs`, both arms in one binary,
`taskset -c 7`, serialized through `tools/benchlock.sh` (two runs, 270 s and 410 s, start load
13.7 and 2.8), ISA floor `x86-64-v3 or better (AVX2)` printed by the run. Every arm is checked
equal to `subproduct_interpolate_unstable` before its clock starts; each figure is the fastest of
5 interleaved repetitions with rotating arm order (3 at `n = 65 536` over Goldilocks and BN254).

**Verdict: §4.3.4's estimate was too pessimistic. The crossover is inside the reachable range on
every NTT-friendly width, and at #82's 13 123 points the transform tree is 1.36x – 2.94x faster
than the Karatsuba tree.** The specialization is justified on arithmetic. What is *not* settled is
how `FiniteField`-bounded `lagrange_interpolate` reaches it (§4.3.4's capability design), which
this change does not attempt and which is filed as #783.

##### The instrument

`src/poly/univariate/transform_tree.rs` is the same tree as `subproduct_tree.rs` (same pairing,
same carried odd node, same transposed combine, same `M'` denominators) over a
`TransformKernel` that sends a product of degree at least `t` through a radix-two transform and
everything else to the shipped `multiply_karatsuba`, with the remainder route chosen by #193's
unchanged `newton_is_cheaper`. A kernel with `t = usize::MAX` takes no transform at all and is the
**control**; the ratios below are against it, not against `shipped`, so the data-layout difference
between the two tree implementations cannot be read as an arithmetic gain. `shipped` is reported
alongside to show that difference is nil: control/shipped is 0.92 – 1.05 in every row, the extremes at the smallest and noisiest sizes.

The transform arm takes the savings a specialization would take, and kernel construction (one
two-adic root, every twiddle table) is inside its timing — at most 5.6 ms, at BN254 `n = 65 536`:

- one twiddle table per power-of-two size, sliced from a single root's powers;
- a monic product of degree exactly `2^j` formed cyclically on `2^j` points and unwrapped (the
  root build at `n = 2^14` fits 16 384 points, not 32 768 — §4.3.4's padding penalty removed);
- each Newton remainder recovered as `f - qg mod (x^m - 1)` with `m >= deg g`, on half the points
  the full `qg` would need, and the combine's two products sharing one inverse transform.

It does **not** take the transposed / middle-product evaluation (Bostan–Lecerf–Schost) or keep
node transforms between build and combine; both would widen the gap, neither is measured.

##### Whole interpolation, control against the fastest threshold

| field | element | `n` = 4096 | 8192 | **13 123** | 16 384 | 65 536 |
|---|---:|---:|---:|---:|---:|---:|
| KoalaBear | 4 B | 1.05x | 1.22x | **1.36x** | 1.43x | 2.22x |
| Goldilocks | 8 B | 2.04x | 2.66x | **2.94x** | 3.39x | 5.69x |
| BN254 `Fr` | 32 B | 1.94x | 2.62x | **2.80x** | 3.05x | 5.38x |

KoalaBear's row is from the second run (thresholds 1024 – 8192); the first run's best at its
then-largest threshold 2048 agreed to within 3% (1.07 / 1.23 / 1.40 / 1.49). Absolute seconds at
13 123 points, control → transform: KoalaBear 0.0539 → 0.0395, Goldilocks 0.2393 → 0.0813,
BN254 2.2016 → 0.7866. At 65 536: KoalaBear 0.6245 → 0.2810, Goldilocks 2.7055 → 0.4755,
BN254 24.80 → 4.61.

**The ratio grows with `n` as the exponent gap says it must**, and faster than §4.3.4's model:
its raw `n^0.6 / log2(n)^2` is 1.58 at 13 123, and the measured 2.8x – 2.9x on the wide fields
means `C_N / C_K` is below one there, not the 2 – 4 that table hypothesised. Karatsuba's
constant over a 64- or 256-bit Montgomery multiply is the expensive one.

**Where the transform first wins by more than 10%:** `n = 8192` over KoalaBear (1.07x at 4096),
`n = 512` over Goldilocks (1.15x) and over BN254 (1.16x). Below those it ties the control, never
loses by more than 4% at the measured threshold.

##### The threshold, per width

| element | field | swept `t` (product degree) | fastest | spread across the sweep at 13 123 |
|---|---|---|---:|---|
| 4 B | KoalaBear | 32 … 8192 | **2048** at every `n` from 8192 | 1024 / 4096 within 5%; 32 is 15% slower |
| 8 B | Goldilocks | 32 … 2048 | **128** | flat 32 – 256 (±3%); 2048 is 37% slower |
| 32 B | BN254 `Fr` | 32 … 2048 | **128** | flat 32 – 256 (within 5%); 2048 is 29% slower |

**#782 does not touch these rows.** It moved `PrimeFieldElement64` to plain residues for primes
below `2^32`, after `2ec9d3af`; none of the three measured fields is such a type (KoalaBear is
`PrimeFieldElement32`, Goldilocks's prime exceeds `2^32`, BN254 `Fr` has its own type). An 8-byte
field below `2^32` — Mersenne-31 or KoalaBear in a `u64` — would take the 8-byte tier's 128
unmeasured, and #782 changed its multiplication under both arms; re-sweep it before relying on
that threshold there.

Compiled in as `transform_tree_threshold`. The 4-byte figure is **half** #185's standalone
4096 and the wider ones a quarter of its 512: the tree reuses one table and the cyclic savings,
where `fft::multiply` samples a root and builds and inverts a domain per call. Like §4.1.2's, the
4-byte figure depends on the Karatsuba loop being vectorized (`vpmuludq` count 153 in this binary).

##### Where the time goes

| field, `n` | arm | build | `M'` down the tree | combine |
|---|---|---:|---:|---:|
| KoalaBear, 13 123 | control / `t = 2048` | 0.0049 / 0.0036 | 0.0371 / 0.0279 | 0.0098 / 0.0066 |
| Goldilocks, 13 123 | control / `t = 128` | 0.0239 / 0.0072 | 0.1820 / 0.0667 | 0.0470 / 0.0123 |
| BN254, 13 123 | control / `t = 32` | 0.1993 / 0.0625 | 1.5484 / 0.6016 | 0.3897 / 0.1026 |

The derivative's descent is 72% of the control on all three fields and 73% – 78% of the transform arm, and it
gains least (1.33x – 2.73x) because Newton's truncated products waste half of each padded
transform. That is the stage the unmeasured middle-product evaluation would target.

##### Decision

- **Adopt the arithmetic**, as a research arm with both paths reachable for differential testing:
  agreement with the shipped tree is tested over KoalaBear, Goldilocks and BN254 at thresholds 0,
  1, 4, 16, 63, 64, 100 and `usize::MAX`, across odd and power-of-two `n`, and either side of
  each tier's measured threshold.
- **The `FiniteField` path is kept** and remains the only path `lagrange_interpolate` and
  `multipoint_evaluate` take. Mersenne-31 has no domain (the kernel refuses it, tested).
  *Superseded by #783 (§4.3.6): both now dispatch to the transform tree where the field serves a
  root.*
- **Production dispatch is #783**, not this change: it needs §4.3.4's capability hook from
  `FiniteField` to a root of unity and a randomness policy, which is a public-trait change in
  `src/fields` and a design decision, not a measurement. *Done in §4.3.6.*
- **Nothing here moves §5's binding stage.** Interpolation is not root finding; a solve-level
  claim needs #82's real resultant caller, which §4.3.4 already required.

#### 4.3.6 Production dispatch, and the `lagrange` row through it (#783)

**Measured at `e7bef01c` (new) against `810b29c3` (old)**, the commit #783 branched from, both
built from one source tree's two states with `examples/univariate_scaling.rs` (`points=`, which
times `lagrange_interpolate` itself — the public entry, not an instrument arm), release profile,
`x86-64-v3`, private target directories. `taskset -c 7`, serialized through `tools/benchlock.sh`
(82 s, load 2.90 at START and 3.30 at END), five interleaved repetitions with the arm order
alternating; each figure is the fastest of the five. Every run spot-checks four interpolation
constraints.

##### The capability, decided

§4.3.4 left two shapes open: a defaulted hook on `FiniteField`, or a cached deterministic root per
field. #783 takes **both halves of the second inside the first**:

- `FiniteField::transform_root_of_unity(log_n: u32) -> Option<Self>`, **defaulting to `None`**.
  Additive: no existing implementation has to change, and one that does not override it keeps
  the Karatsuba tree exactly as before. The `KnownOrder` two-adic API (`two_adicity`,
  `try_two_adic_root_of_unity`) is reused for the arithmetic, not duplicated: the prime families'
  overrides call `two_adic::deterministic_two_adic_root`, which is the existing construction
  (`z^m` for a non-square `z`, squared down) with the rng draw replaced by a walk over
  `KnownOrder::element_at` from index 2.
- **No randomness, and no cache.** The first non-square over a prime field is a small integer, so
  the root costs a handful of exponentiations — well under the kernel's twiddle-table
  construction, which §4.3.5 already timed inside the transform arm at most 5.6 ms. A per-type
  cache would need a generic static, which Rust does not have; it is not worth a `TypeId` map.
  The same root on every call also keeps the dispatch reproducible.
- **Overridden** by `PrimeFieldElement32`, `PrimeFieldElement64`, `PrimeFieldElement128` and
  `PrimeFieldElement256`, up to each field's two-adicity. **Not overridden** by the binary fields
  (two-adicity 0) or the extension fields, whose non-squares need not lie at small indices; both
  keep the default and the Karatsuba tree.
- Dispatch is `TransformKernel::dispatched(max_len)`: `None` if `transform_tree_threshold` (§4.3.5's
  2048 / 128 / 128) is at least `max_len`, or if the hook has no root for the
  `next_power_of_two(max_len)` domain. `lagrange_interpolate` asks with `n + 1` above
  `tree_crossover`; `multipoint_evaluate` with `n + 1`, or `2 len(f)` when `f` outgrows the
  root, since the top Newton remainder's products reach that length. **Mersenne-31 keeps the
  Karatsuba path**: its hook has no root past order two (tested, and the row below is 1.00x).

Tested: the hook returns roots of exact order up to and only up to the two-adicity over every
prime family; the public entry points reach the transform tree above threshold over Goldilocks
and BN254 and not below the crossover, not over KoalaBear below 2048, not over Mersenne-31; their
outputs equal the Karatsuba tree (interpolation) and Horner (evaluation, including `deg f >= n`).

##### The `lagrange` row, old against new

| field | element | `n` = 4096 | 8192 | **13 123** | 16 384 | 65 536 |
|---|---:|---:|---:|---:|---:|---:|
| Mersenne-31 (control) | 8 B | | | 1.00x | | |
| KoalaBear | 4 B | 1.13x | 1.25x | **1.37x** | 1.46x | 2.17x |
| KoalaBear in a `u64` | 8 B | 1.66x | 2.03x | **2.33x** | 2.59x | 4.29x |
| Goldilocks | 8 B | 1.99x | 2.55x | **2.90x** | 3.30x | 5.51x |
| BN254 `Fr` | 32 B | 1.99x | 2.53x | **2.80x** | 3.21x | — |

Absolute seconds at 13 123 points, old → new: KoalaBear 0.0533 → 0.0388, KoalaBear in a `u64`
0.1284 → 0.0552, Goldilocks 0.2244 → 0.0775, BN254 2.0484 → 0.7317, Mersenne-31 0.1136 →
0.1137. At 65 536: KoalaBear 0.6029 → 0.2777, Goldilocks 2.6691 → 0.4843. BN254 at 65 536 was
not run (about 25 s per old-arm repetition).

**These reproduce §4.3.5's instrument figures through the public entry** — 1.36x / 2.94x / 2.80x
there against 1.37x / 2.90x / 2.80x here at 13 123 — so the dispatch adds no measurable cost (root
construction included) and the instrument's control was a faithful stand-in for the shipped tree.

**KoalaBear in a `u64` takes the 8-byte threshold, 128, which was not swept for it** (§4.3.5 flagged
this). It wins 1.66x – 4.29x at that threshold; whether a larger one would win more is unmeasured.

##### What this does not establish

**No solve-level figure.** #82's resultant caller (`interpolation_route`, `docs/guide/solving-systems.md`)
was not re-measured here, so nothing in this section moves §5 or any whole-route ceiling; the
interpolation stage's share of that route, and so what 2.8x on it is worth there, is the caller
measurement §4.3.4 already required. `multipoint_evaluate` was not timed separately; it shares
the tree and the kernel, and its correctness is tested, not its speed.

### 4.4 Root finding: quadratic, and it is the binding stage

`roots` computes `gcd(f, x^q - x)` with `pow_mod_limbs(&x, F::order_limbs(), f)`, then splits with
`separate_equal_degree`. The cost is `O(log q)` polynomial multiplications and divisions at the
working degree, so with both of those quadratic the whole stage is quadratic — measured at 1.93 on
KoalaBear and 1.97 on BN254 — with a `log q` factor that is 31 for KoalaBear and 254 for BN254.

That factor is visible at matched degree: at d = 256 BN254 takes **1.043 s** against KoalaBear's
**0.0081 s**, a 129x ratio. Two measured quantities predict most of it — the exponent is 254 bits
against 31, so 8.2x the squarings, and a multiplication at that degree costs 11.1x more (the `mul`
stage at the same size) — which together give 91x. The measurement is 1.4x above that, and the
residue is inversions again: the equal-degree splitter and the gcd both invert, and inversion is
relatively dearer over the wide field than multiplication is.

### 4.5 Fast division and half-GCD

**Closed by #193.** `div_with_remainder` dispatches between long division and Newton inversion of
the reversed divisor on a measured crossover, and the `div` row of §3 is superseded: its exponent
is **1.52 – 1.61** over KoalaBear and **1.57 – 1.62** over BN254 `Fr`, against the
1.63 – 2.12 → 2 recorded there. The reach at one second doubles over KoalaBear and **quadruples**
over BN254, and `roots`'s doubles on both — which is the point of the issue rather than a side
effect. §4.4 is `O(log q)` multiplications **and divisions** at the working degree, so halving the
division exponent moves the binding stage directly, and it did.

| route | cost | with the `M` available at the operator | measured exponent |
|---|---|---|---|
| long division | `d^2` | `d^2` | 1.95 – 2.03 |
| Newton inversion of `rev(g)` | `O(M(d))` | `O(d^1.585)` | **1.56 – 1.61** |
| classical Euclid | `O(d^2)` | `O(d^2)` | not separately measured |
| half-GCD (#194) | `O(M(d) log d)` | `O(d^1.585 log d)` | [crossover sweep](#194-half-gcd-crosses-over-once-it-stops-redoing-its-own-work) |

The exponent column is `examples/division_crossover.rs`'s fitted slope over the top half of its
balanced sweep, which is the figure that compares the two routes at the same sizes; §3's per-row
figures are `examples/univariate_scaling.rs`'s and are the ones quoted above. They agree.

#### The gate opened two months before anything noticed

The row above is the same arithmetic the superseded version of this section carried; what changed
is the third column. `M(d)` at the operator is **not** schoolbook any more. #231 put the
schoolbook-or-Karatsuba dispatcher on `DensePolynomial`'s `Mul`
(`src/poly/univariate/dense_polynomial_arithmetic.rs` is one call to `multiply_dense`), which is
precisely the condition #126 and #193 named:

> So the gate is a crossover, not a date, and it is #185's — specifically its open
> `DensePolynomial::Mul` dispatch question rather than its recommended first step.

#193 listed three facts as "verified at the time of #192, not assumed". All three are now false:
`Mul` is not the schoolbook double loop, `multiply_karatsuba` has callers outside its own tests,
and the dispatch that does not exist does. The issue nevertheless carried a `blocked` label
pointing at an issue that had closed, and a label cannot expire — which is the same failure mode
the claim tooling's §4 lease exists to prevent, one level up. **A dependency recorded as a label is
a dependency nobody re-checks.** The arithmetic in this section was correct and current the whole
time; what was stale was the one sentence saying it had not happened yet.

#### The algorithm, and why its crossover is asymmetric

Reversing `f = qg + r` through `x -> 1/x` and multiplying by `x^deg f` gives
`rev(f) = rev(q) * rev(g) + x^k * rev(r)` with `k = deg f - deg g + 1`, so
`rev(q) = rev(f) * rev(g)^-1 mod x^k` and the remainder term is annihilated by the truncation
rather than computed. `rev(g)`'s constant term is `g`'s leading coefficient — non-zero for every
non-zero `g`, and the same quantity long division inverts — so the power series inverse always
exists. The inverse is Newton's `h <- h * (2 - g*h) mod x^(2^i)`, doubling precision per step.

The dispatch rule is **not** a threshold on the divisor's degree, and the measurement is what
established that. Writing `k` for the quotient length and `m` for the divisor length:

```text
  long division   k * m
  Newton          C * M(k)  +  (m/k) * M(k)
```

`k` is the precision, and the iteration's second product multiplies two series that are both as
long as the precision — so Newton pays `M(k)` however long the divisor is. Only the `r = f - q*g`
recovery sees `m`, and it sees it as the *long* operand of an asymmetric product. Dividing through
by `k * m`, the recovery term is `k^(e-1)/k < 1` for every `k` past the Karatsuba base case: the
recovery never blocks the route, only the inversion does, and Newton wins when
`m > C * k^(e-1)` with `e = log2 3`.

That asymmetry is measurable in both directions, and a first implementation of this issue got it
wrong in one of them. A symmetric `min(k, m)` rule sends a **short quotient against a long
divisor** to long division, where Newton is 2.2x to 7.8x faster:

| `k` | `m` | field | long division | Newton | speedup |
|---:|---:|---|---:|---:|---:|
| 1024 | 4096 | Mersenne-31, 4-byte | 1.445 ms | 0.642 ms | **2.25x** |
| 1024 | 65536 | Mersenne-31, 4-byte | 23.18 ms | 6.46 ms | **3.59x** |
| 1024 | 65536 | BN254 `Fr` | 1.634 s | 0.209 s | **7.82x** |
| 4096 | 1024 | Mersenne-31, 4-byte | 1.480 ms | 2.403 ms | 0.62x |
| 65536 | 1024 | Mersenne-31, 4-byte | 23.97 ms | 148.2 ms | **0.16x** |

The last row is the one a `deg(g) >= t` gate would have taken, at six times the cost. The
derivation, including the floor on `k` that is **not** implied by the inequality and is #527's
subject, is in the module comment of `src/poly/univariate/div_with_remainder.rs`.

#### The measured crossover, per element width

Fixing `C = t^(2-e)` makes the balanced case `k = m = d` cross exactly at `d = t`, which leaves one
constant per width — the same three-tier shape as §4.1.1's base case, and the same direction: the
crossover falls 8x across the widths this crate uses, against the base case's 12x.

| element | field measured | `t` | first clear win | speedup there |
|---|---|---:|---:|---:|
| 4 bytes | Mersenne-31 in a `u32` | **1024** | `d = 2048` | 1.31x |
| 8 bytes | Mersenne-31 in a `u64` | **256** | `d = 512` | 1.23x |
| 8 bytes | Goldilocks | **256** | `d = 512` | 1.09x |
| 32 bytes | BN254 `Fr` | **128** | `d = 256` | 1.17x |

Each `t` is the largest swept length at which Newton does **not** win by more than 10%, rather than
the largest at which it loses. Inside 10% the two routes cost the same to within this
workstation's run-to-run variation, and the tiebreak is then memory: long division peaks at `6 n B`
and Newton at `10 n B`. The two 8-byte fields disagreed — 1.23x against 1.09x at `d = 512` — and
256 is the tier that costs neither, winning clearly on one and tying on the other, where 512 would
have forgone the 1.23x.

**The crossover is visible in §3.2's memory column**, which is the cheapest confirmation that the
dispatch fires where it says. The `div` row's bytes-per-element over KoalaBear is 47.9 at `n = 256`
and 79.4 at `n = 512` — `6 n B` below the 8-byte tier's crossover and `10 n B` above it, with the
step exactly at the constant.

#### `Div` does not pay for the remainder

`/` routes through a separate `quotient` entry point rather than projecting `div_with_remainder`,
and the asymmetry above is why. Long division forms the remainder *in* its working array, so
dropping it saves nothing; Newton recovers `r = f - q*g` with a full multiplication, which is about
a third of the route's cost at the balanced shape. `%` cannot have the same treatment, and `gcd`'s
Euclidean loop wants the remainder anyway.

#### What is left

- **#527**, the floor on the precision. The rule carries `k > t` as well as the inequality, and
  that floor is the one part of it no measurement here covers. The model puts the true floor near
  `t/68`, which would widen the Newton band by nearly two decades in `k` — in exactly the regime
  where it measured fastest.

#### #194: experimental half-GCD

The recursive route builds a unimodular transition matrix from truncated Euclidean remainder
sequences. Differential tests check the resulting monic GCD against classical Euclid, and
transition tests check where the matrix lands in the remainder sequence.

The degree-64 base case belongs to the experimental algorithm. The public `gcd` used
classical Euclid at every degree — **superseded**: see
[the lifted reduction](#194-half-gcd-crosses-over-once-it-stops-redoing-its-own-work). On the pinned sweep, every input pair that entered the
half-GCD path was slower through degree 4096.

```sh
cargo build --release --example gcd_crossover
tools/benchlock.sh gcd-crossover taskset -c 10 target/release/examples/gcd_crossover
```

The optional argument selects `koalabear`, `goldilocks`, or `bn254`. The example verifies
that both routes return one for the seeded degree-`d` and degree-`d - 1` inputs before
timing them. It alternates the arm order and reports each arm's minimum over up to five
repetitions per pair.

| Degree | KoalaBear | Goldilocks | BN254 Fr |
|-------:|----------:|-----------:|---------:|
| 96 | 0.456 | 0.437 | 0.540 |
| 256 | 0.352 | 0.391 | 0.450 |
| 1024 | 0.370 | 0.451 | 0.498 |
| 4096 | 0.492 | 0.712 | 0.792 |

Entries are classical time divided by half-GCD time. At degrees 32 through 65 the
experimental route used its classical tail, and the timings agreed within 1%.
The two routes drew closer at the largest degrees measured.

The run used Rust 1.99.1 and the release profile on logical CPU 10 of an AMD Ryzen
Threadripper PRO 5995WX, with the repository's x86-64-v3 flags. The benchmark lock
recorded one-minute load of 7.55 at the start and 3.77 at the end.

For the caller comparison, run `gcd_crossover callers` on the same core with binaries
built from `abba625c` (classical `gcd`) and `cbc0fa5b` (the draft's degree-64 dispatch).
Use the example source from `abba625c` for both builds. Each polynomial contains
`d - 2` distinct linear factors and one irreducible quadratic. The example checks the
returned roots and factors and seeds each stage independently. Five paired repetitions
alternated binary order under the same benchmark lock.

| Field | Degree | `roots` | `factorize` |
|:------|-------:|--------:|------------:|
| KoalaBear | 64 | 1.008 | 0.993 |
| KoalaBear | 256 | 0.964 | 0.961 |
| KoalaBear | 1024 | 0.952 | 0.956 |
| BN254 Fr | 64 | 0.998 | 0.997 |
| BN254 Fr | 256 | 0.997 | 0.994 |

Entries are the minimum classical time divided by the minimum draft-dispatch time.
Degree 64 uses classical Euclid in both builds and serves as a control. The measured
KoalaBear callers took about 4–5% longer with the draft dispatch above the control.
BN254 Fr was within 1% at both tested degrees.

#### #194: the base case's Euclidean step, in place

**Measured at `7e7de67e`, against its parent `810b29c3`.** The transition matrix took each
classical Euclidean step by composing with the elementary matrix `[[0, 1], [1, -q]]`. That costs
eight polynomial products, four of them against the constant zero and one entries.
`Transition::push_step` makes the same update in place: the new top row is the old bottom row,
and the new bottom row is `top - q * bottom`, so it needs two products. The base case below
degree 64 takes one step per degree it drops, so this is the cost that dominates below the
recursion. A unit test checks `push_step` against composing with the step matrix.

`gcd_crossover all` from both commits (identical example source), 11 rounds, arm order
alternated per round, under `tools/benchlock.sh` (owner `zb-194-push-step`) on `taskset -c 10`.
The one-minute load ran from 3.15 to 8.61. Classical Euclid does not touch the transition
matrix, so each binary's classical column is an in-process control. The first column divides the
paired half-GCD ratio by the paired classical ratio. Degrees 32–65 never enter the recursion and
are controls too: there the normalized ratio is 0.996–1.019.

| Field | Degree | half-GCD new / old, control-normalized, median (IQR) | classical / half-GCD before | after |
|:------|-------:|------------------------:|------:|------:|
| KoalaBear | 96 | 0.717 (0.715–0.722) | 0.460 | 0.641 |
| KoalaBear | 256 | 0.742 (0.739–0.744) | 0.351 | 0.472 |
| KoalaBear | 1024 | 0.849 (0.845–0.853) | 0.368 | 0.432 |
| KoalaBear | 4096 | 0.910 (0.895–0.913) | 0.504 | 0.553 |
| Goldilocks | 96 | 0.783 (0.779–0.790) | 0.440 | 0.563 |
| Goldilocks | 256 | 0.819 (0.809–0.823) | 0.395 | 0.484 |
| Goldilocks | 1024 | 0.894 (0.889–0.901) | 0.451 | 0.505 |
| Goldilocks | 4096 | 0.945 (0.940–0.948) | 0.706 | 0.747 |
| BN254 Fr | 96 | 0.838 (0.837–0.846) | 0.539 | 0.642 |
| BN254 Fr | 256 | 0.845 (0.832–0.851) | 0.429 | 0.508 |
| BN254 Fr | 1024 | 0.922 (0.917–0.939) | 0.503 | 0.546 |
| BN254 Fr | 4096 | 0.965 (0.939–0.992) | 0.804 | 0.832 |

Half-GCD gets 3.5%–28% faster, most at the low degrees, where the base case is most of the
work, and least at 4096, where the recursion's products dominate. **It is still slower than
classical Euclid at every measured degree** (the last column stays below 1), so the public `gcd`
remains classical and #194 stays open. The step was the cheapest lever, not the one that crosses
over. The next candidates are the recursion's two `compose` calls per level, and a lower
base-case cutoff now that the base case is cheaper.

#### #194: half-GCD crosses over once it stops redoing its own work

**Measured at `8c51a8c6` against `92077561` (the `main` it branched from); callers at `8f2771a7`** — pre-rebase commits, rebased as `713a102c` and `d1ffa39e`.
The two candidates the previous subsection named — the `compose` calls and the base-case cutoff —
were not where the time went. The recursion was redoing work it had already done:

- every level applied its first-half matrix to the **full-length** operands, although the
  truncated recursion had already computed the top of that product. With
  `M (a, b) = x^s M (a_hi, b_hi) + M (a_lo, b_lo)`, only the `s` discarded low coefficients need
  multiplying (`Reduced::lift`), and the second half's pair comes back the same way instead of
  being recomputed by the caller;
- the top-level `gcd` loop composed a matrix it never read, then applied it to the full operands
  a second time. `gcd` needs only the pair, and on the untruncated spine of the recursion
  (`budget = deg a`, shift zero) no matrix is built at all;
- `half = budget / 2` left a one-coefficient truncation at every odd degree, which bought nothing
  and forced a matrix to be built for the lift. It rounds up now.

Counting Karatsuba products of half the budget's size, a level went from 24 to 20 and the top of
`gcd` from about 48 to 12 — the model predicted roughly 1.6x, and the measurement agrees.

`gcd_crossover all` from both binaries, two rounds, arm order alternated, under
`tools/benchlock.sh` on `taskset -c 10`; one-minute load 1.1–1.6. Entries are classical time over
half-GCD time, the two rounds' range; classical Euclid is identical code in both binaries and is
the in-process control.

| Degree | KoalaBear before | after | Goldilocks before | after | BN254 Fr before | after |
|-------:|-----:|-----:|-----:|-----:|-----:|-----:|
| 256 | 0.47 | 0.76–0.78 | 0.46 | 0.83 | 0.51 | 0.86 |
| 1024 | 0.43 | 0.74–0.75 | 0.44 | 0.81 | 0.54–0.55 | 0.97–0.99 |
| 1536 | — | 0.75 | — | 0.86 | — | **1.11–1.12** |
| 2048 | 0.47 | 0.78–0.82 | 0.49–0.51 | 0.94–0.96 | 0.65–0.66 | **1.18–1.19** |
| 3072 | — | 0.88–0.91 | — | **1.06–1.13** | — | **1.38–1.40** |
| 4096 | 0.55 | 0.88–0.98 | 0.63–0.64 | **1.14–1.18** | 0.83–0.86 | **1.49–1.50** |
| 6144 | — | **1.11** | — | **1.36** | — | **1.80–1.82** |
| 8192 | — | **1.29** | — | **1.51** | — | **1.98–2.00** |
| 16384 | — | **1.68–1.71** | — | **1.95–2.09** | — | **2.60–2.62** |

Degrees 32–128 never enter the recursion in the new build and read 0.98–1.03. **`gcd` now
dispatches on the smaller operand's degree** at the first measured win: **6144, 3072 and 1536**
for 4-byte, 8-byte and wider elements (`half_gcd_crossover`), the same tiering as
`karatsuba_base_case` and for the same reason — dearer multiplications reward Karatsuba sooner.

The base case was swept too (`gcd_crossover base`, budgets 16–128 at degrees 1024, 4096 and
16384, one build before the odd-degree rounding). The spread is widest at 1024 — KoalaBear
0.62–0.74, Goldilocks 0.69–0.77, BN254 0.89–0.93 — and under 4% at 16384. 128 was best over
KoalaBear and worst over BN254 at 1024; 64 is within 6% of the best everywhere, so it stays.

**Callers.** `roots` and `factorize` at the degrees `gcd_crossover callers` uses (64–1024) never
reach the dispatch and were within 1%. Above it (`callers-high`, five rounds interleaved on
`taskset -c 30`, load 1.2–4.5):

| Field | Degree | `roots` old / new, paired median | `factorize` |
|:------|-------:|-----:|-----:|
| KoalaBear | 8192 | 1.006 | 1.008 |
| Goldilocks | 4096 | **0.983** | **0.986** |

KoalaBear is unchanged. **Goldilocks is about 1.5% slower, and that is not explained** —
[explained by #850](#850-the-goldilocks-caller-gap-is-not-the-dispatch): it does not reproduce, and
the gcd calls cannot carry it. The sweep
above times coprime pairs; `roots` and `factorize` hand `gcd` pairs with a large common factor,
where Euclid halts early and the recursion's fixed overhead weighs more. `gcd_crossover planted`
times exactly that shape and was not run. A single round at BN254 degrees 2048 and 4096 read
0.99–1.04, inside its noise; `roots` there takes over a minute per call, so the stage is not
gcd-bound.

Two corrections to earlier text in this section. The `deg b > deg a` case was mishandled by the
recursion — its truncation sizes itself off `deg a` — which `gcd` never reached because it swaps
first; an exhaustive GF(2) test with base cases of 1–3 found it, and the recursion now takes the
leading swap step itself. And `xgcd` and `partial_bezout` still run classical Euclid; the
transition matrix carries their cofactors, so routing them is the next step, not new algorithm —
**done in #815**, above crossovers of 192–768 by width; the sweep is in
`docs/research/certified-wiedemann.md` § Reconstruction through half-GCD.

#### #850: the Goldilocks caller gap is not the dispatch

**Measured at `f3de297b`** (the #850 branch: `origin/main` `5452ae13` plus the harness change below),
`gcd_crossover`, release, `taskset -c 30`, under `tools/benchlock.sh`. The control arm for the
caller A/B is that tree with the three `HALF_GCD_CROSSOVER_*` constants set to `u32::MAX`, so
`gcd` is classical everywhere — two binaries from one tree, nothing else different.

The hypothesis was that `roots` and `factorize` hand `gcd` pairs with a large common factor, where
Euclid halts early and the recursion's overhead weighs more. `gcd_crossover planted` times that
shape, and now also a common factor of degree `d - 2`; `gcd_crossover roots-shapes` times the two
gcds at the top of `roots` on the `callers-high` input itself. In-process, both routes in one
binary, best of up to five; two rounds, which agreed within 0.05 (BN254 `d/4` at 2048: 1.22–1.26).
Entries are classical time over half-GCD time, so above 1 half-GCD wins.

| Field | Degree | gcd `d/4` | `d/2` | `3d/4` | `d - 2` |
|:------|-------:|-----:|-----:|-----:|-----:|
| KoalaBear | 4096 | 1.02 | 1.09 | 1.20 | 0.58 |
| KoalaBear | 8192 | 1.35 | 1.45 | 1.57 | 0.29 |
| KoalaBear | 16384 | 1.83 | 1.95 | 2.09 | 0.52 |
| Goldilocks | 2048 | 0.96 | 1.00 | 1.07 | 0.51–0.52 |
| Goldilocks | 4096 | 1.25 | 1.30 | 1.39–1.40 | 0.44 |
| Goldilocks | 8192 | 1.62 | 1.72–1.73 | 1.82 | 0.49 |
| BN254 Fr | 1024 | 0.98–0.99 | 1.02–1.06 | 1.09–1.12 | 0.50–0.51 |
| BN254 Fr | 2048 | 1.22–1.26 | 1.28–1.33 | 1.38–1.43 | 0.50 |
| BN254 Fr | 4096 | 1.57–1.62 | 1.66–1.73 | 1.79–1.83 | 0.45–0.46 |

**A common factor helps half-GCD, it does not hurt it**, up to `3d/4`: every row at or above its
width's dispatch (KoalaBear 4096 is below 6144, Goldilocks 2048 below 3072) is a win, and a larger
one than the coprime sweep's at the same degree. The recursion stops spending as soon as the pair
it reaches is the gcd, and Euclid still walks every degree from `d` down to it. The one losing
shape is `d - 2`, which Euclid finishes in two division steps, each `O(d)` because the quotient is
linear; the recursion pays its log-depth of full-length steps and lifts, about twice as long.

Whether that loss matters is what the call-site timing answers:

| Field | gcd at the top of `roots` | Answer degree | Classical | Half-GCD | Classical / half |
|:------|:---|-----:|-----:|-----:|-----:|
| KoalaBear | `gcd(f, x^q - x)`, `deg f = 8192` | 8190 | 18 µs | 31–32 µs | 0.58 |
| KoalaBear | first equal-degree split, `deg g = 8190` | 4043 | 17.2–17.3 ms | 11.7–11.8 ms | 1.47 |
| Goldilocks | `gcd(f, x^q - x)`, `deg f = 4096` | 4094 | 26–27 µs | 50 µs | 0.53–0.54 |
| Goldilocks | first equal-degree split, `deg g = 4094` | 2000 | 14.5 ms | 11.0 ms | 1.31 |

Every later split is below the dispatch and unchanged. So on Goldilocks the dispatch **loses
24 µs and saves 3.4 ms** of a `roots` call whose whole wall is **3.87 s**: a predicted *speedup* of
about 0.09%, which no caller-level measurement here can resolve. A 1.5% *slowdown* is 58 ms and
cannot come from these two calls.

**The caller A/B**, re-taken against the dispatch-off control rather than against a different
commit: `callers-high`, two runs of nine pairs each, arm order alternated per pair. Entries are the
paired off / on ratio, so above 1 the shipped dispatch is faster.

| Field | Degree | `roots` off / on, median (IQR), run 1 | run 2 | `factorize`, run 1 | run 2 | wall, on (`roots` / `factorize`) |
|:------|-------:|-----:|-----:|-----:|-----:|-----:|
| KoalaBear | 8192 | 1.001 (0.980–1.007) | 1.002 (0.984–1.008) | 0.994 (0.987–0.999) | 0.991 (0.976–1.003) | 1.44 s / 2.09 s |
| Goldilocks | 4096 | 1.007 (1.004–1.009) | 1.002 (0.976–1.007) | 1.005 (0.948–1.016) | 1.006 (1.002–1.014) | 3.87 s / 3.93 s |

One-minute load ran 17 → 8.6 across run 1 and 2.5 → 3.4 across run 2 (builds in other sessions;
paired ratios survive it, `docs/guide/benchmarking.md`). Every median is within 1% of parity, and
Goldilocks `roots` reads 0.2–0.7% *faster* with the dispatch on, against #194's 1.7% slower. Both
are inside what a caller of this length moves between two binaries, and the gcd model above says
the true effect is about +0.1%. The #194 figure compared a binary built
before #847 with one built after it, so code placement across the whole of `roots` differed
between its arms; this A/B holds everything but the three constants fixed.

```sh
cargo build --release --example gcd_crossover
tools/benchlock.sh zb-850 taskset -c 30 target/release/examples/gcd_crossover planted
tools/benchlock.sh zb-850 taskset -c 30 target/release/examples/gcd_crossover roots-shapes
tools/benchlock.sh zb-850 taskset -c 30 target/release/examples/gcd_crossover callers-high
```

**Decision: no change to the dispatch.** The only losing shape costs 24 µs per `roots` call and
gains nothing a caller can see. Peeling two Euclid steps before the recursion would recover it, at
the same 24 µs on every coprime pair above the crossover — a wash, so it was not added.

#### #527: the floor was mine and it was 16x-32x too high

**Measured at `66acfed2` plus the change itself.** `examples/division_crossover.rs` grew a third
sweep, `floor`, which walks the quotient length `k` **downward** at a fixed `m = 65536`. The
existing `skew` sweep cannot reach that axis: it pins `base = 2 * crossover` and moves `k` by
factors of four *around* it, so every one of its rows sits at or above the crossover — which is
exactly the regime the floor excludes by construction.

The rule this section derives is `k > floor` **and** `m > t^(2-e) k^(e-1)`. The inequality was
derived and measured. The floor was not: #193 set it at `t` because that was the only length it had
measured, and predicted the true floor near `t/68`. **Both were wrong.**

| field | floor was | long division's last win | Newton's first win by >10% | `t/68` predicted |
|---|---:|---:|---:|---:|
| Mersenne-31 in a `u32` | 1024 | 32 | **64** | 15 |
| Mersenne-31 in a `u64` | 256 | 8 | **16** | 3 |
| Goldilocks | 256 | 16 | **32** | 3 |
| BN254 `Fr` | 128 | 4 | **8** | 1 |

So the floor refused Newton across a 16x band of `k` on every field, in the regime where #193 had
measured it *fastest*. The forgone speedups inside that band, from the same sweep: **1.25x to 3.74x**
over Mersenne-31 in a `u32`, 1.20x to 3.65x in a `u64`, 1.40x to 3.44x over Goldilocks, 1.21x to
3.24x over BN254 `Fr`. Of 44 rows the shipped rule picked the slower route on **22**.

The model was directionally right — the floor is far below `t` — and quantitatively wrong by about
4x in the other direction.

##### The floor is `karatsuba_base_case`, which is not a new constant

#527 asked for "a stated function of `t` ... rather than a fourth tuned number per width". The
measured floors are 32 / 16 / 4, and `karatsuba_base_case` is **48 / 16 / 4** — the same numbers,
and already measured, by §4.1.1. It is also the right anchor rather than a coincidence: below the
base case every product inside the Newton iteration is schoolbook, so the route is long division
with allocations; at and above it Karatsuba starts paying for the recursion that Newton exists to
exploit.

It brackets every measured boundary without regressing any field. 48 excludes `k = 32`, where the
4-byte field measures 0.99x, and admits `k = 64` at 1.25x; 4 excludes BN254's 1.01x tie at `k = 4`
and admits its 1.21x at 8. Re-measured with it shipped, the rule picks the slower route on **1 row
of 44** instead of 22 — Mersenne-31 in a `u64` at `k = 16`, where Newton is 1.19x and the rule's
`k > floor` excludes equality. That is the deliberate cost of taking 16 rather than 8 for the
8-byte tier, where the two 8-byte fields disagreed.

##### One consequence inside the rule

The floor and the balanced crossover were the same constant, and the balanced case `k = m = t` rode
on that: in exact arithmetic the inequality reduces to `t > t` there, so only `powf` rounding could
disturb it, and the floor's integer test covered it. Now that they differ by 16x the balanced case
needs its own guard, and it has one — `k == m` returns `k > crossover` with no floating point at
all. `test_the_balanced_case_still_follows_the_crossover_not_the_floor` pins it.

#### #1207: the half-GCD resultant, and where it crosses the Euclidean kernel

**Measured at `dbba0700`** (the #1207 branch commit), on an unpinned M4 Pro laptop with thin LTO
and 16 codegen units. These are indicative figures, not a deciding measurement.

`resultant_half_gcd_unstable` runs the same recursion `gcd` does and records `(deg r_i, lc r_i)`
for each remainder. Those values are all `Res(f, g)` needs: each step contributes
`(−1)^{d_{i−1} d_i} · lc(r_i)^{d_{i−1} − d_{i+1}}`. A remainder is recorded only by a reduction
whose target it clears. A truncated reduction's remainders agree with the full-length ones down to
its target, because the lift's correction `M · (a_low, b_low)` has degree below it. Degrees in a
truncated reduction are offset by its shift. The specialization trap (`structured-sylvester.md`
§5.3) is closed by the Euclidean kernel's own formal-degree code, which now takes the exact-degree
kernel as a parameter.

`examples/resultant_crossover` runs both coefficient-form kernels on seeded `(n, n − 1)` pairs,
alternating arm order. It reports the best of up to 7 repetitions, after asserting that the two
kernels agree. The table gives Euclidean time over half-GCD time:

| n | KoalaBear | Goldilocks | BN254 Fr |
|--:|--:|--:|--:|
| 128 | 0.908 | 0.938 | 0.942 |
| 512 | 0.747 | 0.845 | 0.909 |
| 1 024 | 0.837 | 0.929 | **1.048** |
| 1 536 | 0.962 | **1.088** | 1.177 |
| 2 048 | **1.028** | 1.166 | 1.291 |
| 3 072 | 1.207 | 1.362 | 1.513 |
| 4 096 | 1.276 | 1.458 | 1.658 |
| 8 192 | 1.688 | 1.850 | 2.181 |
| 16 384 | 2.198 | 2.575 | — |

Below the crossover, half-GCD loses by 5–30% even inside its own classical base case. That base
case divides `UnivariatePolynomial`s and allocates on every step, while `exact_resultant` runs the
whole sequence in two buffers (#599). `resultant_from_coefficients_auto_unstable` therefore
dispatches on the smaller true degree: half-GCD from 2 048, 1 536 or 1 024 for 4-byte, 8-byte or
wider elements, and the Euclidean kernel below. `DeterminantKernel::HalfGcd` is that dispatch.

**Gate.** #1207 asks for at least 1.3x over Euclidean at an operand degree a current caller
reaches, on two fields. Half-GCD reaches 1.3x at n = 3 072 on Goldilocks and BN254. The resultant
route's in-scope Sylvester order is 1 458 (`resultant-elimination-findings.md` §6.9). At that order the
smaller operand has degree at most 729, and between n = 512 and 768 half-GCD measures 0.75–0.98x. So the crossover lies
above every reachable degree. The kernel stays opt-in, `Dense` stays the default, and the
Euclidean kernel's #412 wide-field penalty was not re-measured, because no default changed.
Re-deciding the default would need a caller that reaches operand degree ≥ 3 072, and then
`determinant_sweep --kernel half-gcd` at 1 and 32 workers on the bench host.

#### Protocol

Every figure in this section was taken on **`7af2377` plus the change itself** — the two routes are
two entry points in one binary rather than two binaries, so there is no before-side tree to name
and nothing merged after `7af2377` can have moved one arm relative to the other. That stamp is a
**merge base** rather than a branch commit, which is what makes it resolvable later: #505 found 315
of 387 competitive rows naming branch commits that their own PR's merge destroyed, and the fix
there was to record `git merge-base HEAD origin/main` beside the commit for exactly this reason. A
prose protocol has no `Environment` struct to carry the pair, so the durable half is the one
written down. The
128-logical-core / 500 GB development workstation, one core (`taskset --cpu-list 12`), release
profile with the repository's default `Cargo.toml` settings (fat LTO, `codegen-units = 1`) and
`-C target-cpu=x86-64-v3` from `.cargo/config.toml`, `RUSTC_WRAPPER=""` and a private
`CARGO_TARGET_DIR`, under [`tools/benchlock.sh`](../../tools/benchlock.sh).

Each timed figure is the **fastest** of up to 7 repetitions, with the two routes interleaved
*within* each repetition rather than run arm-by-arm, so a transient on this shared workstation
lands on both. The routes are also checked against each other once per shape, outside the timing:
a crossover measured against a wrong answer is worthless, and `examples/division_crossover.rs`
asserts quotient and remainder equality before it starts the clock.

```sh
tools/benchlock.sh zb-sunny-193 env CARGO_TARGET_DIR="$PWD/target" RUSTC_WRAPPER="" \
  timeout --signal=INT --kill-after=60s 3000 \
  taskset --cpu-list 12 target/release/examples/division_crossover max_log=13
tools/benchlock.sh zb-sunny-193 ... taskset --cpu-list 12 \
  target/release/examples/univariate_scaling koalabear budget=1.0
```

## 5. Largest reachable degree, and the first stage to fail

**The first stage to stop is still `roots` on every field, and it moved** — 8 192 on KoalaBear and
512 on BN254 `Fr` after #193, from 4 096 and 256 — at one second per measurement. It is the only
stage that binds anywhere, and it is now the only one left that is neither quasi-linear nor
sub-quadratic: `div` joined the transforms on the other side of that line in #193 (§4.5), so what
remains is `roots`'s own structure rather than the cost of the division inside it. Goldilocks was
not re-taken; its 2 048 below is a pre-#193 figure.

**#1205 adds a cached-inverse route for the `x^q mod f` inside `roots`, not yet the default.**
`PowModRoute::Auto` inverts `rev(f)` once and reduces every step by two truncated products where
`%` would take Newton division, and is the classical loop step for step below that crossover.
`examples/frobenius_power.rs` times it against the classical route from one build, interleaved,
with per-route product and inversion counts; it becomes the default only once that run clears the
issue's gate on the bench host.
Candidates 2–4 followed as `Shift`, `Transform` and `Wrapped`, each faster than the one before;
`Wrapped` reads 1.7x–2.7x over `Auto` on the `roots` row
([`frobenius-power-candidates.md`](frobenius-power-candidates.md)).

The figures in the rest of this section are pre-#193 and kept as the record of what the sweep said
then. Arbitrary-point interpolation was
the first stage to stop on the three narrow fields when this section was written, at n = 1 024;
#162 stage 1 took it to 16 384 (§4.3.1) and it is no longer the binding stage anywhere. The
pre-#162 conclusion is kept here as the record of what the sweep said then:

> The first stage to stop is **arbitrary-point interpolation** (n = 1 024) on the narrow fields and
> **root finding** (d = 256) on BN254, at one second per measurement.

Both the old and the new binding stage are quasi-linear in the literature and
quadratic-or-worse here, so what changed is which one binds, not the character of the finding.
**#162 stage 2 has since taken arbitrary-point interpolation to 65 536 and 16 384** at a measured
exponent of 1.6 (§4.3.3), so it is now two doublings further from binding than `div` is and three
further than `roots`; `roots` itself is untouched by that change, since interpolation is not in it. The
NTT, the one stage with a quasi-linear implementation, reaches `2^23` in the same second —
**`2^24` after #161, which is KoalaBear's two-adic ceiling; see §3.3.**

Extrapolating the measured quadratic growth of root finding to `d = 2^20`, which is the order of
degree the resultant route would produce:

| field | from | to `d = 2^20` | memory at `12 n B` |
|---|---|---|---|
| KoalaBear | 1.72 s at 2^12 | 2^16 x → **~31 hours** | 100 MB |
| BN254 `Fr` | 1.04 s at 2^8 | 2^24 x → **~202 days** | 403 MB |

**Memory is not the constraint anywhere.** Every stage is linear in n at a small constant, and this
workstation has 300 GB; root finding at `d = 2^20` over BN254 wants 403 MB. Time is the constraint,
and it is the constraint because the quasi-linear algorithms are missing, not because the degrees
are intrinsically out of reach.

What quasi-linear multiplication is worth, now that it exists: one multiplication at degree `2^20`
over BN254 is three transforms of size `2^21`, so about 6.5 s — **2.2 s after #161, from §3.3's
0.7377 s per transform.** Root finding needs `O(log q)` of them — 254 squarings, each a multiply
plus a reduction, and a Newton-iteration reduction is a few multiplies — so on the order of **1 to
2 hours** before #161 and **25 to 45 minutes** after, against 202 days. A ~3 000x gap before, ~6
000x now, of which #124 takes the multiplication half; the rest is a subproduct tree away.

### 5.1 What this means for D1's reachable degrees, after #162 stage 1

The claim this section used to carry — that the degrees D1's evaluation–interpolation resultant
would produce are out of reach — stands, but **the interpolation is no longer the reason**. The
sample count a resultant of two degree-d bivariates needs is `O(d^2)`; the four-round `t = 16` CICO
row needs 13 123 of them, which was an hour of interpolation (`resultant-elimination-findings.md` §4.1) and
is now **1.37 s** over KoalaBear and **13.2 s** over BN254, measured (§4.3.2). Extrapolating that
quadratically:

| samples | KoalaBear | BN254 `Fr` | what needs it |
|---:|---:|---:|---|
| 13 123 | **1.37 s** | **13.2 s** | four rounds, `t = 16` — measured |
| 2^20 | ~2.4 hours | ~23 hours | the `d = 2^20` row above |
| 2^24 | ~26 days | ~8 months | — |

So the quadratic form carries the four-round row outright and runs out near `2^20` samples, which
is where root finding also runs out — 31 hours on KoalaBear, 202 days on BN254. **The two stages
now bind at comparable degrees**, where before the interpolation bound the narrow fields four
doublings earlier than anything else in the layer. That is the useful change, and it is why §6's
ranked list keeps its order: the subproduct tree stays third because it is now worth what an
asymptotic improvement is worth, and not what a missing implementation is worth.

**Stage 2 moved the exponent this table extrapolates on, so the rows above are an upper bound.**
The table is the quadratic form's, kept as the record of what stage 1 reached; the shipped
dispatcher takes the tree from `n = 128` at four bytes and `n = 256` above (§4.3.3), at a measured
**1.6**, so the real extrapolation to `2^20` samples is shallower than a square. **The number the
D1 route (#82) should be read against is that 1.6, not the "near 1" #162 asked for** — #559
amended that criterion
because near-1 needs the transform and the stage's `FiniteField` bound rules it out, and #606
holds the question of what a `KnownOrder` specialization would buy at exactly the degrees this
section reaches. No figure here is re-measured for stage 2; the shallower row is deliberately not
written down, because extrapolating from a measured exponent onto a table taken at a different one
would put a number on record that no run produced.

## 6. Go / no-go for #68

**Superseded in part.** [`elimination-beyond-grobner.md`](elimination-beyond-grobner.md) is the
epic-level assessment, written against six primary sources including the technical disclosures of
two of the three official 2026 CICO-2 solutions. Three things change for this section:

- the transform ceiling is set by the **smooth part** of `q - 1`, not the two-adicity alone, so
  KoalaBear reaches `2^24 · 127` with a mixed-radix FFT rather than stopping at `2^24`;
- **half-GCD** is `gcd`'s route above a width-indexed crossover (§4.5). The published univariate route
  needs neither it nor Newton division nor a subproduct tree;
- the `R_P = 8` challenge was solved by interpolation plus Graeffe root finding at degree `3^13`,
  which needs a `2^22` transform — **inside** the ceiling this document measured. That named an
  NTT-based multiply as the single blocker; #124 built it, and §5.1 of that document — not §5 — is
  the current gap list, every item of which has since landed. Two caveats carry over to the
  multiply, and the first outlived its stated reason: `try_multiply_via_fft` rounds up to a
  power-of-two domain, so it inherits the two-adicity ceiling rather than the smooth-part one —
  **#125 landed the mixed-radix sizes and that function was never changed to use them**, so a caller
  wanting `2^24 · 127` must build the domain and call `multiply_over_domain`. Second, §4.1's
  crossover means the transform is the slower route below degree ~460 to ~12000 depending on the
  field.

**Not a no-go, but the governing constraint is not where the epic placed it.** #68 assumed the
univariate stage would be "FFT/NTT-dominated, and reportedly bound by memory access". On this
codebase it is neither: the NTT is the healthiest stage in the layer, memory is not binding at any
degree reachable in reasonable time, and the cost is in stages that are quadratic or cubic because
no fast algorithm for them has been written.

Concretely, before D1 or D3 can run at interesting degrees:

1. ~~**NTT-based multiplication** (`O(n log n)`), with a fallback for low-two-adicity fields.~~
   Done, #124 — but the measured crossover is degree ~460 to ~12000 depending on element width,
   because the transform is allocation-bound. ~~**An in-place iterative NTT** is what now carries
   this item's value: it would lower every crossover and speed every stage below that uses one.~~
   Done, #161: the transform is no longer allocation-bound (`1 n B` against `7 n B`) and is 3.7x to
   6.1x faster on the narrow fields and 2.0x to 2.7x on BN254 (§3.3). ~~**`fft_multiplication_crossover`
   was calibrated against the recursive kernel and is therefore now too high**~~ — recalibrated by
   #185, which also joined Karatsuba into the dispatch and found that the threshold had to be
   measured against Karatsuba rather than against schoolbook: 4096 / 512 / 512, with the 4-byte
   tier falling 4x from a figure that had never been measured. §4.1.2.
2. **Fast division by Newton iteration**, which `pow_mod_limbs` would then inherit, taking root
   finding from `log q * d^2` to `log q * d log d`.
3. ~~**A subproduct tree**, for multipoint evaluation and interpolation at arbitrary points, taking
   interpolation from `O(n^2)` to `O(n log^2 n)` and giving multipoint *evaluation* its first
   sub-quadratic path.~~ Done, #162 stage 2 — but it reaches `O(M(n) log n)` with a Karatsuba `M`,
   measured at **1.46 – 1.62**, not the `O(n log^2 n)` this item predicted, because the stage's
   bound is `FiniteField` and a transform needs `KnownOrder`. #559 amended #162's "near 1" exponent
   criterion to the multiplication exponent on that ground and #606 holds the specialization that
   would change it; §4.3.3 is the measurement and the decision. The quadratic form of stage 1 is
   kept reachable and is what the tree is differentially tested against.
4. **Modular composition** (Brent–Kung) only if D3's Graeffe route needs it; its memory profile is
   the one place where this workstation's 300 GB could genuinely bind.

D3's experimental half is unblocked in the narrow sense — there is now an NTT over the wide fields,
which there was not — but the degrees it can reach are set by items 1 and 2.
