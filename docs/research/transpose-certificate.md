# Exact verification from scalar Wiedemann moments (#1965)

**Verdict:** adopted: the moment certificate is `FglmControl`'s default since M45 (#2329), with `without_moment_certificate()` as the escape. The pinned read ([`m45-s-point.md`](m45-s-point.md) §4) took the call to 0.774 [0.774, 0.780] of the forward certificate's at the held-out D = 16,807 at 32 workers and 0.78–0.80 at D = 2,401. Fresh scalar conversions certify the emitted basis with zero extra operator products.

**Measured at:** `e3801dc1` (equivalent inline expected-value comparison in the timing build),
Apple M4 Pro, macOS aarch64, rustc 1.95.0, locked release, default features,
`CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false`. Unpinned development reads.

## What makes the test exact

Let T multiply by the last variable t in the D-dimensional source quotient, e represent 1,
and v_i represent x_i. The existing transpose walk records s_k = u T^k e for 0 ≤ k < 2D
and m_ik = u T^k v_i for 0 ≤ k < D, with u a row vector. Reconstruction already requires
Berlekamp–Massey to return degree D. Hence the D rows u T^k, k < D, form a basis of
the dual. Otherwise take a dependence with highest index r < D and multiply it on the
right by T^j e for every available shift j. This gives a recurrence of degree r on the
same samples, a contradiction. A poor choice of u can prevent reconstruction, but
cannot hide a nonzero residual once this degree test passes.

Read each **emitted** polynomial back. For the monic degree-D p(t) and each monic
x_i + g_i(t) with deg g_i < D, test the following for every k from 0 through D−1.

- For p, require Σ_j p_j s_(k+j) = 0.
- For g_i, require Σ_j g_ij s_(k+j) = −m_ik.

These are exactly the D dual coordinates of each relation evaluated in the quotient.
Reversing the coefficients into positions D−j and multiplying by s gives the required
sums at D+k, including the last sample for the leading term of p. Trimmed zeros count
as zeros. The lex leading terms leave at most D standard monomials. Membership gives
a surjection onto the source quotient of dimension D, proving equality and a Gröbner
basis. No radicality or staircase stability is assumed. Full degree supplies cyclicity.

This argument relies on the samples coming from the actual operator and classes.
Checkpoint sessions and resumed attempts retain independent forward evaluation.
The option also leaves short-recurrence rejection and classical fallback unchanged.

## Operation counts

Dense coefficient model for the Goldilocks shapes, using operator storage from
[#1992](warm-conversion.md) and [M42 S](m42-s-adoption.md). Counts exclude reconstruction.

| Work | D = 2,401, N = 11 | D = 16,807, N = 12 |
|---|---:|---:|
| (a) Shared powers, forward products | 2,401 | 16,807 |
| Stored cells × products, excluding unit copies | 1,487,318,658 | 454,785,150,890 |
| Dense coefficient and class multiply-adds, ND(D+1) | 63,439,222 | 3,389,904,672 |
| (b) Border projection onto B coordinates, NB comparisons | 11B | 12B |
| Minimum independent comparisons for unrestricted residuals, ND | 26,411 | 201,684 |
| (c) Exact convolutions, each (D+1) by 2D | 11 | 12 |
| Radix-two butterflies, 3NL log₂(L)/2 | 1,757,184 | 18,874,368 |
| Pointwise products, NL | 90,112 | 786,432 |

(a) The forward implementation already streams each power once across all relations.
It charges D+1 coefficients for p and D coefficients plus one variable class per other
relation, omitting zeros in practice. Fusing these updates saves no products.

(b) Even granting free access to the projected residuals, B < D leaves a kernel.
Since the powers of t span the quotient, a perturbation of a single tail can realize
any vector in it. A stable border layout alone supplies no constraint on that error.
Taking B = D restores the full comparison in (a). A border **presentation** would
instead need an independent proof that the proposed map respects all reductions.

(c) The transform model uses L = next power of two ≥ 3D, respectively 8,192 and
65,536. It omits normalization, setup and linear scans. The implementation delegates
to the exact polynomial multiplier, which can also choose Karatsuba or blocked products.
It checks ND values, holds one product at a time and never materializes a D by D matrix.

## Laptop controls and reproduction

One forward then one moment read after compilation, in separate processes. Both
reported Wiedemann. Times are `scalar_certificate_ns` converted to milliseconds,
excluding sequence and reconstruction. The full SHA-256 lex digests matched within
each pair. These are development observations, with no claim about host speed.

| Poseidon2 RF2 seed 0 | D | Forward ms | Moments ms | Lex SHA-256 prefix |
|---|---:|---:|---:|---|
| Goldilocks RP2 | 2,401 | 435.698 | 3.339 | `c0479e569253e875` |
| KoalaBear RP3 | 2,187 | 499.171 | 5.384 | `96c8a33627c741d4` |

Generate one-entry JSON catalogs with `tools/permutation_corpus.py` using
`record("poseidon2-rf2-rp2-s0", "goldilocks", head(), task="T-PT1")` and
`record("poseidon2-rf2-rp3-s0", "koalabear", head(), task="T-PT1")`.
Run the release example twice per record, adding `--moment-certificate` on the second run.
The laptop build restricted the example's dispatch to the two required field/arity
pairs (Goldilocks 11 and KoalaBear 21) to save space.

```sh
m34_matrix --catalog "$catalog" --id "$id" --task lex --stages --engine adaptive \
  --workers 8 --wiedemann-workers 16 --wall-s 600 --matrix-side 100000000 \
  --live-budget-mb 8192 --conversion-mb 8192 --conversion-dimension 40000
```

For `wdnr-3-4` and `wdnr-3-6` over F65537 (D = 128 and 432), a private
`lex_pipeline --arm wiedemann --budget lifted` build called `fglm_to_lex_with_control`
with an unlimited control and toggled `with_moment_certificate()`. Both arms returned
the same basis digest and fell back to classical after one noncyclic projection.
These rows never enter certification. The unit tests exercise a successful nonradical
case, wrong leading coefficient, changed tail and replaced minimal polynomial factor.
A corrupted resumed state must produce `VerificationFailed` in both modes.

## Remaining gate

On the benchmark host, repeat the [M42 S](m42-s-adoption.md) 16-member held-out
Goldilocks RP3 seed 1 comparison with the same binary and only `--moment-certificate`
changed. Check route, D = 16,807 and full lex digest before comparing certificate times.
Require at most half the forward time and all corruption tests green before adoption.
Run Katsura-13 as the larger independent control. Neither larger row was read here.
