# When does the signature basis first give a point? (#1985)

**Verdict:** rejected. On all five planted MQ rows the first verified point coincides with the coprime stop. No other row reaches a candidate.

**Measured at:** `9ee82305` with a private trace overlay, Apple M4 Pro, macOS 15.7.3 arm64,
rustc 1.95.0 release without LTO, default features plus `research-sigf4`, eight workers.
[Records and replay](../../research/1985-candidate/README.md) · [Paired counts](../../research/1985-candidate/tables.md)

## How much work is left?

The proposed hook needed at least 30% of products left on two families **beyond**
[the exact coprime stop](1538-coprime-stop.md). Seed 1 planted dense MQ meets that
fraction only when the exact stop is disabled. With it enabled, there are zero
elimination products left at the candidate. Even free extraction and verification
could save at most the cost of checking the input reductions.

| Field | Variables × equations | First linear and triangular batch | Signature degree | Left with stop off | Upper bound with stop on |
|---|---|---|---|---|---|
| GF(31) | 12 × 24 | 3 | 4 | 56.94% | 0.03707% |
| GF(31) | 13 × 26 | 3 | 4 | 72.83% | 0.02327% |
| GF(31) | 16 × 29 | 4 | 5 | 30.88% | 0.00037% |
| GF(2³¹ − 1) | 12 × 24 | 3 | 4 | 57.00% | 0.03664% |
| GF(2³¹ − 1) | 13 × 26 | 3 | 4 | 72.83% | 0.02290% |

For instance, at 12 × 24 over GF(31) the first point appears after 27,133,357 of
63,006,844 products. The exact stop already skips the rest for 10,062 check products.
The upper bound is 10,062 divided by 27,143,419. These are signature product counts.
They exclude final interreduction and do not predict wall time.

## What the trace sees

After every batch, before the stop test, collect all newly appended working basis
elements. In grevlex a lead of degree at most one identifies an affine row.
Row reduce the accumulated affine equations over the input field. At rank n,
evaluate every original generator at the unique candidate. All five candidates pass.
A failed check would leave the solve running and could never certify a negative.

For an explicit triangular set, start with no known variables and repeatedly take
any polynomial with exactly one variable outside the known set. Mark that variable
known. This accepts any variable ordering and optimistically assumes that each
univariate step succeeds. It checks only support, without generating combinations
of nonlinear rows. On MQ no univariate head appears before full rank.

The two GamBa MinRank d=3 systems over GF(32003), q=7 and q=8, end at rank
0/6 and 0/7 after 12 and 14 matrix batches respectively. Every working polynomial
uses every variable. The determined Poseidon2 control (`rf2-rp2-s0` over KoalaBear)
ends at rank 9/20 and Katsura (nine variables over GF(32003)) at 1/9. Neither
control has a univariate head. No candidate means zero savings on these rows.

Each paired run has the same trace up to the earlier stop and the same reduced
basis digest. The observer would have to find a point **within** a batch or use
a different source of equations to improve on this boundary on these fixtures.
The count fails the gate, so no production hook was added and the 1.3× speedup
and 1% control overhead tests were not entered.
