# Planted MinRank pencils in three modellings: generator, verifier and small rungs

**Verdict:** pending. The generator, its three modellings and an independent verifier are in the tree, and 42 of 45 small rows agree across Zeebra, msolve and Singular; the ladders and the frontier table per modelling and field are not yet read.

**Measured at:** `182a9fcc0d85f667529301c10718d20067f21d12` (macOS arm64 laptop, 4 workers).
Issue #1789, laptop stage. No timing is reported here.

The corpus's only MinRank rows were the gamba fixtures, a determinantal family that is not a
linear pencil ([`minrank-fixtures.md`](minrank-fixtures.md), #1451). This adds the linear-pencil
problem that rank-based cryptanalysis poses, in its three standard modellings.

## The instance

`tools/minrank_pencil.py` builds `m<m>-n<n>-k<K>-r<r>-s<seed>@<field>` from its name alone:
M(x) = M0 + x1 M1 + … + xK MK, m × n over GF(p), with rank M(x\*) = r at a planted x\*.
x\* and M1..MK are uniform; M(x\*) = A B with A of rank r and the last r columns of B invertible;
M0 is what is left. The randomness is SHA-256 in counter mode over the name, so a name gives the
same matrices on any machine and any Python; `tools/test/minrank-corpus-test.py` pins three digests.

- **Fields:** `gf31`, `gf32003` and `m31` (2^31 − 1).
- **Sizes:** m and n below 15. The MinRank-based NIST additional signatures use (m, n, K, r) =
  (15, 15, 78, 6) and (16, 16, 142, 4) (MiRitH) and (16, 16, 120, 5) (MIRA), all over GF(16):
  read from the table reproduced in [arXiv:2302.12447](https://arxiv.org/pdf/2302.12447) and the
  [MIRA paper](https://arxiv.org/pdf/2307.08575), the specifications themselves not read. No row
  is a scheme's parameter set or a published challenge.
- **The verifier** computes rank M(x) by elimination. It shares the matrices with the modellings
  and no other code, so a point an engine returns is checked by a second implementation.

## The modellings

`tools/minrank_corpus.py` writes the row `minrank-<model>-<pencil>` as a `corpus-instance-v1`
record or as msolve input. Every modelling names x1..xK first, so a point's first K coordinates
are a point of the statement. The three modellings of one pencil share a `formulation_id`, so a
split keeps them together.

| Model | Unknowns | Equations | Degree | Convention |
|---|---|---|---|---|
| `ks` | K + r(n − r) | m(n − r) | 2 | M(x) [I; Y] = 0, Y an r × (n − r) kernel block (Kipnis–Shamir 1999) |
| `minors` | K | C(m, r+1) C(n, r+1) | r + 1 | every (r + 1)-minor of M(x) |
| `sm` | K + C(n, r) − 1 | m C(n, r+1) | 2 | support minors (Bardet et al., ASIACRYPT 2020): the (r + 1)-minors of [row i; C], one maximal minor of C fixed to 1, no Plücker relations |

The equations are bilinear in x and the auxiliary unknowns plus the affine part from M0.

## Small rungs

`research/1789-minrank/smoke.py`: five pencils, three fields, three modellings, 45 rows. The
quotient dimension predicted for a generic pencil is 1 when K is below the codimension
(m − r)(n − r) of the rank-r locus, and the degree of that locus when K equals it.

| Pencil | Model | Unknowns | Equations | Degree | Predicted | Singular `vdim` | Basis | Outcome |
|---|---|---:|---:|---:|---:|---:|---:|---|
| m4-n4-k3-r2 | ks | 7 | 8 | 2 | 1 | 1 | 7 | agree ×3 |
| | minors | 3 | 16 | 3 | 1 | 1 | 3 | agree ×3 |
| | sm | 8 | 16 | 2 | 1 | 1 | 8 | agree ×3 |
| m5-n5-k4-r2 | ks | 10 | 15 | 2 | 1 | 1 | 10 | agree ×3 |
| | minors | 4 | 100 | 3 | 1 | 1 | 4 | agree ×3 |
| | sm | 13 | 50 | 2 | 1 | 1 | 13 | agree ×3 |
| m5-n5-k4-r3 | ks | 10 | 10 | 2 | 50 | 50 | 122 | agree ×3 |
| | minors | 4 | 25 | 4 | 50 | 50 | 35 | agree ×3 |
| | sm | 13 | 25 | 2 | 50 | 50 | 118 | agree ×3 |
| m6-n6-k4-r3 | ks | 13 | 18 | 2 | 1 | 1 | 13 | agree ×3 |
| | minors | 4 | 225 | 4 | 1 | 1 | 4 | agree ×3 |
| | sm | 23 | 90 | 2 | 1 | 1 | 23 | harness shape ×3 |
| m4-n4-k4-r2 | ks | 8 | 8 | 2 | 20 | 20 | 39 | agree ×3 |
| | minors | 4 | 16 | 3 | 20 | 20 | 20 | agree ×3 |
| | sm | 9 | 16 | 2 | 20 | 20 | 46 | agree ×3 |

×3 is the three fields; basis sizes are equal across them. *Agree* means Zeebra's, msolve's and
Singular's `reduced-basis-v1` digests are equal, `vdim` is the predicted one, and the point
Zeebra's `--task point` returns is accepted by the verifier with every one-coordinate move
rejected. 35 of the 42 points are the planted one; the other 7 are other solutions of the
determined pencils, which the verifier accepts.

- **The three modellings agree on the solution count.** At K = (m − r)(n − r) all three have the
  predicted degree (50 and 20), and the Kipnis–Shamir and support-minors systems lose no
  solution to their normalisations on these pencils.
- **The harness, not the engine, refuses `sm-m6-n6-k4-r3`.** `m34_matrix` compiles fixed variable
  counts per field and has no 23 at these fields; msolve and Singular finish it. Support minors
  has K + C(n, r) − 1 unknowns, so its ladder needs shapes added to `full_shapes!`.

## Follow-up (#1789)

[The degree and matrix census](minrank-degrees.md) compares predictions with both Zeebra
engines on this panel and a second seed. [#1836](https://github.com/mfaulk/zeebra/pull/1836)
added the 23-variable shapes to the harness after the original smoke. The census uses its
own driver and checks all 45 original basis digests, including the three historical refusals.

## Discovery ladder (#1789)

The [campaign manifest](../../research/1442-campaign/manifest.json) freezes 36
development rows for grevlex basis computation (`T-GB`, discovery tier).
Fix n = 4, r = 2, seed 1 and increase the row count m. Taking K = 2(m − 2)
keeps the pencil at the expected codimension while increasing the generic
quotient dimension. Each rung uses all three modellings at GF(31), GF(32003)
and GF(2³¹ − 1). The field participates in the seed derivation.

| Role | m | K | KS variables | Minors variables | Support-minors variables | Predicted dimension |
|---|---:|---:|---:|---:|---:|---:|
| smoke | 4 | 4 | 8 | 4 | 9 | 20 |
| initial | 5 | 6 | 10 | 6 | 11 | 50 |
| next | 6 | 8 | 12 | 8 | 13 | 105 |
| stretch | 7 | 10 | 14 | 10 | 15 | 196 |

All arities fit the full `m34_matrix` build. The smoke inputs are the
4 × 4 determined rows of the [degree census](minrank-degrees.md).
The campaign records a basis task for each. The three modellings of a
pencil share one formulation id and one split.

The bench-host read remains open. For each field, modelling and engine,
run in increasing m and record the first non-completion with its outcome
class. If all four finish, report coverage through m = 7 and extend the
ladder before claiming a frontier.

## Reproduce

```sh
cargo build --release --features research-sigf4 --example m34_matrix
python3 research/1789-minrank/smoke.py --bin "$CARGO_TARGET_DIR/release/examples" > smoke.jsonl
```
