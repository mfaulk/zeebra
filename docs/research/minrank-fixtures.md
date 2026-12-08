# The gamba MinRank fixtures: parameter convention and admission

**Verdict:** adopted. The published GF(32003) MinRank fixtures are admitted with their lineage and exposure recorded.

**Measured at:** `24bb1a3c4e693eb0ee17f5a415e77376030c08b2` (the `m34_matrix` build; macOS arm64, 4
workers). Issue #1451, part 1. No timing is reported here.

The corpus is [gamba](https://github.com/gblanco92/gamba) `examples/` at
`f18c2db3a288f20f63f752b44e0171cf1cb86163`, GPL-3.0. Its equations are not committed here.

## What `minrank_d_D_p_P_q_Q_r_R` means

**All R × R minors of a P × Q matrix whose entries are dense affine polynomials of degree D, in
(P − R + 1)(Q − R + 1) variables.** They vanish where the matrix has rank at most **R − 1**. So the
file's `r` is the minor size, one more than the rank bound `r` of
[arXiv:1112.4411](https://arxiv.org/abs/1112.4411). It is not a linear pencil, Kipnis–Shamir or
support-minors system.

This is **inferred**. The pinned tree holds no generator and no text defining the tuple; its README
only writes `minrank(2,2,13,2)`. The evidence is:

- **R cannot be the rank bound.** At P = 2, R = 2 the (R + 1)-minors do not exist.
- **Shape.** 23 of 23 fixtures read have (P − R + 1)(Q − R + 1) variables and C(P, R)·C(Q, R)
  equations, all of degree D·R. Six of them have P = 3, where R = 2 and R = 3 differ.
- **Quotient dimension.** The paper's Corollary 3, with n = P, m = Q and rank bound R − 1, gives the
  degree of the generic homogeneous ideal. Singular's `vdim` equals it on 13 of 13 fixtures that
  Singular finished. For P = R = 2 the formula is Q·D^(Q−1).

The matrix itself is not published, so no fixture was rebuilt from its entries.

## Small instances

`research/1451-minrank/verify.py` ran 15 fixtures at p = 32003 through Singular 4.4.1p5 and
`m34_matrix`'s `f4`, `adaptive` and `sig` engines (default options, 300 s cap per run).

| d, p, q, r | Variables | Equations | Degree | Predicted dimension | Singular `vdim` | Basis | Digest |
|---|---:|---:|---:|---:|---:|---:|---|
| 2, 2, 3, 2 | 2 | 3 | 4 | 12 | 12 | 5 | all four agree |
| 2, 2, 4, 2 | 3 | 6 | 4 | 32 | 32 | 15 | all four agree |
| 2, 2, 5, 2 | 4 | 10 | 4 | 80 | 80 | 40 | all four agree |
| 2, 2, 6, 2 | 5 | 15 | 4 | 192 | 192 | 90 | all four agree |
| 2, 2, 8, 2 | 7 | 28 | 4 | 1,024 | 1,024 | 441 | all four agree |
| 3, 2, 3, 2 | 2 | 3 | 6 | 27 | 27 | 7 | all four agree |
| 3, 2, 4, 2 | 3 | 6 | 6 | 108 | 108 | 29 | all four agree |
| 3, 2, 5, 2 | 4 | 10 | 6 | 405 | 405 | 108 | all four agree |
| 3, 2, 6, 2 | 5 | 15 | 6 | 1,458 | 1,458 | 367 | all four agree |
| 2, 3, 4, 3 | 2 | 4 | 6 | 24 | 24 | 7 | all four agree |
| 2, 3, 5, 3 | 3 | 10 | 6 | 80 | 80 | 28 | all four agree |
| 3, 3, 4, 3 | 2 | 4 | 9 | 54 | 54 | 10 | all four agree |
| 2, 3, 4, 2 | 6 | 18 | 4 | 640 | 640 | 231 | all four agree |
| 2, 3, 5, 2 | 8 | 30 | 4 | 3,840 | over 300 s | not read | Zeebra's three agree |
| 3, 3, 4, 2 | 6 | 18 | 6 | 7,290 | over 300 s | not read | Zeebra's three agree |

The last two rows have **no outside reference**. Agreement of Zeebra's engines is weaker evidence,
because they share code.

## The published-size fixtures

Admitted by shape and identity only. None was solved.

| Fixture | Variables | Equations | Degree | Terms per equation | Predicted dimension |
|---|---:|---:|---:|---:|---:|
| `d_2_p_2_q_9_r_2-15` | 8 | 36 | 4 | 494–495 of 495 | 2,304 |
| `d_2_p_2_q_10_r_2-15` | 9 | 45 | 4 | 714–715 of 715 | 5,120 |
| **`d_2_p_2_q_11_r_2-15`** | 10 | 55 | 4 | 999–1,001 of 1,001 | 11,264 |
| **`d_2_p_2_q_12_r_2-15`** | 11 | 66 | 4 | 1,364–1,365 of 1,365 | 24,576 |
| **`d_2_p_2_q_13_r_2-15`** | 12 | 78 | 4 | 1,819–1,820 of 1,820 | 53,248 |
| `d_3_p_2_q_7_r_2-15` | 6 | 21 | 6 | 923–924 of 924 | 5,103 |
| `d_3_p_2_q_8_r_2-15` | 7 | 28 | 6 | 1,715–1,716 of 1,716 | 17,496 |
| **`d_3_p_2_q_9_r_2-15`** | 8 | 36 | 6 | 3,002–3,003 of 3,003 | 59,049 |

Bold rows are the issue's four named fixtures. **Zero-dimensionality is predicted for these, not
established**: the theorem is for generic entries, and the small instances are what show the
corpus behaving generically. Part 2 must assert the dimension on each rung it completes.

The file SHA-256 and the normalized input digest of every fixture are in
[`shape.jsonl`](../../research/1451-minrank/shape.jsonl) and
[`small.jsonl`](../../research/1451-minrank/small.jsonl). The campaign's rows carry the same
identities in `research/1442-campaign/manifest.json`.

## Lineage and exposure

- `family_id` and `source_id` are `gamba/minrank`. Issue #1451 found no generator or reader
  of these systems in this repository before the campaign's importer.
- All 23 fixtures are **exposed**: shapes were read for all, and bases computed for 15.
  [`exposed.json`](../../research/1451-minrank/exposed.json) lists them for `corpus_lineage.py draw`.
  Because they share one family and source, the **whole family is development data**, unread sizes
  and the `-31` and `-2` variants included. #1453 may count it as a separate family; it may not draw
  an untouched cohort from it.

## Reproduce

Fetch the fixtures from the revision above, then:

```sh
cargo build --release --features research-sigf4 --example m34_matrix
python3 -I research/1451-minrank/verify.py "$PWD" FIXTURES... --solve Singular target/release/examples/m34_matrix
```

Without `--solve` it prints identity and shape only, which is how `shape.jsonl` was made.
