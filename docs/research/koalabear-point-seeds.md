# KoalaBear Poseidon2 point rows: which seeds have a base-field point, and the replacement rule (#1827)

**Verdict:** adopted. A `T-PT1` seed with no base-field point stays in the manifest, is scored `no-base-field-point` and enters no P figure; the next seed of its shape with a point, never s1, is the P row. `pt-poseidon2-rf2-rp2-s0@koalabear` is replaced by s6.
**Status:** done, 2026-12-10. The rule is in the M42 plan §5, the campaign manifest's README and `tools/campaign_manifest.py`'s validation; the manifest marks s0 and adds s6.
**Measured at:** existence only, no timing is published. Zeebra arm at `577cd0e2ab1ee82e064eed40daf69427e925f586` (engine identical to `main` at `758f3a1e`), `--release`, a macOS laptop; Singular 4 from Homebrew. 2026-12-10.
**Issue:** #1827; found by #1799 (`comparand-point-drivers.md` §4). M42 package A, #1804.
Records: [`research/1827-koalabear-seeds/`](../../research/1827-koalabear-seeds/).

## 1. Why the row has no point

`tools/permutation_corpus.py` does not plant a preimage. A Poseidon2 row is a CICO slice: the
two kept inputs are unknowns, the other twelve free inputs are fixed to `seed · j`, and the two
constrained outputs must be zero. Two equations in two unknowns after elimination, so the
variety is zero-dimensional (D = 3⁶ = 729 at R_P = 2, 3⁷ = 2,187 at R_P = 3) and nothing forces
any of its points into the base field. If the eliminant behaves like a random polynomial of its
degree, the number of base-field points is about Poisson(1): none with probability about 1/e.
So "no point" is an expected outcome of the construction, not a solver or generator fault. The
same was seen at R_P = 0, where seeds 0, 1, 2 and 5 have no point and the smoke row is s3
(`crypto-corpus-families.md` §5), and for Feistel-MiMC at most round counts.

## 2. The check

Two independent counts, both from the record `permutation_corpus.py` writes:

- **Zeebra:** `tools/external/point_pipeline.py run --arm zeebra` (`survey.sh`): a point the
  statement's own verifier (`permutation_models.py`) accepts, or a shown empty rational variety.
- **Singular** (`singular.sh`): `std`, `vdim`, `fglm` to lex with x1 last, and
  deg gcd(f, x1^p − x1) for the eliminant f. Here deg f = D on every row, so the ideal is in
  shape position and that degree is the number of base-field points.

| Shape | D | Seed: base-field points (Singular) | Zeebra |
|---|--:|---|---|
| R_F = 2, R_P = 2 | 729 | s0: 0, s1: 1, s2: 0, s3: 0, s4: 0, s5: 0, s6: 1, s7: 3, s8: 1, s9: 0, s10: 3, s11: 3, s12: 1, s13: 0, s14: 1, s15: 0 | s0–s7: agrees on every seed (none on 0, 2–5; a verified point on 1, 6, 7) |
| R_F = 2, R_P = 3 | 2,187 | s0: 3, s1: 0, s4: 0 (the others not run) | s0, s2, s3, s5: a verified point; s1, s4: none |

- **The two engines agree on every seed both ran**, and grobx agreed on R_P = 2 s0 in #1799. M41's
  conversion ladder already recorded s0 as "none" and s1 as "found, verified"
  (`research/1452-conversion-ladder/tables.md`).
- **The distribution is the random one.** Over the sixteen R_P = 2 seeds: 14 points, 0.875 a
  seed against 1 expected, and 8 empty against about 5.9 expected (a binomial tail of 0.20).
  s0's eliminant has one quadratic factor and no linear or cubic one; s1's has one linear factor
  and a cubic (roots over GF(p²) and GF(p³), `singular.sh --frobenius`). Nothing points to
  structure that would keep points out of the base field.

## 3. The rule, and why this option

**Reseed, and keep the empty row.** A seed whose arms agree that it has no point over its field
is kept under its id, marked `"base_field_point": false` in the manifest, and scored
`no-base-field-point`, the time to decide. It enters no P figure. The P row of that shape is the
next seed with a point, s2, then s3, …, skipping s1, which is the confirmation seed; the row
names the one it replaces (`"replaces"`). The choice reads existence only, never a time.
A confirmation seed with no point is replaced the same way, by the first seed with a point that
no development row of the shape uses.

- **It keeps P comparable with M41.** M41's records on this row are "none"; scoring the kept row
  as `no-base-field-point` reads the same thing, and M41's KoalaBear R_P = 2 point figure is s1,
  which keeps its place as confirmation. Scoring the row as empty alone would leave the shape
  with no development P row; reseeding alone would drop a row M41's records cite.
- **`tools/campaign_manifest.py check`** refuses a `base_field_point` on a row that is not
  `T-PT1` or is not `false`, and a `replaces` that names an unmarked row, changes split or shape,
  goes to an earlier seed, or takes s1 (`tools/test/campaign-manifest-test.py`).
  `campaign_manifest.point_rows` lists the rows a P figure reads.
- **Applied:** `pt-poseidon2-rf2-rp2-s6@koalabear` (development, `replaces` s0), the first seed
  after s0 with a point (s2–s5 have none).

## 4. For package A

A's declaration (#1834, `m42-a-z0.md` §1.2) moved the KoalaBear P rows to R_P = 3, s0 and s2,
with the same replacement rule. Both have a point. **Its confirmation row
`pt-poseidon2-rf2-rp3-s1@koalabear` has none**; by the rule its confirmation seed is s3, the first
seed with a point that no development row uses. Reported on #1804.
