# M43 laptop complement: inputs for three frontier rungs (#1449, #1451, #1746)

**Verdict:** reference. Bilinear 9×9 at BabyBear and the AIR chain at height 3 now have a frozen
row and a runner shape, so package F can enter them. MinRank d=3 q=10 at GF(32003) cannot be
made enterable: the pinned fixture corpus ends at q=9 and publishes no generator.
**Status:** inputs verified, 2026-12-13. Nothing was solved and nothing was timed.
**Issues:** #1449, #1451, #1746; for package F, #1910. Plan:
[`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §4 (laptop complements),
§5, §11.6.

Package A's rung list ([`m43-a-z0.md`](m43-a-z0.md) §7) left three of the plan's rungs out
because none had a row with a frozen identity in `research/1442-campaign/manifest.json`. This
note is the complement for those three. "Verified" means what it means there: the row is in the
manifest, `tools/campaign_manifest.py check` accepts it, and
`campaign_manifest.py catalog --row <id>` rebuilds the input and finds the frozen identity.

| Rung | Row | Task | Enterable |
|---|---|---|---|
| Bilinear 9×9, BabyBear | `bilinear-9x9-s1@babybear` | `T-GB` | **yes** |
| AIR chain, height 3 | `poseidon2-air-chain-3@babybear` | `T-GB` | **yes** |
| MinRank d=3 q=10, GF(32003) | none | – | **no**: there is no such fixture |

## 1. Bilinear 9×9 at BabyBear

- **Row.** `bilinear-9x9-s1@babybear`, declared as `bilinear-9x9-s1@goldilocks` is: issue #1449,
  role `stretch`, tier `selected`, split `confirmation`, task `T-GB`. The generator is its
  siblings': `sig_f4_study --generate --field babybear --name bilinear-9x9-s1`, which calls
  `benchmark_systems::bilinear` with `x_variables = 9`, `equations = 18`, `affine`, full support,
  no perturbation, `planted`, seed 1.
- **Identity.** 18 variables, 18 equations, all of degree 2, normalized input digest
  `2d61b92a9f91ac66cef4bc19ccd566e11d41604c295a08da76a98e5fcaaedd72`.
- **Determinism.** Two runs of the generator write the same bytes, and two catalog builds give
  the same digest.
- **Shape.** Every equation has 100 terms, (9 + 1)(9 + 1), and no term is of degree two in one
  block: the system is `within([1, 1])` under the split 9 + 9. The 7×7, 8×8 and 4×12 rows at
  BabyBear pass the same check with 64, 81 and 65 terms.
- **Planted point.** `generate_builds_bilinear_9x9_at_babybear_on_its_planted_point`
  (`examples/sig_f4_study.rs`) builds the same 18 generators from `BilinearSpec`, checks that
  the catalog row is those generators, and evaluates each at the generator's planted point.
- **The rung below.** `bilinear-8x8-s1@babybear` regenerates to its frozen digest `44c842cf…`,
  as do 7×7, 4×12 and the Goldilocks 9×9.
- **Contract.** A completed attempt is the reduced grevlex basis in the row's variable order
  (`m34_matrix --task gb`), and every basis element vanishes at the planted point. The
  generator's documentation leaves the dimension and the number of solutions open, so no
  quotient dimension is asserted. If the ideal is zero-dimensional, the multihomogeneous
  Bézout number C(18, 9) = 48,620 bounds its degree; a completed rung should report its own.
- **The runner had no such shape.** `m34_matrix` at Z0 (`9b61b171`) answers this row with
  `"status": "refused"`: BabyBear was built at 2 to 16 variables and the three AIR widths. The
  manifest row alone would not have made the rung runnable. `full_shapes!` now has 18 at
  BabyBear, so F needs a runner built at or after this change.
- **Frontier rule.** It covers permutation-model rungs (M41 plan §6). This is a seeded random
  system with a planted point, no primitive and no published attack: the rule does not apply.
- **Promotion rule.** Unchanged from package A's table: 8×8 at BabyBear completed under the
  selected tier with the headroom A quotes, which admits the rung.

## 2. The AIR chain at height 3

- **Row.** `poseidon2-air-chain-3@babybear`: issue #1746, role `next`, tier `discovery`, split
  `development`, task `T-GB`, source `air-chain` at height 3. Heights 1 and 2 are the
  development rows and height 4 the confirmation row; height 3 sits with the first two.
- **Generator.** The siblings': `air_chain DIRECTORY 3` lowers the pinned Plonky3 chain AIR
  (`0d803737b681774186cd283b1fd2d8e493655c82`) at height 3 and binds the 16 public values.
  `air_chain` and `tools/air_chain_corpus.py` took heights 1, 2 and 4 only; both now take 3.
  Nothing else changed: the trace Plonky3 writes has four rows, and a height is a prefix of it.
- **The export is not in the tree** (3.6 MB; `tests/fixtures/air/README.md`). It was rebuilt
  here from `tests/fixtures/air/export.rs` against Plonky3 at the pinned revision (GitHub's
  tarball of that commit, no lock file upstream). Three things say it is the pinned export:
  the five small fixtures it also writes are byte-identical to the committed ones; heights 1,
  2 and 4 rebuild to their frozen identities (`campaign_manifest.py check --bin --air`); and
  `air_chain DIRECTORY 2` has the SHA-256 `ea9bacfa…` that
  `research/1909-air-chain-attribution/README.md` records. `poseidon2_chain.json` is SHA-256
  `eaf18443…` and `poseidon2_chain.trace.txt` is `7afdbb8d…`.
- **Identity.** 910 variables and 910 equations, 64 linear and 846 cubic, normalized input
  digest `1e7dd68faf34efc930f3da14b6adc7fd27e30caf674b6647d912d6f08d813042`. The family's formula
  is 16 + 298h variables and equations, 16(h + 1) linear and 282h cubic; `air_chain_corpus`
  refuses a width that differs, and `tools/test/campaign-manifest-test.py` holds all four rows
  to it.
- **Determinism.** Two runs of `air_chain DIRECTORY 3` write the same bytes (SHA-256
  `f3ee7f4b…`), and two catalog builds give the frozen digest.
- **Witness.** The 16 public values followed by the first three trace rows satisfy all 910
  equations (390,667 terms, evaluated outside the generator, from the catalog record). Moving
  one cell of row 2 fails an equation, and so does moving one public value. `air_chain` asserts
  the same before it prints, and `tests/air.rs` now checks height 3 with the AIR checker.
- **Nesting.** All 612 generators of height 2 are generators of height 3, and all 910 of
  height 3 are generators of height 4.
- **The rung below.** `poseidon2-air-chain-2@babybear` rebuilds to its frozen digest `8db9b1d7…`.
- **Contract.** The reduced grevlex basis in the row's variable order. The public input is
  bound and every other cell is forced by it, so the expected basis is 910 linear elements, one
  per variable, with quotient dimension one, and its only zero is the witness above. That is
  what msolve found at height 1 ([`m41-coupled-air.md`](m41-coupled-air.md)); at height 3 it is
  a prediction to assert when the rung completes.
- **Runner shape.** `full_shapes!` in `examples/m34_matrix.rs` now has 910 at BabyBear, beside
  314, 612 and 1208.
- **Frontier rule.** The chain is a witness-consistency task with a known input, not a
  preimage or a reduced-round model, so the full permutation is eligible under the rule
  ([`m41-coupled-air.md`](m41-coupled-air.md)); height changes nothing in that.
- **Where it stands in F's list.** Package A made height 4 the chain's rung because height 3
  had no input, and noted that height 2 completes too quickly to be a frontier rung. Height 3
  is now enterable; whether F reads it before height 4 is F's choice under plan §11.6.

## 3. MinRank d=3 q=10 at GF(32003): not enterable

- **What is missing.** The file `minrank_d_3_p_2_q_10_r_2-15.txt`. The corpus the family is read
  from, gamba `examples/` at `f18c2db3a288f20f63f752b44e0171cf1cb86163`, holds
  `minrank_d_3_p_2_q_{3..9}_r_2-15.txt` and nothing past q = 9 at d = 3, p = 2. That revision is
  still the repository's head (read 2026-12-13), so no later revision adds it.
- **Why it cannot be generated here.** The rungs below are published files pinned by revision
  and SHA-256. The corpus has no generator, and the matrices behind the fixtures are not
  published ([`minrank-fixtures.md`](minrank-fixtures.md)); the parameter convention itself is
  inferred. A q = 10 system written by a generator in this tree would be a new family with no
  rung below it, not the next rung of this ladder. `tools/minrank_corpus.py` (#1789) plants
  linear pencils in three modellings, which is a different object.
- **What a q = 10 fixture would have to be**, by that convention: all 2 × 2 minors of a 2 × 10
  matrix of dense affine cubics, so 9 variables, C(10, 2) = 45 equations of degree 6, and
  quotient dimension 10 · 3⁹ = 196,830 (arXiv:1112.4411, Corollary 3, at P = R = 2 the formula is
  Q · D^(Q − 1), which gave 59,049 at q = 9).
- **The rung below** still has its frozen identity: `gamba-minrank_d_3_p_2_q_9_r_2-15` rebuilds
  from the pinned file (SHA-256 `9a9c44c4…`) to digest `c8c49653…`.
- **Frontier rule.** Not a permutation model, so the rule does not apply; the rung is held by
  the missing input alone.
- **What would change this.** An upstream fixture at a pinned revision, or an owner decision to
  open a generated determinantal family with its own ladder from small q. Until then the d = 3
  ladder ends at q = 9, and the family's next rung is `gamba-minrank_d_2_p_2_q_11_r_2-15`,
  which package A lists as enterable.

## 4. What was run

- `sig_f4_study` and `m34_matrix` are Z0's binaries, built at `9b61b171`
  (`sig_f4_study` SHA-256 `bd4e96ed…`). `examples/sig_f4_study.rs` and
  `src/grobner/benchmark_systems/` are unchanged from `9b61b171` to this change's base.
- `python3 tools/campaign_manifest.py catalog --bin <Z0 examples> --row bilinear-9x9-s1@babybear --freeze`,
  then `catalog` of that row with `bilinear-{7x7,8x8,4x12}-s1@babybear` and
  `bilinear-9x9-s1@goldilocks`, and `check`.
- `catalog --gamba <fixtures> --row gamba-minrank_d_3_p_2_q_9_r_2-15`.
- The AIR export: `tests/fixtures/air/export.rs` built `--release` against the Plonky3 tarball
  of `0d803737` and run with `--poseidon2`.
- `cargo build --release --example air_chain` at this change, then
  `campaign_manifest.py check --bin <examples> --air <export>` before and after
  `catalog --row poseidon2-air-chain-3@babybear --freeze`, and the witness and nesting checks
  of §2 from the catalog record and the trace file.
- Tests: `tools/test/campaign-manifest-test.py`; the bilinear tests of `sig_f4_study`
  (`--features research-sigf4`); `every_checked_in_record_has_an_instantiation` of `m34_matrix`;
  `tests/air.rs` with its ignored tests against the export (`ZEEBRA_POSEIDON2_AIR`).
