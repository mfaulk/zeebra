# M40 P: the band in the parallel cascade (#1641)

**Status:** built 2026-12-05, behind `SigF4Options::band_cascade`, off by default. Equality
holds in every test and on the three rule rows at full size (§3). **Not adopted and not read:**
the off-arm read and the pinned adoption read are bench-host jobs against M40's Z0, which is not
frozen yet. §4's ratios are indicative, taken on a shared machine, and decide nothing.

**Measured at:** `83ffb6b3` (tag `measured/1641-cascade-band`: `main` at `34ab201a` plus the
build; the pull request's head is that commit rebased), `examples/m34_matrix`.
§3's full-size counts: built `--release --locked --features research-sigf4`, binary SHA-256
`2e851f953d833179…`. §4's times: built `--release --locked`, binary SHA-256
`b61d3d8d9ebc83c8…`. Both
`CARGO_INCREMENTAL=0`, `RUSTC_WRAPPER=""`, in the working tree and not from a `git archive` (Thin
LTO, 16 codegen units, `-C target-cpu=x86-64-v3`), rustc 1.99.1, x86-64.

**Mode:** §3 is counts. §4 is wall time of whole calls on the bench host (Threadripper PRO
5995WX) with no reservation, unpinned, one process at a time, other agents' builds running:
on ÷ off inside a pair, the two arms one binary, arm order alternated. No bench hour was spent
and no figure here is a gate read.

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B2), §4 (package P),
§6 ("P's adoption", the off-arm rule, the one-worker guard).
**Go rule:** [`1654-cascade-band-census.md`](1654-cascade-band-census.md), passed.

## Outcome

| Question | Answer |
|---|---|
| Does a banded cascade keep the cascade's rows? | Yes. Each row takes the operations it takes alone (§1); bases, batches and work counters equal the band-off cascade's in every test and on Eco-13, Katsura-13 and Chandrasekhar-H 13 at 2, 4 and 8 workers (§3) |
| What is the switch? | `SigF4Options::band_cascade`; `F4Lanes::signature_band_cascade` under `GradedEngine::Adaptive`; `m34_matrix --band-cascade`. It needs `band` (§2) |
| What does the off arm run? | The one-row worker as it was, behind one branch a worker a batch (§2) |
| Indicative, 8 workers, off ÷ on (above 1 faster) | Eco-13 1.06, Katsura-13 not read, Chandrasekhar-H 13 not read (§4) |
| What is left | The off-arm read and the pinned read (§5) |

## 1. The design

The cascade ([`m31-parallel-signature-elimination.md`](m31-parallel-signature-elimination.md);
`sigf4::claim`) has two passes. In phase A every target is reduced against the reducer block. In
the cascade pass a target takes the reducers the signature rule admits to what phase A left and
the final rows of earlier targets, waiting for those where it must. A worker claims the next
target of a pass with a `fetch_add(1)`.

With the switch on a claim is `fetch_add(4)`: targets 4i to 4i + 3 in signature order, the
census's adjacent bands. The worker holds one `LaneBand`, the serial pass's
([`m39-b-band.md`](m39-b-band.md) §2), and sweeps each claim with it.

- **Phase A.** No row of a band is a pivot for another. The sweep offers each row the reducer
  it is admitted to, and rows taking one reducer share one read of it. This is design 2's banded
  pass, claim for claim.
- **The cascade pass.** At a column where a row is nonzero and no reducer is admitted, the row
  needs to know whether an earlier target leads there. Earlier targets are of two kinds:
  - *before the band.* The row reads the column's owner slot as a one-row claim does, with the
    band's first rank in place of its own: it waits until the slot names a target before the
    band, or until every target before the band has announced. Then it waits for that target's
    final row and takes it as a pivot. Rows of the band refused the same reducer share that read
    too.
  - *in the band.* The sweep itself knows the leads of the band's rows. A row that needs an
    earlier row of its own band records the multiplier as a relation, as in the serial pass, and
    its cells are corrected column by column from the earlier row's residues.
- **Announcing.** A row stores its owner slot and announces when the sweep finds its first kept
  entry, which is its lead: every column before it has had its pivots applied. A row that ends
  zero announces when the sweep ends. Final rows are made monic and published in rank order
  after the sweep.
- **No freezing.** The cascade's target set is fixed. A batch in which the one-worker pass would
  promote a reducer (#961) is found from the outcomes and abandoned whole, as before.

**Why the rows are the cascade's.** A row applies, in ascending columns, the admitted reducer
where there is one and otherwise the earlier target that leads there, and it stops only where
neither exists. Those are the two conditions of Theorem 1, so each row is design 1's. The band
changes which rows wait together and who reads a pivot row, not what a row applies.

**Why it ends.** A band waits only on targets before its first rank. Claims are taken in rank
order by running workers, and the lowest unfinished band waits on nothing. Within a band nothing
waits: relations stand in for the rows a one-row claim would wait for.

**What a band costs that a row does not.** A band publishes its four final rows together, when
its sweep ends, so a later band waits a little longer for the first of them. A wait holds four
rows, not one. A worker's working memory is 32 bytes a column, not 8; it is counted in the
schedule's scratch bytes and not charged to the live budget, as the workspaces past the first
are not (#1271). The team is capped at one worker a claim: `ceil(targets / 4)`.

## 2. The switch and the off arm

| Arm | `SigF4Options` | `m34_matrix` |
|---|---|---|
| off (default) | `band_cascade: false` | no flag, or `--no-band-cascade` |
| on | `band_cascade: true`, with `band: true` (the default) | `--band-cascade` |

Under `GradedEngine::Adaptive` the field is `F4Lanes::signature_band_cascade`, off at every
preset; `m34_matrix --band-cascade` sets both. `--no-band` turns the cascade's band off with the
serial pass's. A batch is swept when `band` would sweep it: in the 31-bit lane, with at least
`band_min_sparse_percent` of its reducer block stored sparse. Other batches of the same solve
take one-row claims. `band_rows` counts the targets of swept batches.

**The off arm.** The banded worker is its own function (`claim/band.rs`,
`#[inline(never)]`). With the switch off the changes on the path are:

- `Engine::claim` reads one option before it builds the job, a batch;
- `Claim::run` picks the team size and the scratch figure through one branch each, a batch;
- `Claim::worker` tests one flag before it allocates its workspace, a worker a batch;
- `Engine::bands` is split in two functions with the same tests in the same order.

`Claim::worker`'s loops, `Claim::finish`, `Workspace` and `linalg::lane` are not edited. Whether
the binary's layout moved a kernel is what the off-arm read is for; nothing here measures it.

## 3. Equality

**Tests** (`cargo test --features research-sigf4 --lib -- grobner::sigf4 linalg::lane`, 234 pass
at `83ffb6b3`; these are behind `research-sigf4`, which PR CI does not build, and were not re-run
on the rebased head, where a publication job held the machine):

- `cascade_tests::test_banded_claims_match_design_1_on_synthetic_lane_batches`. Synthetic lane
  batches with singular rows, zero rows, refused reducers and deep cascades; batches of 1, 2, 3,
  4, 5, 7 and 40 targets; 1 to 16 workers; with and without seeded adverse schedules (yields at
  safe points, later targets let ahead, delays around announcement and publication); at 2³¹ − 1,
  BabyBear and KoalaBear. Every target's outcome and row equal design 1's, and its products the
  one-row cascade's.
- `cascade_tests::test_a_banded_batch_stopped_mid_sweep_ends_on_the_wall`. A batch stopped at
  any of eight safe points, 1 to 8 workers, ends with the wall stop and no outcome.
- `tests::test_the_cascade_band_keeps_the_batches_counters_and_basis`. Eco-8, Katsura-7,
  Chandrasekhar-H 6, dense quadratics in 6 variables and Noon-5, at 2, 4 and 8 workers: at
  2³¹ − 1, BabyBear and KoalaBear with every batch forced into the lane and the band; at
  2³¹ − 1 under the default thresholds; at 2⁶⁴ − 59, where nothing is swept; with `band` off,
  where nothing is swept; and on the step without intrinsics. Against the band-off cascade:
  pairs, batches row for row, sixteen outcome counters, products, products on zero rows, lane
  batches, abandoned batches, peak live bytes and the basis. Against the serial pass: pairs,
  batches row for row, the outcome counters and the basis. The corpus abandons batches at a
  promotion with the band on, so the fallback is covered.
- `tests::test_the_cascade_band_is_off_by_default`, and
  `dispatch::tests::test_signature_band_cascade_reaches_the_dispatched_signature_engine`.

The serial pass's products are not the cascade's on Eco (1.233× on Eco-13, the block-first
overhead of [`m39-band-census.md`](m39-band-census.md) §4), with or without a band, so products
are held to the band-off cascade and not to the serial pass.

**Full size**, `m34_matrix --engine sig --stages`, one attempt an arm:

| Row | Field | Cascade products, on = off | Abandoned batches, on = off | Targets | Swept by the cascade's band at 2 / 4 / 8 workers | Lane batches at 2 / 4 / 8 | Basis hash: serial = off = on |
|---|---|--:|--:|--:|--:|--:|---|
| Eco-13 | 2³¹ − 1 | 5,326,690,695 | 9 | 5,756 | 5,419 / 5,370 / 5,313 | 11 / 10 / 9 | `6f68124ace9d…` |
| Katsura-13 | 2³¹ − 1 | 11,429,971,548 | 6 | 2,695 | 2,624 / 2,605 / 2,605 | 10 / 8 / 8 | `6ed046bfd4ee…` |
| Chandrasekhar-H 13 | 2³¹ − 1 | 8,094,607,283 | 0 | 16,291 | 16,185 / 14,898 / 12,805 | 10 / 8 / 6 | `b75e71a8f9ef…` |
| Eco-13 | KoalaBear | 5,326,690,695 | 9 | 5,756 | 5,419 / 5,370 / 5,313 | 11 / 10 / 9 | `c50cb33e0904…` |
| Katsura-13 | KoalaBear | 11,429,971,548 | 6 | 2,695 | 2,624 / 2,605 / 2,605 | 10 / 8 / 8 | `d98bc4de8031…` |
| Chandrasekhar-H 13 | KoalaBear | 8,094,607,283 | 0 | 16,291 | 16,185 / 14,898 / 12,805 | 10 / 8 / 6 | `40a10d9927b4…` |

At each of 2, 4 and 8 workers the on and off arms agree on the basis hash, products, products on
zero rows, abandoned batches, batches, targets, zero rows, elements added and lane batches, and
the hash is the one-worker run's. The products and the abandoned batches are the census's
(5,326,690,695 and 9 on Eco-13; 11,429,971,548 and 6 on Katsura-13), and do not move with the
worker count. Fewer targets are swept at 8 workers than at 2 because the lane rule reads the
worker count (census §2, reading 3): a batch on field rows has no band.

## 4. Indicative times

`m34_matrix --engine adaptive --workers 8` at 2³¹ − 1, the dispatcher's route, five pairs on
the one row read, `--band-cascade` against no flag in one binary. Ratio = off ÷ on inside a pair, above 1
faster. **Not gate reads**: no reservation, no pinning, other agents compiling.

| Row | Pairs | Off, median (s) | On, median (s) | Off ÷ on, median | Least–most | Load average over the pairs |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 5 | 5.38 | 5.02 | **1.06** | 0.92–1.10 | 7–14 |
| Katsura-13 | 0 | not read | not read | not read | | |
| Chandrasekhar-H 13 | 0 | not read | not read | not read | | |

Katsura-13 and Chandrasekhar-H 13 were not read: package A's publication jobs (#1651) took the
machine after Eco-13's fifth pair and the quiet rule stops every other run while they hold it.

Eco-13's first pair, 0.92, was taken at the highest load of the five. The row is the one the
census expected least of: 82.0% of its cascade products are in batches that are abandoned and
redone without a sweep (§5).

## 5. What is left, and what the next package meets

- **The off-arm read**, against M40's Z0 when package A has frozen it: `m34_matrix` at this
  branch with default arguments, on the six rows of `research/1602-main-vs-z0/chain.py`.
- **The pinned read** (plan §6, "P's adoption"): `--band-cascade` against no flag and against
  Z0, `--engine adaptive`, at 1, 8 and 16 workers on the kernel rows at 2³¹ − 1 and KoalaBear.
  At one worker the switch reaches nothing: the cascade is not taken.
- **Eco's abandoned batches (#1649).** The band meets the abandon path at one place:
  `Engine::claim` runs the banded cascade whole, finds the promotion from its outcomes and
  returns `None`; `Engine::eliminate` then redoes the batch with `Engine::bands` false, so the
  redo's block pass and its serial finish are one row at a time, as before this change. On
  Eco-13 the census found 82.0% of the cascade's products in the 9 abandoned batches, so most of
  what this band shortens on Eco is thrown away and made again unswept. What #1649 keeps of a
  cascade's rows it will keep from a banded cascade as from a one-row one: the outcomes are the
  same rows.
- **The lane rule at 8 workers** (`min_reuse × workers`) still leaves two of Chandrasekhar-H
  13's batches on field rows, out of the band's reach (census §7).
- **The portable step on a team** is tested on the calling thread's claims only: the switch
  that forces it is thread-local.
