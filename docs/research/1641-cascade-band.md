# M40 P: the band in the parallel cascade (#1641)

**Verdict:** adopted. The banded cascade passed the corrective read on top of E and S.

**Status:** **adopted, on by default**, 2026-12-06, at the corrective iteration (§7). On the
base P was first read on, the gate rejected it: only Katsura reached 1.10× at 8 workers, and it
merged behind its off switch (§6). With E's kept rows and S's parallel symbolic stage on `main`,
the band read off ÷ on at 8 workers is 1.170 and 1.159 on Eco-13 and 1.412 and 1.394 on
Katsura-13 at 2³¹ − 1 and KoalaBear: two families at each field, the guard holds, every digest is
equal. Equality holds in every test and on the three rule rows at full size (§3). §4's ratios
are indicative and decide nothing.

**Measured at:** §7, the corrective read: `main` at `683b7a29` (tag `measured/1641-corrective`),
`m34_matrix` built the same way, SHA-256
`06883d717a41678e2fe2075fd309a011f410fbbb360527e07ec028716fc95627`, stamp `incremental=false`,
against the same Z0. §6, the first gate reads: `c642e8bf` (tag `measured/1641-pinned`, the pull request's
head on `main` at `5ff38a3e`), `m34_matrix` built from a `git archive` of it in an empty target
directory with `--release --locked`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, SHA-256
`6c5d65af7730c7814356ff04d2faf6b28281a90bee497b954e438012fdecad41`, stamp `incremental=false`;
against Z0 `ddee8418` (tag `measured/1651-z0`), SHA-256 `e8119a51…7f0b`
(`research/1651-m40-a/README.md`). §3 and §4: `83ffb6b3` (tag `measured/1641-cascade-band`: `main` at `34ab201a` plus the
build; the pull request's head is that commit rebased), `examples/m34_matrix`.
§3's full-size counts: built `--release --locked --features research-sigf4`, binary SHA-256
`2e851f953d833179…`. §4's times: built `--release --locked`, binary SHA-256
`b61d3d8d9ebc83c8…`. Both
`CARGO_INCREMENTAL=0`, `RUSTC_WRAPPER=""`, in the working tree and not from a `git archive` (Thin
LTO, 16 codegen units, `-C target-cpu=x86-64-v3`), rustc 1.99.1, x86-64.

**Mode:** §3 is counts. §4 is wall time of whole calls on the bench host (Threadripper PRO
5995WX) with no reservation, unpinned, one process at a time, other agents' builds running:
on ÷ off inside a pair, the two arms one binary, arm order alternated. No bench hour was spent
and no figure in §3 or §4 is a gate read. §6 is two publication-mode `tools/bench-job` jobs on CPUs
8–23 of the reserved bench host, started by the unattended drain on 2026-12-06 UTC.

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B2), §4 (package P),
§6 ("P's adoption", the off-arm rule, the one-worker guard).
**Go rule:** [`1654-cascade-band-census.md`](1654-cascade-band-census.md), passed.

## Outcome

| Question | Answer |
|---|---|
| Does a banded cascade keep the cascade's rows? | Yes. Each row takes the operations it takes alone (§1); bases, batches and work counters equal the band-off cascade's in every test and on Eco-13, Katsura-13 and Chandrasekhar-H 13 at 2, 4 and 8 workers (§3) |
| What is the switch? | `SigF4Options::band_cascade`; `F4Lanes::signature_band_cascade` under `GradedEngine::Adaptive`; `m34_matrix --band-cascade`. It needs `band` (§2) |
| What does the off arm run? | The one-row worker as it was, behind one branch a worker a batch (§2) |
| Off-arm rule, six BabyBear rows, off ÷ Z0 | **Pass**: 0.970–0.997, no interval above 1.01 (§6) |
| P's adoption, Z0 ÷ on at 8 workers, 2³¹ − 1 | Eco 1.085, **Katsura 1.232**, Chandrasekhar-H 1.009, MQ 1.009, Noon 1.001: one family (§6) |
| P's adoption, Z0 ÷ on at 8 workers, KoalaBear | Eco 1.087, **Katsura 1.254**, Chandrasekhar-H 1.012, MQ 1.000, Noon 0.999: one family (§6) |
| Guard, on ÷ Z0, 1, 8 and 16 workers | No kernel row above 1.02; digests equal (§6) |
| First disposition | Reject; the code merged behind its off switch, as the off-arm rule allows |
| Corrective read, off ÷ on at 8 workers, on E and S | Eco 1.170 / 1.159, **Katsura 1.412 / 1.394** (2³¹ − 1 / KoalaBear), others 0.998–1.016; guard holds (§7) |
| Disposition | **Adopt**, on at `F4Options::recommended()` and in `SigF4Options::default()` |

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
at `83ffb6b3` and 240 on the pull request's head rebased onto `main` at `5ff38a3e`; these are
behind `research-sigf4`, which PR CI does not build):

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

## 5. What the next package meets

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

## 6. The gate reads

Data, script and tables: [`research/1641-cascade-band/`](../../research/1641-cascade-band/).
Every arm is `m34_matrix --engine adaptive`; a ratio is the median of per-repetition ratios with a
paired-bootstrap 95% interval; flagged attempts are excluded. Neither session is void, so neither
was re-run, and no corrective iteration was spent.

**The off-arm read** (job `0fc1892fa6ec`, 7 repetitions, 84 attempts, none flagged): P's binary
with default arguments ÷ Z0 at one worker on the six BabyBear rows of
`research/1602-main-vs-z0/chain.py`.

| Row | Z0 (s) | Off ÷ Z0 (95%) |
|---|--:|--:|
| noon-10 | 5.993 | 0.992 (0.990–0.994) |
| noon-9 | 0.828 | 0.997 (0.996–1.004) |
| gen-chandrasekhar-h-12 | 2.239 | 0.993 (0.984–1.002) |
| katsura-12 | 0.948 | 0.987 (0.982–0.995) |
| eco-12 | 0.635 | 0.988 (0.984–0.998) |
| mq-full-11-s0 | 0.932 | 0.970 (0.965–0.991) |

No interval lies wholly above 1.01: **the off-arm rule passes.**

**The pinned read** (job `076e8bb11838`, 5 repetitions, 450 attempts, 2 flagged): Z0, P with
`--no-band-cascade` and P with `--band-cascade` at 1, 8 and 16 workers on the five kernel rows at
2³¹ − 1 and at KoalaBear. Z0 ÷ on, above 1 faster:

| Row | 2³¹ − 1, 1 | 8 | 16 | KoalaBear, 1 | 8 | 16 |
|---|--:|--:|--:|--:|--:|--:|
| Eco-13 | 1.000 | **1.085** (1.072–1.096) | 1.053 | 1.003 | **1.087** (1.083–1.094) | 1.053 |
| Katsura-13 | 0.995 | **1.232** (1.223–1.241) | 1.092 | 0.988 | **1.254** (1.229–1.273) | 1.101 |
| Chandrasekhar-H 13 | 1.007 | 1.009 | 1.005 | 0.996 | 1.012 | 0.999 |
| dense MQ-12 | 1.004 | 1.009 | 1.004 | 1.013 | 1.000 | 1.001 |
| Noon-9 | 1.004 | 1.001 | 0.993 | 0.990 | 0.999 | 1.003 |

- **The gate is not met.** One row a family is read, so a family's mean is its row: Katsura passes
  at both fields; Eco's 8-worker interval lies wholly below 1.10 at both; Chandrasekhar-H, MQ and
  Noon do not move. The gate needs two families at each field.
- **The guard holds.** No kernel row is slower than 1.02× of Z0 with the band on at 1, 8 or 16
  workers; the largest is Noon-9 at 2³¹ − 1 and 16 workers, 1.007. Every basis digest is equal
  across the three arms and the three worker counts.
- **The effect is the switch's.** P off ÷ Z0 is 0.989–1.010 on all thirty cells, and P off ÷ P on
  repeats Z0 ÷ P on to within 0.006 on the four rows that move.
- **Eco is where the census said it would be.** 82.0% of Eco-13's cascade products are in batches
  abandoned and redone unswept (§5), and the band gives it 8.5–8.7%. What it would give with
  #1649 keeping those rows is E's read, not this one.
- Bench time: 8 minutes for the off-arm job and 67 for the pinned job, 75 of P's 180.

## 7. The corrective iteration: the band on top of E and S

**Why the base changed.** §6 read the band on a `main` where a batch the cascade abandons at a
promotion is redone on one thread without a sweep. On Eco-13 those batches hold 82.0% of the
cascade's products (§5), so most of what the band shortened was thrown away. Package E (#1649,
`ca34a9c3`) then made `keep_cascade` the default: it keeps those rows, so the band's work on them
now stands. Package S (#1652, `683b7a29`) made the parallel symbolic stage the default, so the
8-worker call the band is measured in is not the one §6 read. E's own
read already put Eco-13 with the band on at 1.683 against 1.489 for E alone. On the owner's
decision this is P's one corrective iteration (plan §8): the same rows, re-read on the new base.

**The read.** Job `7e3f30111535` (`read.py manifest corrective`), 5 repetitions, 450 attempts,
none flagged, session not void; one binary built from `main` at `683b7a29`, which carries E, S and
N (#1655, off) with every default as `main` has it; `--band-cascade` against `--no-band-cascade`,
and Z0 as the guard's baseline. The gate's ratio is off ÷ on, not Z0 ÷ on, so that it credits the
band alone and not E or S.

| Row | 2³¹ − 1, off ÷ on at 8 | KoalaBear, off ÷ on at 8 | On ÷ Z0, worst of 1, 8, 16 |
|---|--:|--:|--:|
| Eco-13 | **1.170** (1.160–1.178) | **1.159** (1.154–1.164) | 0.999 |
| Katsura-13 | **1.412** (1.362–1.420) | **1.394** (1.386–1.423) | 1.000 |
| Chandrasekhar-H 13 | 1.013 | 1.016 | 1.000 |
| dense MQ-12 | 1.000 | 0.999 | 0.998 |
| Noon-9 | 1.004 | 0.998 | 1.000 |

- **The gate is met.** Eco and Katsura pass at both fields, and the gate needs two families at
  each. Chandrasekhar-H, MQ and Noon do not move.
- **The guard holds.** With the band on, no kernel row is slower than 1.02× of Z0 at 1, 8 or 16
  workers; the worst cell is 1.000. Every basis digest is equal across the three arms and the three
  worker counts.
- At one worker the switch reaches nothing (the cascade is not taken): off ÷ on is 0.993–1.009.
- Bench time: 64 minutes of the 105 left to P; 139 of its 180 in all.
