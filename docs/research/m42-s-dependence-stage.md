# M42 S: the classical walk's dependence stage, counted and split (#1779)

**Verdict:** rejected as a default: `dependence_workers` stays opt-in (`with_dependence_workers(16)`). #2329 made 16 the default on the pinned read of [`m45-s-point.md`](m45-s-point.md) §5 (0.363 and 0.409 of the forced classical walk's call on Katsura-13 at 16 and 32 workers), and M45's combined read ([`m45-s-combined.md`](m45-s-combined.md) §2.3, #2277) took it back: with the team on, the two KoalaBear Poseidon2 R_P = 2 point rows read 1.067–1.092 of Z0 at 8 and 32 workers on nine pairs, and `--dependence-workers 1` alone returns them to 0.991–0.998. The blocking rows are those two; #2374 is the size rule that would unblock it. The go rule passed and the build went in behind a switch. 77–82% of the stage is two matrix-vector products whose output cells are independent. `FglmOptions::dependence_workers` runs them on a team; on development reads the stage takes 0.26–0.37 of its one-thread time at 8 and 16 workers on Katsura-12 and -13, with the lex basis and every counter unchanged. No pinned read was taken.

**Status:** count, build and development reads done, 2026-12-10. The pinned reads wait for package A's baseline (#1804): the scalar sequence's adoption read (§6) and a pinned read of this build (§7).

**Measured at:** Zeebra `afcd6293` (the count, tag `measured/1779-dependence-count`), `6d4e62fc` (the first build, `measured/1779-dependence-team`) and `9fb17f17` (the corrective iteration, `measured/1779-dependence-panels`), `--release`, `CARGO_INCREMENTAL=0`, one target directory. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10. **Development figures**: unpinned, on the 48 hardware threads left while CCDs 1–4 were reserved for package A, with other agents building and measuring (load average 13–38), one attempt a cell unless a repeat is shown. Each process ran under a 64 GiB address-space limit; the peak resident size was 22–24 GiB.

## 1. The question and the go rule

The classical walk's dependence stage ran on one thread: 100.6 s at every worker count on Katsura-13 (D = 4,096) and 798 s on Katsura-14 (D = 8,192), 63–79% of the conversion at 4–16 workers ([M41 F](m41-f-conversion-ladder.md) §3). The plan's risk was that it would not split, being "cubic dense linear algebra on a matrix that is built as it is reduced" (plan §10).

The go rule was fixed in the plan (§6) and on the issue before any count was taken: **build only if the count puts at least 60% of the stage in work that can be split.**

## 2. What the stage does

One loop, `D + |G|` times: take the next candidate monomial, form its quotient vector with one operator application, reduce the vector against the echelon rows accepted so far, and either emit a relation or accept the vector as a new row. The reduction (`IncrementalSpan::reduce_in_place`) is a single forward pass: for each row `j` in order, read the residue at row `j`'s pivot and subtract that multiple of the row from the residue and of the row's combination from the residue's.

The matrix is built as it is reduced, but only **between** candidates. Within one reduction the rows are fixed, and the forward pass interleaves two things:

1. **The multiples.** Row `j`'s multiple is the residue's entry at row `j`'s pivot after rows `0..j` have been subtracted. That is a forward substitution over the pivot columns alone: `r (r − 1) / 2` cells at rank `r`, each depending on the one before.
2. **The update.** With the multiples known, `residue −= Σ m_j row_j` and `combination += Σ m_j combination_j` are two matrix-vector products. No output cell depends on another, so any split of the cells is a valid team.

The operator application is a third product of the same kind. The insertion, the relation and the frontier are sequential and small.

## 3. The count

`examples/dependence_stage_count` replays the walk through the public API with a clock on each part, and runs a two-phase reduction (the multiples, then the update) beside `IncrementalSpan::reduce` on every candidate. It asserts that the two agree on every candidate, that the replayed lex basis is the library's, and that the candidate counts and `span_row_operations` are the library's, so the clocks are on the loop the library runs. The field is 2⁶⁴ − 353 and the operators use the recommended construction and storage, as M41's rows did. A row is named by its variable count, as M41 names it.

```bash
cargo run --release --example dependence_stage_count -- 10 11 12
cargo run --release --example dependence_stage_count -- --workers 8 13
```

| Row | D | Reductions | Product (s) | Multiples (s) | Update, residue (s) | Update, combination (s) | Insert, relation (s) | Share that splits | Of the reduction alone |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Katsura-10 | 512 | 522 | 0.191 | 0.143 | 0.242 | 0.137 | 0.012 | 0.785 | 0.725 |
| Katsura-11 | 1,024 | 1,035 | 0.857 | 0.803 | 1.239 | 0.799 | 0.044 | 0.774 | 0.717 |
| Katsura-12 | 2,048 | 2,060 | 7.001 | 3.669 | 7.104 | 3.421 | 0.111 | 0.823 | 0.742 |
| Katsura-13 | 4,096 | 4,109 | 61.042 | 41.037 | 74.320 | 40.406 | 0.854 | 0.808 | 0.737 |

- **The share that splits** is the product and the two updates over the stage in its two-phase form (those plus the multiples, the insertion and the relation). The unclocked remainder (the frontier and the pruning test) is 0.11 s on Katsura-13.
- **The cells agree with the clocks.** On Katsura-13 the multiples touch 1.154 × 10¹⁰ cells, the residue update 2.296 × 10¹⁰ and the combination update 1.156 × 10¹⁰: `D³/6`, `D³/3` and `D³/6`, since the walk's pivots arrive in order on these rows. The multiples are a quarter of the two-phase reduction by cells and 26% by time.
- **The two-phase form costs more on one thread.** The forward pass never computes the multiples apart from the update, so they are extra: the two-phase reduction took 155.8 s where the shipped one took 113.4 s on Katsura-13 in the same process, and the two-phase stage 217.7 s against 174.6 s. A build therefore has to keep the forward pass at one worker.
- The shipped stage's own clock in the same process was 145.7 s on Katsura-13 and 20.5 s on Katsura-12, against 100.6 s pinned in M41: the host was loaded, and the shares are ratios inside one process.

**Verdict on the go rule: pass.** 0.77–0.82 of the stage splits on every row, against a bar of 0.60, and 0.72–0.74 of the reduction alone.

## 4. The build

`FglmOptions::dependence_workers`, 1 in every preset. At 1 the walk runs the code it ran before.

- **The product.** `MultiplicationOperator::apply_on` splits the result's entries into contiguous blocks, one per member of `util::team::run`. Each entry accumulates the columns' terms in the serial order. (Since #1828 it splits the columns instead and sums one buffer a member, 1.1–2x faster on the shapes counted there; the figures here were read with the row split.)
- **The update.** `IncrementalSpan::on_team` computes the multiples first, then splits the residue's and the combination's cells into contiguous blocks of about equal work (a residue column costs the rows leading at or before it, a combination column the rows after it). Each cell accumulates the rows' terms in row order.
- **The gate.** A product goes to the team by the rule the scalar sequence uses: 50,000 cells a member, at least two members. Below it the walk keeps the forward pass, so a small quotient pays nothing.
- **No new block.** The multiples are read out of the rows by pivot, so the span's `D (D + 1)` cells and the memory budgets are unchanged. Two `O(D)` registers are added.

Equality, tested before the code was written (`test_the_update_on_a_team_is_the_serial_reduction`, `test_apply_on_a_team_is_the_serial_product`, `test_the_dependence_stage_on_a_team_is_the_serial_walk`): the registers, the verdict and `row_operations` of every reduction, with pivots out of order, zero multiples and dependences; the product for every column storage; and the lex basis and the whole `FglmStatistics` of the conversion on Katsura-5, Cyclic-5 and a system not in shape position, at 2, 3 and 16 workers, with the thread census showing that teams ran. The tests were written first and run only once the code compiled, so no failing run is on record.

**The first read** (`6d4e62fc`) left the multiples on the calling thread:

| Row | D | Workers | Stage (s) | Ratio to one worker |
|---|--:|--:|--:|--:|
| Katsura-12 | 2,048 | 1 | 14.30 | 1.00 |
| Katsura-12 | 2,048 | 8 | 5.93 | 0.41 |
| Katsura-12 | 2,048 | 16 | 5.89 | 0.41 |
| Katsura-13 | 4,096 | 1 | 173.64 | 1.00 |
| Katsura-13 | 4,096 | 8 | 44.67 | 0.26 |
| Katsura-13 | 4,096 | 16 | 37.36 | 0.22 |

The second eight workers added little, as the count predicts: the multiples are 19% of the two-phase stage and do not shrink.

**The corrective iteration** (`9fb17f17`) cuts the forward substitution into panels of consecutive rows. A panel's own triangle is solved on the calling thread; its rows are then subtracted from every later multiple at once, which is again a product with independent output cells and goes to the team. With `k` panels the calling thread keeps `1/k` of the substitution, at `k − 1` more teams a reduction. `k` is one per 2.5 members' worth of cells in a panel's triangle, at most eight: one below a rank of 1,000, four at 2,048, eight from 4,096.

## 5. The development read

```bash
cargo run --release --example dependence_stage_count -- --workers 8 --read 1,8,16 12 13
```

Each row is one process: the grevlex basis once, then one conversion per count, each asserted to return the first one's lex basis, candidate counts and `span_row_operations`. `--workers 8` is the operators' team. At `9fb17f17`:

| Row | D | Workers | Stage (s) | Ratio to one worker | Conversion call (s) |
|---|--:|--:|--:|--:|--:|
| Katsura-12 | 2,048 | 1 | 13.96 | 1.00 | 22.24 |
| Katsura-12 | 2,048 | 8 | 4.91 | 0.35 | 8.29 |
| Katsura-12 | 2,048 | 16 | 14.30 | 1.02 | 18.04 |
| Katsura-12, repeated | 2,048 | 1 | 13.47 | 1.00 | 17.24 |
| Katsura-12, repeated | 2,048 | 8 | 4.99, 4.95 | 0.37 | 8.87, 8.40 |
| Katsura-12, repeated | 2,048 | 16 | 4.63, 4.67 | 0.34–0.35 | 8.62, 8.02 |
| Katsura-13 | 4,096 | 1 | 107.22 | 1.00 | 141.36 |
| Katsura-13 | 4,096 | 8 | 34.05 | 0.32 | 68.01 |
| Katsura-13 | 4,096 | 16 | 27.70 | 0.26 | 59.03 |

- **The stage takes 0.26–0.37 of its one-thread time** at 8 and 16 workers, 2.7–3.9× faster. On Katsura-13 the conversion call goes from 141 s to 59 s at 16.
- **One cell is an outlier and is kept.** Katsura-12 at 16 workers read 14.30 s in the first process and 4.63 and 4.67 s in a second one minutes later. Nothing in the code changes between the two; the host does. It is the reason this read is not an adoption read.
- **The one-worker arm moved between reads**, 173.6 s and then 107.2 s on Katsura-13, with the host's load. So the two builds are compared on seconds at a count and not on ratios: the panels took Katsura-13 from 44.7 to 34.0 s at 8 workers and from 37.4 to 27.7 s at 16, and Katsura-12 from 5.9 to 4.9 s at 8.
- **Sixteen workers gain little over eight** (27.7 against 34.0 s; 4.6 against 5.0 s). What is left on the calling thread is the panels' own triangles, the per-reduction teams (two for the products and up to seven for the panels) and the copies in and out of the registers. A team that outlives the reduction is the next step, and it was not built: the plan allows one corrective iteration.
- **Every answer is checked by equality**, not by a verifier: these are lex conversion rows and return no point. The lex basis and the counters at every count are those of the one-worker conversion in the same process.

## 6. What S's pinned adoption read needs

S's adoption bar (plan §6) is for the scalar sequence already merged in #1802: **at its fastest count, at most 0.50 of its one-thread time on a held-out row with D ≥ 4,096.** No such read exists. #1802's figures are a laptop's, and package W's (6.3–7.3× on 8 members, 5.2–7.9× on 16, on Katsura-13 and -14 at `18fffae5`) are development reads on rows that are thereby development rows.

- **Row:** `pt-poseidon2-rf2-rp3-s1@goldilocks` (Poseidon2 R_F = 2, R_P = 3, D = 16,807), which package A declares a confirmation row and does not time (`docs/research/m42-a-z0.md` §1, on the branch `bench/1804-m42-z0` when this was written). No read of S's or W's has touched it. It is also the row the issue's done-when names by family.
- **Command, one process per count `W` in 1, 8, 16, 32:**
  `m34_matrix --catalog <A's inputs record> --id pt-poseidon2-rf2-rp3-s1@goldilocks --workers W --wiedemann-workers W --task point --stages`, with the tier's explicit limits as A's manifest states them (#1759). The figure is `point_stages.sequence_ns`; the bar is `min over W ≥ 8` ÷ the `W = 1` figure ≤ 0.50.
- **Tier:** the one-thread arm does not fit the discovery tier. M41 stopped this family's R_P = 3 row at 25,024 of about 33,600 products at 44 ms each, so the sequence alone is about 25 minutes on one thread. The `W = 1` arm needs the selected tier (4 hours, 256 GiB); the others fit the discovery tier.
- **From package A:** the frozen Z0 commit and binary, this row's catalog record and inputs, the tier limits, and a pinned publication-mode session through `tools/bench-job`. Both arms of the ratio come from that one binary, so the read does not need a Z0 figure for the row, only A's leave to time a confirmation row, which the plan gives to integration (#1807).
- **If the row does not return a point on one thread inside the selected tier**, there is no second dense held-out row with D ≥ 4,096: Katsura-13 and -14 are development rows. `pt-feistel-mimc-r9@w59` (D = 19,683) is held out, but its operator is sparse and may not reach the 50,000-cell gate, in which case the sequence there runs on one thread at every count and reads nothing.

**The default S should propose is `wiedemann_workers = 8`.** W's operation-count rule routes Katsura to the Wiedemann route only when the team is 8 or more, so the adoption of #1835 depends on this default ([M42 W](m42-w-dense-operator-rule.md) §7). On W's development reads 8 members took the sequence to 0.14–0.16 of one thread and the second eight added nothing at D = 8,192. The pinned read chooses between 8 and 16 and proposes 8 unless 16 is faster by more than the read's noise on the held-out row. The flip of the default waits for package A's Z0 and for that read; it is not made here.

## 7. What remains

- **The pinned read of this build**, at 1, 8, 16 and 32 workers on `conv-katsura-13@wide64` and `conv-katsura-14@wide64`: `m34_matrix --task lex --stages --dependence-workers W`. `dependence_workers` stays at 1 until then.
- **W's rule prices the classical walk on one thread** (`D² / 2` row operations). If `dependence_workers` is adopted the rule needs a team term for the walk as it has one for the sequence, or it will send rows to the Wiedemann route that the classical walk now converts faster.
- **A team that outlives one reduction**, for the second eight workers (§5): built in [M43 V](m43-v-dependence-crew.md) (#1845), still behind the switch.
- **The Wiedemann route's certificate** runs on one thread and is 76–82% of that route's conversion once the sequence is on a team (#1828). Not built here.
- **The instrument stays** while #1779 is open: `examples/dependence_stage_count` is an example behind no feature, its `--read` mode is the development read above, and it goes with the issue's last pull request.
