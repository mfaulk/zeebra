# M42 R: the pinned adoption read of the row-sized rules (#1805)

**Verdict:** adopted: `sparse_high_degree`, `narrow_by_terms` and `resident_live_share` on by default (#1846). On all seven panel rows at 1, 8, 16 and 32 workers the dispatcher is within 1.08× of the fastest forced route, against the gate's 1.10; no guard row is slower than 1.02× of Z0; every digest is Z0's; Poseidon2 R_P = 3 takes 119.7 s at 32 workers where Z0 took 538.3 s.
**Status:** read done, 2026-12-10. The rules and their development reads are in [`m42-r-row-sized-rules.md`](m42-r-row-sized-rules.md); this note is the read its §7 asks for, against the gate in [`MILESTONE-SOLVING-AT-SCALE.md`](../MILESTONE-SOLVING-AT-SCALE.md) §6.
**Measured at:** Zeebra `8d7c24db0f2fff710b40f3a9806d70edc9366e5b` (#1846's commit on `main` at `b0ee9d31`) and `91b9929fc457c384464727a194e085480e0ca6f3` (the same commit on `main` at `e32594ca`, after #1852 and #1857), `--release`, against the frozen Z0 binary (`610eb940`, tag `measured/1804-z0`). Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10, every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. **Dev mode beside other sessions**: package A's jobs held CCDs 1–4, so the 1-, 8- and 16-worker cells ran on CCDs 5–6 beside them and the 32-worker cells in the gaps. A ratio is paired by repetition inside one job on one lane; absolute seconds are not quiet-box figures.
Records: [`research/1805-r-adoption/`](../../research/1805-r-adoption/).
**Issue:** #1805, with #1784's team cap (#1796).

## 1. What was read

The candidate is `main` with #1846: `sparse_high_degree`, `narrow_by_terms` and `resident_live_share` on by default. The rows, their records, the discovery tier's limits and the command line are package A's Z0 jobs' (`research/1804-z0/`); only the arms differ.

- **Panel.** The seven rows of M41's panel at 1, 8, 16 and 32 workers (Poseidon2 R_P = 3 is not on the one-worker panel). Arms of one binary: the dispatcher, the forced signature route (`--engine sig`) and forced F4 (`--engine f4`). Three repetitions at 8, 16 and 32, one at one worker.
- **Forced F4 on the six short rows** is asked only whether it finishes inside a bound above 1.10× of the dispatcher's call, in its own job: it does not stop at `--wall-s` on every row, and letting it run to the tier's wall would have cost 30 minutes a cell.
- **Guards.** M40's 24 guard rows (13 at Baby Bear, 11 at 2⁶⁴ − 59) at 1 and 8 workers, the Z0 binary beside the candidate built as Z0 was, three repetitions.
- **Ceiling only.** Every panel row at 16 workers with the tier's ceiling and wall stated and its live budget, matrix side and conversion limits dropped.
- **Equality.** The equality corpus, quick and nightly, optimized, on the candidate.

Three pairs a cell is a confirmation read. No cell here has the nine pairs the speed-claim rule asks for, so no ratio below is a speed claim: each is read only against the gate's bound.

**Two merges landed during the read.** #1852 (the interreduction lane's small-prime case, primes up to 46,337; the lane itself stays off by default, so this sentence's earlier "on by default" was wrong, corrected in #1807) and #1857 (a bilinear feature and an off-by-default rule) merged after the first candidate was built. #1857 moves no default: `SignatureTuning::bilinear_conventional` is `false`, and every route below is the one read before it. What the two can reach was read again on the rebased candidate `91b9929f` (§5): the MinRank and bilinear rows (the feature scan runs on every call), the GF(31) row (#1852's lane) and the guards. Every other cell predates both merges.

## 2. The regret rule

Dispatcher ÷ fastest forced route, median of the pairs (pairs). The fastest forced route is the signature engine on the six short rows and F4 on Poseidon2.

| Row | 1 worker | 8 | 16 | 32 |
|---|---|---|---|---|
| `bilinear-4x12-s1@babybear` | 1.010 (1) | 1.004 (3) | 0.932 (3) | 1.016 (3) |
| `mq-full-14-s0@babybear` | 1.006 (1) | 0.942 (3) | 0.945 (3) | 1.002 (3) |
| `mq-dense-20-s20@m31` | 1.032 (1) | 0.978 (3) | 0.985 (3) | 0.981 (3) |
| `mq-full-13-s0@goldilocks` | 0.976 (1) | 0.995 (3) | 0.968 (3) | 1.076 (3) |
| `mq-dense-20-s20@gf31` | 1.006 (1) | 1.000 (3) | 1.027 (3) | 1.053 (3) |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 1.053 (1) | 1.000 (3) | 0.990 (3) | 1.019 (3) |
| `poseidon2-rf2-rp3-s0@goldilocks` | not on the panel | 1.002 (1) | 0.985 (1) | 1.009 (3) |

The largest is 1.076 (`mq-full-13` at 32 workers; pairs 1.076, 1.079, 0.962), under 1.10. On the six short rows the dispatcher takes the signature route, as it did at Z0, so a ratio there is one route read twice and its spread is the lane's noise.

The dispatcher's call, median seconds:

| Row | 1 | 8 | 16 | 32 | Route |
|---|--:|--:|--:|--:|---|
| `bilinear-4x12-s1@babybear` | 77.8 | 37.2 | 31.1 | 31.5 | `Signature` |
| `mq-full-14-s0@babybear` | 277.4 | 54.5 | 29.0 | 19.5 | `Signature` |
| `mq-dense-20-s20@m31` | 131.3 | 25.2 | 19.0 | 13.4 | `Signature` |
| `mq-full-13-s0@goldilocks` | 134.4 | 18.2 | 10.8 | 6.4 | `Signature` |
| `mq-dense-20-s20@gf31` | 414.5 | 57.4 | 33.1 | 22.0 | `Signature` |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 488.6 | 64.4 | 35.3 | 20.0 | `Signature` |
| `poseidon2-rf2-rp3-s0@goldilocks` | – | 315.2 | 182.4 | 119.7 | `Shipping(SparseHighDegree)` |

**Poseidon2 R_P = 3.** At Z0 the dispatcher took 538.3 s at 32 workers and 627.5 s at 16 (package A's single reads): it started the signature engine and abandoned it. With `sparse_high_degree` it never starts it: 119.7 s at 32 against 121.0 s for forced F4, 182.4 s at 16 against 185.2 s, 315.2 s at 8 against 314.7 s. The forced signature route and the candidate with the three rules cleared were both still running at 16 workers when their 390 s job wall ended.

**MinRank d = 3, q = 8** (#1784's team cap, merged in #1796 and in Z0): on the caller's team at every count, within 1.000–1.053 of the forced signature route. Its scaling from 8 to 32 workers is 3.2×.

**Forced F4 on the six short rows** finished inside its bound on one cell of 24, at twice the dispatcher's call:

| Workers | Bound (s) | Dispatcher's slowest call (s) | Finished inside the bound |
|--:|--:|--:|---|
| 1 | 150 on the three rows the dispatcher finished in 78–134 s, 540 on the three it finished in 277–489 s | 134.4 and 488.6 | 0 of 6 |
| 8 | 130 | 64.4 | 0 of 6 |
| 16 | 70 | 35.3 | 0 of 6 |
| 32 (rebased candidate, §5) | 70 | 31.5 | 1 of 6: `bilinear-4x12-s1` in 61.5 s, 2.04× of the dispatcher's 30.2 s in the same job |

## 3. The guards

Candidate (`8d7c24db`) ÷ Z0 on the library call, paired, at 1 and 8 workers, three pairs a cell:

| Field | Cells | Pairs | Median of the cells' medians | Largest cell median | Cells over 1.02 | Digests |
|---|--:|--:|--:|---|--:|---|
| Baby Bear (13 rows) | 26 | 78 | 0.996 | 1.017 (`gen-chandrasekhar-h-14`, 1 worker, 56 s) | 0 | equal on every row |
| 2⁶⁴ − 59 (11 rows) | 22 | 66 | 1.001 | 1.027 (`gen-chandrasekhar-h-12`, 8 workers, 1.5 s) | 1 | equal on every row |

The one cell over 1.02 was read again with twelve pairs: median 1.003, pairs from 0.934 to 1.042. Its first three pairs (1.023, 1.039, 1.027) were inside that spread; the row takes 1.5 s and the lane was shared. No guard row is slower than 1.02× of Z0.

## 4. Ceiling only, and equality

With only the ceiling and the wall stated, all seven panel rows completed at 16 workers on the route of §2 with the digest of §2: 30.9, 28.9, 16.6, 9.7, 31.8, 33.1 and 172.9 s in the table's order. No row stopped.

The equality corpus on `8d7c24db`, optimized (`cargo nextest run --cargo-profile ci-release --run-ignored=all`): the quick and the nightly corpus pass with the row-sized rules on beside off and with adaptive beside conventional (5 tests; the hand-run laptop sweep is not part of the gate and was stopped at nextest's 20-minute limit). Every panel and guard digest above is also Z0's.

## 5. On `main` after #1852 and #1857

#1846's commit applies to `main` at `e32594ca` without conflict (`91b9929f`). The dispatcher beside the forced signature route on the three rows the two merges can reach, three pairs a cell:

| Row | 8: ratio | 8: call (s) | 16: ratio | 16: call (s) | 32 |
|---|---|--:|---|--:|---|
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 1.003 | 64.4 | 1.000 | 33.1 | 0.993 (1 pair; 18.9 s) |
| `bilinear-4x12-s1@babybear` | 0.999 | 37.2 | 1.004 | 31.0 | 0.979 (1 pair; 30.2 s) |
| `mq-dense-20-s20@gf31` | 1.004 | 57.6 | 1.000 | 31.7 | 0.988 (1 pair; 20.4 s) |

The routes, the digests and the seconds are those of §2: the bilinear scan costs nothing that shows, and #1852's lane does not change this GF(31) row's call. The 32-worker job also carried forced F4 on the six short rows (§2's last table).

**The guards on `91b9929f`**, against the Z0 binary: all 48 cells, 187 pairs, no cell's median over 1.02, the largest 1.015 (`noon-9@w59` at one worker, 16 pairs). The first pass was one pair a cell at Baby Bear and three at 2⁶⁴ − 59, and five short cells read over 1.02 on it (1.037–1.044). Each was read again with 6 to 12 pairs and reads 1.004–1.009; a three-arm job with the candidate before the merges beside it put both candidates at 1.000–1.004 of Z0 on the 2⁶⁴ − 59 rows. A single pair on a row under 10 s spreads from 0.93 to 1.09 on these lanes, which is why one or three pairs do not decide a 1.02 bound and the re-reads do.

## 6. Verdict against the gate

| Gate (§6 of the plan) | Result | Deciding figure |
|---|---|---|
| Dispatcher within 1.10× of the fastest forced route on every panel row at every count | met | largest 1.076 (`mq-full-13` at 32); forced F4 finished inside its bound on 1 of 24 short-row cells, at 2.04× of the dispatcher |
| Every equality-corpus digest unchanged | met | 5 of 5 corpus tests; panel and guard digests equal Z0's |
| No M40 guard row slower than 1.02× of Z0 | met | 48 cells on each candidate: largest median 1.017 before the merges (248 pairs), 1.015 after (187 pairs) |
| With only a ceiling stated, every rung that completes under the tier's limits completes or stops typed | met on the panel | 7 of 7 complete |
| #1784's team cap on MinRank d = 3, q = 8 | met | 1.000–1.053 of the forced signature route at 1–32 workers |

`sparse_high_degree` was read on Poseidon2 only. It is a Poseidon2 rule until a second family of degree ≥ 5 and density under 1% is read; §7 of the rules' note asked for that statement or the family.

## 7. Limits

- Dev mode beside other sessions, three pairs a cell (one at one worker and on Poseidon2 at 8 and 16): bounds against a gate, not speed claims.
- The 32-worker cells of §2 are on `8d7c24db`. On the rebased candidate the 32-worker read is one pair on three rows and the forced-F4 bound; the 8- and 16-worker cells of the other four rows were not read again, since neither merge reaches them.
- One attempt was flagged by dev mode's sibling rule (forced F4 on `mq-full-14` at 32, a cell read only as *did not finish*).
- A first job with forced arms under walls of 1.3× Z0 was cancelled after eight attempts when forced F4 ran past them; its six completed attempts are in the records.
- The ceiling-only cells are the panel's rows, not package A's ladders above them; the ladders' selected-tier rungs were not run here.
- Forced F4 is bounded, not timed. A bound of about twice the dispatcher's call says F4 is not the fastest route; it does not say by how much.
