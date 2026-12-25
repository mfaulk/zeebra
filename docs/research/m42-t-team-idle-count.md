# M42 T: what bounds 32 workers, counted, and a team for the pair loop (#1806)

**Verdict:** adopted: `pairs_team` is on by default ([`m43-k-adoption.md`](m43-k-adoption.md)). When written: the go rule is met, the build is merged off by default, and its default is deferred to #1874. Bookkeeping, one thread at every worker count, holds 31%, 29% and 46% of the 32-worker call on three workstation rows. The build, `SignatureTuning::pairs_team`, is merged off by default: at 32 workers it gives 1.33× on bilinear 4×12, 1.15× on planted dense MQ-20 at 2³¹ − 1 and 1.09× at GF(31), against an adoption bar of 1.10× on those rows. The third row is under the bar, the guards were not read, and one rejection count is not yet exact, so no default changes. What is left on one thread is named (§7) and filed as #1874.
**Status:** done, 2026-12-10. The idle-time instrument (#1798) is retired with this note (§9).
**Measured at:** the count at Zeebra `9b409cbc` (`main` after #1846, so package R's three row-sized rules are the default), `m34_matrix` built `--release --locked --features research-team-idle`. The build's reads at `d3a2bfdb` (tag `measured/1806-pairs-team`) and, for the first experiment, `b4ce22a9` (tag `measured/1806-pairs-team-first`), built `--release --locked --features research-sigf4`; both arms of every ratio are one binary. Every build from a `git archive` of its commit in an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1. Threadripper PRO 5995WX (64 cores, 8 CCDs, 502 GB), 2026-12-10, every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. **Dev mode beside other sessions** (load 6–60): a share is a ratio inside one attempt and a speed ratio is paired by repetition inside one job on one lane; absolute seconds are not quiet-box figures.
**Records:** [`research/1806-team-idle/`](../../research/1806-team-idle/README.md).
**Issue:** #1806, with #1798's instrument ([`m42-t-idle-time-instrument.md`](m42-t-idle-time-instrument.md)) and #1734.

## 1. What was read

The instrument's specification ([`m42-t-idle-time-instrument.md`](m42-t-idle-time-instrument.md) §5), on package A's rows, records, limits and command line (`research/1804-z0/`, job `19d1c3b42b95`):

- **Rows.** The six workstation rows of package A's panel on which the signature route is the default's route: the issue's four (`bilinear-4x12-s1@babybear`, `mq-full-14-s0@babybear`, `gamba-minrank_d_3_p_2_q_8_r_2-15`, `mq-full-13-s0@goldilocks`) and the two planted dense MQ-20 rows (`mq-dense-20-s20@m31`, `mq-dense-20-s20@gf31`). The row set was fixed before any attempt ran. The seventh panel row, Poseidon2 R_P = 3, takes conventional F4 since #1846 and has no signature team to count.
- **Arms.** `--engine sig --team-idle` at 8, 16 and 32 workers, two attempts a cell; and `--engine adaptive --team-idle` at 32 workers on every row, two attempts, so the count is also of the route the default takes.
- **Placement.** 8 workers on CPUs 40–47, 16 on 40–55, 32 on 8–39. Package A's selected-tier job held CCDs 1–4 until it ended, so the 32-worker cells ran after it.

All 48 attempts completed, none flagged by dev mode's rules, each row with one basis digest. The instrument's check, (busy + spinning waits) ÷ process CPU, is 1.01–1.02 in all 18 cells. The tables read the lower-median attempt of a cell.

**Under the dispatcher the count is the same.** At 32 workers it takes the signature route on all six rows with a team of 32, and its shares are within two points of the forced route's on every row ([`adaptive-tables.md`](../../research/1806-team-idle/adaptive-tables.md)).

## 2. The count

Thread-seconds are the call's wall times its workers; busy is what no mark counted as idle.

| Row | Call s at 8 / 16 / 32 | 32 ÷ 8 | Busy share at 8 / 16 / 32 | Idle at 32: empty seats / every wait |
|---|---|--:|---|---|
| `bilinear-4x12-s1@babybear` | 41.10 / 30.88 / 30.23 | 0.74 | 0.42 / 0.26 / 0.17 | 77% / 6% |
| `mq-dense-20-s20@m31` | 28.54 / 16.56 / 12.91 | 0.45 | 0.77 / 0.61 / 0.45 | 53% / 2% |
| `mq-dense-20-s20@gf31` | 57.60 / 31.78 / 21.11 | 0.37 | 0.90 / 0.81 / 0.67 | 31% / 3% |
| `mq-full-14-s0@babybear` | 56.73 / 28.26 / 19.63 | 0.35 | 0.91 / 0.82 / 0.70 | 20% / 9% |
| `mq-full-13-s0@goldilocks` | 18.66 / 9.65 / 6.33 | 0.34 | 0.95 / 0.90 / 0.81 | 9% / 10% |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 64.15 / 33.13 / 19.75 | 0.31 | 0.97 / 0.93 / 0.86 | 6% / 8% |

On the three rows that scale worst, the idle thread-seconds are empty seats: a stage ran on the calling thread and no other thread existed. Waits of threads that did exist (for work, at the barrier, on an earlier target's row) are 2–10% of any call.

**The two largest one-thread terms at 32 workers**, in seconds and as a share of the call. The ranking by idle-seat seconds, which also counts a team stage whose workers wait on each other, names the same first term on every row.

| Row | All one-thread | First | Second |
|---|--:|---|---|
| `bilinear-4x12-s1@babybear` | 82% | `serial_pass` 12.57 (42%) | `bookkeeping` 9.41 (31%) |
| `mq-dense-20-s20@m31` | 56% | `bookkeeping` 5.99 (46%) | `setup` 0.53 (4%) |
| `mq-dense-20-s20@gf31` | 33% | `bookkeeping` 6.20 (29%) | `settle` 0.32 (2%) |
| `mq-full-14-s0@babybear` | 26% | `setup` 2.46 (13%) | `symbolic` 1.10 (6%) |
| `mq-full-13-s0@goldilocks` | 14% | `symbolic` 0.34 (5%) | `interreduction` 0.16 (2%) |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 11% | `symbolic` 1.13 (6%) | `settle` 0.31 (2%) |

Bookkeeping's seconds do not move with the worker count (5.99 s at 32 workers and 6.29 s at 8 on `mq-dense-20-s20@m31`), so its share grows as the rest of the call shrinks: 22%, 34%, 46% there, and 10%, 18%, 29% at GF(31). Of the stage, insertion is 5.66 s and selection 0.34 s on that row; 8.39 s and 1.02 s on the bilinear row.

## 3. The go rule

Plan §6: one term holds at least 20% of the 32-worker call on two workstation rows.

**Met, by one-thread seconds.** `bookkeeping` is listed with three rows: `bilinear-4x12-s1@babybear` (31%), `mq-dense-20-s20@gf31` (29%) and `mq-dense-20-s20@m31` (46%). Both attempts of each cell agree to a point (31.1 and 31.2; 29.3 and 29.3; 46.4 and 46.4). `serial_pass` is listed with the bilinear row alone.

**The rule turns on which rows are counted, and this note counts six.** The issue names four rows for the count, package C's. On those four, bookkeeping holds a fifth of the call on one, bilinear 4×12, as it did at M41 ([`m41-c-stage-table.md`](m41-c-stage-table.md) §9), and the rule would fail as it did then. The plan's rule says *workstation rows*, and the two planted MQ-20 rows are workstation rows by the plan's definition (125.9 s and 375.4 s at one worker at Z0, [`m42-a-z0.md`](m42-a-z0.md) §5) and are on package A's panel. They were added before any read. A reader who holds the rule to the issue's four rows should read §5–§7 as a build entered on one row's evidence.

## 4. The terms that did not pass

- **Bilinear's serial pass** is the largest term of any row, 12.57 s and 42% of the call, and it is one row. As the issue says, it is recorded and handed to #1224.
- **`setup` on dense MQ-14**, 2.46 s and 13% of the call at 32 workers (5% at 8), is the largest term on the rows that scale. It is under the rule's 20% and holds on one row.
- **The symbolic stage's remainder** is 5–6% of the call on the three rows where it is first or second. M41's table had it as the first one-thread stage at 64 workers; at 32 it is not a fifth of anything.
- **Waits inside the team's stages** are small at 32 workers: the cascade's targets waiting on each other are 2% of the bilinear call's thread-seconds and at most 1% elsewhere.

## 5. The build

`SignatureTuning::pairs_team`, off by default (`src/grobner/sigf4/pairs_team.rs`; [the guide](../guide/f4.md)).

Insertion is the pair loop: each new element visits every older one, and for each pair asks the syzygy store whether the pair's signature is covered and inserts the pair's Koszul signature. #1638 counted it ([`1638-serial-stage-census.md`](1638-serial-stage-census.md) §4): the pair's arithmetic is a function of two elements, the store is the only shared thing, and most queries are answered by the store as it stood before the batch's insertion began.

The build uses one fact about the store: **a stored signature is dropped only for a divisor of it.** So what the store covers at some moment stays covered, and what it does not cover can later be covered only by an entry added since.

1. The batch's new elements are ranked and enrolled in the basis first, in order. A pair loop reads nothing that enrolling a later element changes.
2. A block of sixteen elements is read on the team against the store as the block began: every pair is built, its signature asked, and for a pair left open the store is also asked whether it covers the Koszul signature and whether that signature divides anything stored.
3. The calling thread settles the open pairs in the serial loop's order. A query reads only the entries the block has added (`SyzygyStore::covering_in_round`), an insert the store already covered is refused without a call, and an insert that divided nothing sweeps only the block's entries.

The queue (order and content), the store (entry for entry), every batch and the basis are the serial loop's; tests hold that on eight systems at 2 to 8 workers with blocks of three elements. Every count is the serial loop's except two kinds: the lengths of the store's scans, and the split of creation-time rejections between Koszul and zero-row entries. A pair covered as its block began is counted by that entry's source; if an insert of the same block dropped that entry first, the serial loop names another. The sum is exact.

**The census behind the design** (development read, `mq-dense-20-s20@m31` at `9b409cbc` with `research-stage-census`, 8 workers, unpinned): 5,175 elements, 13.4 M pairs, 8.1 M queries of which 83.9% were covered before their batch's insertion began and 0.1% in the round, 6.6 M inserts of which 86.6% were covered before. The pair loop is 5.86 s of the stage and the store's calls 4.88 s of that, of which the 703,590 inserts that are kept take 3.68 s.

## 6. The pinned read

`--engine adaptive`, the default route, with and without `--pairs-team`, one binary, arm order rotated, paired by repetition. A ratio is `on` ÷ `off`, median of the pairs with its 95% interval; the last column is its inverse.

**At 32 workers, `d3a2bfdb`, CPUs 8–39:**

| Row | Pairs | `off` s | `on` s | `on` ÷ `off` | Speedup |
|---|--:|--:|--:|---|--:|
| `bilinear-4x12-s1@babybear` | 9 | 31.03 | 23.19 | 0.753 [0.735, 0.778] | 1.33× |
| `mq-dense-20-s20@m31` | 9 | 13.04 | 11.60 | 0.872 [0.851, 0.918] | 1.15× |
| `mq-dense-20-s20@gf31` | 9 | 20.92 | 18.89 | 0.920 [0.882, 0.938] | 1.09× |
| `mq-full-14-s0@babybear` | 3 | 18.81 | 18.60 | 0.990 [0.973, 0.992] | 1.01× |
| `mq-full-13-s0@goldilocks` | 3 | 5.82 | 5.90 | 1.001 [0.997, 1.042] | 1.00× |
| `gamba-minrank_d_3_p_2_q_8_r_2-15` | 3 | 18.82 | 18.89 | 1.001 [0.964, 1.017] | 1.00× |

All 72 attempts completed unflagged, each row with the digest of the count. Peak RSS is the same in both arms on every row (1.27, 1.54, 0.86, 10.07, 2.79 and 4.67 GiB).

- **Against the adoption bar** (at least 1.10× on the 32-worker call on the rows the term holds): bilinear and MQ-20 at 2³¹ − 1 are over it by their medians, and the second's interval reaches down to 1.09×. MQ-20 at GF(31) is under it, 1.09× with an interval of 1.07–1.13×.
- **Against the speed-claim rule** (nine clean pairs, the interval's lower end above 1.00): held on all three rows. `mq-dense-20-s20@m31` was the development row (§5's census and §7's profile are on it); the bilinear row and the GF(31) row were first read with the build in this job.
- **The rows whose bookkeeping is small are not moved**, at three pairs a row, which is a single read.

**At 16 workers, CPUs 40–55, three pairs a row** (a single read): 0.797 on bilinear, 0.893 on MQ-20 at 2³¹ − 1, 1.003 at GF(31), 0.963–0.970 on the other three, with intervals that reach 1.06–1.09 on two of them. The first experiment (`b4ce22a9`, blocks of about fifty elements) read 0.783, 0.925 and 0.953 on the first three at 16 workers; it was not read at 32.

## 7. Verdict, and what is left on one thread

**The default is deferred.** Three reasons, any one of which is enough:

1. **One of the three rows is under the bar.** 1.09× on `mq-dense-20-s20@gf31`.
2. **The guards against Z0 were not read.** The switch does nothing at one worker, but at 8 a block of a small basis either pays a team's spawns or stays on the calling thread, and M40's 24 guard rows are where that would show.
3. **One count is not exact** (§5). `assert_pairs_match_reference` compares the split this build only keeps the sum of, so the switch cannot be a default until it is.

**The remainder is the store's own compaction.** A profile of `d3a2bfdb` on `mq-dense-20-s20@m31` at 8 workers with the switch on (development read, `perf record -e cycles:u`): `SyzygyStore::admit` is the calling thread's largest signature-engine symbol at 2.8% of the process, where the team's reads (`pairs_team::read` and `covering_masked`) are 1.6% spread over the workers and `covering_in_round` is 0.02%. The bookkeeping clock agrees: 6.19 s with the switch off, 4.68 s on at 8 workers and 4.84 s at 16. A kept Koszul signature that divides a stored one compacts its whole bucket, one pass with three swaps an entry, and step 3 falls back to that full sweep for every such insert.

**The corrective iteration addressed the wrong term.** The first build's blocks held about fifty elements, and the block's own scans grow with the square of the block, so the second build took sixteen. The profile above was read after it: those scans are 0.02%. The smaller block is not worse at 16 workers on the two rows where it could matter (0.797 against 0.783, 0.893 against 0.925), and it spawns three times the teams. #1874 re-reads the block size.

Package T's budget is one initial experiment and one corrective iteration (plan §8), and both are spent. #1874 is the build that follows: drops inside a block as marks in a per-bucket bitset with one compaction a block, and the same bitset makes the rejection split exact.

On #1734 (bookkeeping on the team, M41 package B): this is that build behind its switch, and #1874 is what remains of it.

## 8. Bench time

Seven `tools/bench-job` jobs, 192 attempts, 6,563 s of child wall: **1 h 49 min of package T's 4 hours.** The count is 1,933 s (48 attempts), the first experiment's 16-worker read 1,401 s, the second build's reads 3,229 s. From the first attempt to the last the session spans 15:31–17:27, of which the 32-worker count waited an hour for package A's job to end while the 8- and 16-worker cells and the first experiment ran on CCDs 5–6. The reservation of CCDs 1–6 was inherited from package R's read and released at 17:27 with no job running or queued. Unpinned development reads beside these (one census, three clock reads, one profile) took no reserved CPU.

Four builds exceeded the ten-minute budget beside other sessions' compiles: the instrumented `m34_matrix` with two more examples 12 min 52 s, the census binary 10 min 55 s, and the two timing binaries 10 min 53 s and 12 min 52 s.

## 9. The instrument is retired

`sigf4::team_idle`, its marks in the signature route's stages and in `util::team`, the `research-team-idle` feature, `m34_matrix --team-idle`, the nightly set and the guide's section leave `main` with this note's pull request (#1873). The last commit that carries them is `d3a2bfdb` (tag `measured/1806-pairs-team`), which also carries the build; on `main`, the parent of #1873's merge. `research/1798-team-idle/table.py` and its test stay, since they read committed records. #1874's read does not need the instrument: its gate is a call time, and the bookkeeping clock is in every `--stages` reply.

## Instrument retired

The research features this note names (`research-stage-census`) left the tree in #1303. `6f22e1e7`
is the last commit that carried it; build from there to rerun a figure that needs one.
