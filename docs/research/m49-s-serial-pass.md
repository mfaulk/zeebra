# M49 S: #2725's read against Z0, the guards, and the tail left at 32 workers (#2757)

**Verdict:** reference. #2725 (the serial pass's per-row conversions and frees on the team, PR #2733) passes every guard and reads level with Z0. Held-out bilinear 4×12 at BabyBear is 0.998 [0.990, 1.003] of Z0 at 8 workers (5 pairs) and 0.986 [0.984, 0.989] at 32 (3 pairs), against the census's projection of 0.932 of Z0. The M49 targets are 0.96 and 0.85 of Z0, and #2725 does not reach them. The guard screen passes all 72 cells, with geometric means 0.990, 0.989 and 0.991 at 1, 8 and 32 workers against the limit of 1.01. On top of #2725, the ranked pass's tail-alone wall at 32 workers is 1.43 s of a 9.49 s instrumented call (15%), which the M48 census had taken as the column-local guard's ceiling. It is not one: #2758's development A/B, on its own records, reads the guard at 0.891 of #2725 at 8 workers and about 0.77 at 32 (§3), more than the tail-alone wall, because the refused heads also hold workers waiting while more than one thread computes.
**Status:** M49 package S, #2757, 2027-01-01.
**Measured at:** Z0 `8e34a8d0542903af8c7d6d39fb2be3ebd24477b1` (tag `v0.13.0`, `research/2752-baseline/build-z0.json`, `m34_matrix` `59cf4c56…e2f4`); `cand` `2b87c3b9a826ff0065e6c417714a77b77ddcb7bf` (#2725's merge, `research/2757-serial-pass/build-cand.json`, `7711dfce…aca8`); the census binary, `cand` plus #2627's instrument (`build-census.json`, `5803edd3…e962`). Every binary is a `--release --locked` build, with `CARGO_INCREMENTAL=0`, from a `git archive` of its commit into an empty target directory. Bench host (Threadripper PRO 5995WX), `tools/bench-job` on CPUs 8–39, 2027-01-01 16:14Z–18:38Z.
**Issue:** #2757; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 S; census [`m48-s-census.md`](m48-s-census.md); baseline [`m49-a-baseline.md`](m49-a-baseline.md). Records, manifests and tables: [`research/2757-serial-pass/`](../../research/2757-serial-pass/README.md).

## 1. The A/B

Both arms were built with no flag. This is development mode: a paired ratio of the engine's `call_ns` with its bootstrap interval, the arms rotated within each repetition.

| Row | Workers | Pairs | Z0 (s) | `cand` (s) | `cand` ÷ Z0 [95%] | Peak ratio (median / worst) |
|---|--:|--:|--:|--:|--:|--:|
| held-out `bilinear-4x12-s8014@babybear` | 8 | 5 | 15.183 | 15.214 | 0.998 [0.990, 1.003] | 1.040 / 1.046 |
| held-out `bilinear-4x12-s8014@babybear` | 32 | 3 | 9.019 | 8.916 | 0.986 [0.984, 0.989] | 1.001 / 1.006 |
| the panel's seed `bilinear-4x12-s1@babybear` | 32 | 3 | 8.971 | 8.939 | 0.996 [0.984, 1.000] | 1.007 / 1.007 |
| `bilinear-8x8-s1@babybear` | 32 | 1 | 451.8 | 451.3 | 0.999 | 1.021 |

- **Answers:** every row returned one basis digest across both arms and all clean attempts.
- **Peak:** within the S gates, at most 1.10 for the median and 1.25 for the worst pair.
- **Against the projection:** the census projected #2725 at 0.824 of 0.12.0, which is 0.932 of Z0. That figure counted the whole 0.61 s serial pass as saved at a team 4 wide. On #2725 the serial pass still holds 0.46 s at 32 workers (§3). The call is about 0.10 s under Z0's, where the projection needed about 0.6 s.
- **Clean pairs at 32 workers:** there are fewer than the five declared. Busy SMT siblings of CPUs 32–39 (CPUs 96–103) flagged 22 of the 50 attempts, in the first read and the re-read alike. The drain confines the user session's slices but not `system.slice` or Docker containers (`tools/bench-reserve.sh`, header). The three clean pairs agree within 0.5%.

## 2. The guards

The guard screen is `tools/guard_protocol.py manifest screen`: Z0 against `cand`, default links, M40's 24 rows at 1, 8 and 32 workers, three pairs a cell, in publication mode. Off-median bench clocks left 7 cells short. They were re-read two repetitions each, in a job committed before it ran (`screen-reread`). The gate then reads all 72 cells against Z0's floor (`research/2752-baseline/floor.json`):

| Workers | Cells | Pass | Geometric mean of `cand` ÷ Z0 | Limit |
|--:|--:|--:|--:|--:|
| 1 | 24 | 24 | 0.9901 | 1.01 |
| 8 | 24 | 24 | 0.9894 | 1.01 |
| 32 | 24 | 24 | 0.9913 | 1.01 |

No cell went to a layout read. The widest single cell is `babybear/gen-chandrasekhar-h-12` at 1 worker, 1.010 [1.007, 1.166]. It passes as a screen cell.

## 3. What is left at 32 workers

This is #2627's census re-applied to `cand` (`l412`, then `l412-reread`): held-out 4×12 at 32 workers, with arms `z0`, `base` (= `cand`), `idle` and `levels`. The same SMT-sibling load flagged 19 of its 24 attempts. The table is therefore the one clean `levels` attempt, read as shares of its wall. An armed arm's `call_ns` is not a timing. The clean `idle` ÷ `base` and `levels` ÷ `base` are 1.014 and 1.024, one attempt each.

| Stage | Wall (s) | Share | One thread computing (s) | M48's census on 0.12.0 (s) |
|---|--:|--:|--:|--:|
| select | 0.33 | 3.4% | 0.24 | 1.05 |
| symbolic | 1.02 | 10.7% | 0.73 | 0.71 (one thread) |
| setup | 0.22 | 2.3% | 0.05 | 0.68 |
| phase A | 2.42 | 25.4% | 0.02 | |
| ranked pass | 3.45 | 36.3% | 1.43 | 1.34 |
| serial pass | 0.46 | 4.9% | 0.45 | 0.61–0.83 |
| insert | 1.36 | 14.3% | 0.76 | 0.74 (one thread) |
| interreduction and other | 0.24 | 2.5% | 0.04 | |
| **call** | 9.49 | | **3.73 (39%)** | 5.44 of 10.59 (51%) |

- **Select, setup and the serial pass:** #2628 took select and setup off the single thread (they are in Z0). #2725 took a quarter off the serial pass. What stays serial there is the settle in signature order.
- **The ranked pass:** the largest one-thread stage. Its one thread is a worker in a row's tail for 1.38 of its 1.43 s. Beside it, the other workers wait 36.39 thread-seconds for finished rows, 35.67 of those behind a head the second lane's guard does not serve them. This is the census's §3 picture on 0.12.0 again, slightly larger.
- **Not a ceiling for #2758.** If the whole tail-alone wall went, the call would fall by 15.1%: 7.57 s on `cand`'s 8.916 s, 0.840 of Z0. The M48 census called that the column-local guard's ceiling. #2758's own development A/B (`research/2758-column-guard/`, job `feadd35e4c1d`, `cand` ÷ `main` at #2725) reads the guard at 13.40 s against 15.05 s at 8 workers, 0.891 over four clean pairs. At 32 workers it reads about 7.1 s against 8.8–9.3 s, near 0.77, but the same sibling load flagged every attempt there, so that figure is not a sample. One basis digest holds across its arms. Both exceed the tail-alone wall. The 36.39 thread-seconds of finished-row waits are spread across the pass, and most of them sit beside more than one computing thread: serving refused heads shortens the stretches with 2 to 31 threads computing as well as the one-thread tail. The gate read of 0.85 of Z0 is #2758's, against Z0, with clean pairs.

## 4. Limits

- The 32-worker A/B has three clean pairs per row, and 8×8 has one. The census holds one clean instrumented attempt, with no clean `z0` attempt beside it. The A/B conclusion, level with Z0, does not rest on the census. The stage shares in §3 rest on one attempt.
- The SMT-sibling load came from outside the fenced slices. A read that needs every 32-worker attempt clean needs a quieter box or a whole-box window.
- Package S's P620 time: 1.46 h of child wall for this read (A/B 0.68, screen 0.71, census 0.07), plus #2758's development job.
