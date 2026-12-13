# M43 N: the signature call by stage at 32 workers on the default routes (#1898)

**Verdict:** rejected: no build. On the default routes at 32 workers no term meets package N's go rule on both planted MQ-20 rows, so N ends as an attribution and returns its hours. The nearest are the pair loop's settling (`pairs + criteria`, 14.5% of the call at GF(31) but 9.7% at 2³¹ − 1, against 10%) and elimination's two ends on the calling thread (`setup + settle`, 11.8% and 11.6%, against the 12% the laptop stage set); no single stage reaches 10% at both fields. The remainder is 1.09 s and 1.12 s, 0.17 and 0.16 of Z0's.
**Status:** M43 package N, bench-host stage, read done 2026-12-13. The laptop stage is [`1898-remainder-attribution.md`](1898-remainder-attribution.md); this note is the read its §8 asks for, against the go rule in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
**Measured at:** Zeebra `b49e7e85` (`main` after #2078), `m34_matrix` built `--release --locked` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and no feature in an empty target directory (SHA-256 `c50cee74…`). Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle. The mode of each job is in the records' §0.
**Records:** [`research/1898-n-attribution/`](../../research/1898-n-attribution/README.md).
**Issue:** #1898. It is read after packages L ([`m43-l-adoption.md`](m43-l-adoption.md)) and K ([`m43-k-adoption.md`](m43-k-adoption.md)), both adopted, so the routes read here are the defaults.

## 1. Declared before the read

### 1.1 What is read, and with which binary

- **One binary, at its defaults.** `m34_matrix` built from `main` at `b49e7e85`, where the small-prime lane (#2059), the pair loop's team (#2061) and the sparse cubic rule's linear clause (#2078) are on by default. No route flag is passed: what the dispatcher takes is what is read.
- **Two arms.** `stages` adds `--stages`, which reads a clock per store query and so attributes time; `wall` is the unstaged call beside it. Both are the binary above.
- **Rows.** Planted dense MQ-20, m = 2n, seed 20: `mq-dense-20-s20@m31` (2³¹ − 1) and `mq-dense-20-s20@gf31` (GF(31)). Records, limits and command line are package A's for each row, through `research/1805-r-adoption/adoption_manifest.py`; the jobs are named in `research/1898-n-attribution/plan.py`.
- **All ten fields of `remainder_stages`** are reported: `remainder`, its parts `criteria`, `pairs`, `selection`, `extraction`, `update`, `other`, and `pairs_team`, `elimination_setup`, `elimination_settle`, which are inside the pair loop and inside elimination.

### 1.2 Jobs

| Job | Workers | Arms | Repetitions | Estimate |
|---|---|---|--:|--:|
| `n-w32` | 32 | `stages`, `wall` | 9 | 8 min |
| `n-w8-w16` | 8, 16 | `stages`, `wall` | 3 | 8 min |
| `n-w1` | 1 | `stages` | 1 | 9 min |

- **Nine attempts an arm at 32 workers**, because two of the terms were projected at their thresholds. Package K's staged arms, Z0's binary with the flags that are now defaults, put `pairs + criteria` at 9.7% and 14.1% of the staged call and `setup + settle` at 11.3% and 11.8%, on three attempts.
- **The 8-, 16- and one-worker cells** say whether a calling-thread stage keeps its seconds as the team grows. They enter no go rule.
- **Mode.** Publication mode is asked for first on every job, the multi-worker ones included (#2066 discounts a job's own workers from the load it reads). A job it refuses is submitted again in dev mode on the reserved CCDs and labelled *pinned beside other sessions*. Arms are rotated inside a repetition.
- **A valid attempt** completes, is not flagged, and returns Z0's basis digest for its row (`0446f601…` at 2³¹ − 1, `ad533735…` at GF(31)). At 8 workers and above its staged arm has a non-zero `pairs_team` clock, which is the team being on.

### 1.3 The go rule, and how each term is judged

Plan §6: a named term holds at least 10% of the 32-worker call on planted MQ-20 at both fields and is not serial by nature. A failed go rule is a reject.

- **A share has two readings, and a term must meet its threshold on both, on both rows.** *Inside*: the median over the staged attempts of stage ÷ that attempt's own call. *Against the call*: the stage's median seconds ÷ the median unstaged call of the same cell. The staged call is longer than the unstaged one by the clock `--stages` adds, so the first reading is the smaller on most stages; a go may not rest on the choice of denominator.
- **Terms, each at 10%:** `criteria`, `pairs`, `selection`, `setup`, `settle`, and `extraction + update + other` together.
- **The laptop stage's two conditional entries**, with the conditions it set ([`1898-remainder-attribution.md`](1898-remainder-attribution.md) §6):
  1. `setup + settle` as one term, elimination's two ends on the calling thread: **12% or more on both rows**. Under that share a build that removes three quarters of it cannot reach the adoption bar of 1.10×.
  2. `pairs + criteria` with the team on, the pair loop's settling: **10% or more on both rows**.
- **Serial by nature** is as the laptop stage read it (its §4): the queue's pushes inside `pairs` and `rank` inside `update`; nothing else.
- **If a term meets the rule** its build is entered, the larger first, at most two, behind a switch that is off by default, and its adoption read is declared in its own note before any attempt of it. **If none does,** package N ends as an attribution and its remaining hours are returned.

### 1.4 Budget

At most 1.0 hour of child wall for this attribution, of package N's 5. The estimates sum to about 25 minutes. Each job's aggregate budget is its estimate plus one attempt's cap (1,860 s). Order: `n-w32`, `n-w8-w16`, `n-w1`; if the hour runs short the one-worker cell goes first, then 8 and 16. At the cap the read stops, and insufficient evidence is *defer*.

## 2. The read

Three jobs, 62 attempts, all complete, none flagged, 0.21 hours of child wall. Full tables: [`shares.md`](../../research/1898-n-attribution/shares.md) and [`tables.md`](../../research/1898-n-attribution/tables.md).

- **All three jobs ran in publication mode**, the 8-, 16- and 32-worker ones included. Each waited on the start conditions for other sessions' compilers and load (about five minutes before `n-w32`) and then ran; none was refused on its own workers' load, which is what #2066 changed. Load on the other CPUs was 0–2 during every attempt.
- **Every attempt is valid** by §1.2: each row returned Z0's digest from both arms at every count, and the staged arm's `pairs_team` clock is 0.21–0.43 s at 8 workers and above and zero at one.
- **`--stages` costs 0.4–1.5% of the call here** (`stages ÷ wall`, paired), so the two readings of a share differ by 0.1–0.3 points and agree on every term.
- The build took 11 min 46 s beside other sessions' compiles, over the ten-minute budget.

### 2.1 32 workers, as a share of the call

Nine attempts an arm. Seconds are medians; the share is *inside* the staged attempt, with the reading *against the unstaged call* in brackets where it differs. `setup` and `settle` are inside elimination and `pairs_team` inside the pair loop; the first six add up to the remainder.

| Stage | GF(31), s | GF(31), share | 2³¹ − 1, s | 2³¹ − 1, share |
|---|--:|--:|--:|--:|
| `criteria` | 0.558 | 10.4% | 0.555 | 7.0% (7.1%) |
| `pairs` | 0.220 | 4.1% | 0.214 | 2.7% (2.8%) |
| `selection` | 0.277 | 5.2% | 0.277 | 3.5% (3.6%) |
| `extraction` | 0.016 | 0.3% | 0.054 | 0.7% |
| `update` | 0.004 | 0.1% | 0.004 | 0.1% |
| `other` | 0.009 | 0.2% | 0.013 | 0.2% |
| **Remainder** | **1.093** | **20.3% (20.4%)** | **1.116** | **14.1% (14.4%)** |
| of the pair loop, `pairs_team` | 0.212 | 3.9% (4.0%) | 0.210 | 2.7% |
| `setup` | 0.271 | 5.1% | 0.516 | 6.5% (6.6%) |
| `settle` | 0.358 | 6.7% | 0.392 | 5.0% |
| Symbolic preprocessing | 0.301 | 5.6% | 0.274 | 3.5% |
| Elimination | 3.978 | 74.0% | 6.486 | 82.3% |
| Staged call, s | 5.373 | | 7.871 | |
| **Unstaged call, s** | **5.349** | | **7.768** | |

- **The remainder is 0.17 and 0.16 of Z0's** (6.60 s and 6.80 s in package A's read), the same seconds package K read with Z0's binary under the two flags (1.10 s and 1.13 s).
- **The calls are 5.35 s and 7.77 s**, against Z0's 20.3 s and 13.1 s. Package A's ratios to grobx at 32 workers put grobx at about 5.7 s and 7.8 s on these rows; that is another session's figure and no ratio is claimed here.

### 2.2 With workers

Seconds of each calling-thread stage, medians (one attempt at one worker, three at 8 and 16, nine at 32).

| Stage | GF(31): 1 | 8 | 16 | 32 | 2³¹ − 1: 1 | 8 | 16 | 32 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `criteria` | 5.296 | 0.695 | 0.586 | 0.558 | 5.249 | 0.693 | 0.585 | 0.555 |
| of the pair loop, `pairs_team` | 0 | 0.426 | 0.263 | 0.212 | 0 | 0.424 | 0.264 | 0.210 |
| `pairs` | 0.512 | 0.235 | 0.227 | 0.220 | 0.491 | 0.214 | 0.199 | 0.214 |
| `selection` | 0.274 | 0.279 | 0.283 | 0.277 | 0.267 | 0.278 | 0.273 | 0.277 |
| `setup` | 0.252 | 0.272 | 0.283 | 0.271 | 0.505 | 0.525 | 0.531 | 0.516 |
| `settle` | 0.298 | 0.362 | 0.354 | 0.358 | 0.328 | 0.392 | 0.406 | 0.392 |
| Remainder | 6.112 | 1.232 | 1.125 | 1.093 | 6.084 | 1.255 | 1.128 | 1.116 |
| Call (staged) | 82.25 | 12.72 | 7.91 | 5.37 | 120.77 | 20.10 | 11.72 | 7.87 |

- **At one worker the team is not read** (`pairs_team && workers > 1`), so `criteria` there is the serial store's 5.3 s.
- **The team's step halves from 8 workers to 32** (0.43 → 0.21 s) and the pair loop's calling-thread part is 0.50–0.57 s (`pairs + criteria − pairs_team`: 0.50, 0.55 and 0.57 s at GF(31)).
- **`selection`, `setup` and `settle` keep their seconds** from 8 to 32 workers, within 4%, as the laptop stage assumed.

## 3. The go rule, per term

Thresholds and readings as declared in §1.3. Each cell is *inside* the staged attempt, then *against the unstaged call*; the last column is the range of the first reading over the nine attempts, GF(31) then 2³¹ − 1.

| Term | Threshold | GF(31) | 2³¹ − 1 | Per attempt | By nature? | Verdict |
|---|--:|---|---|---|---|---|
| `criteria` | 10% | 10.4%, 10.4% | 7.0%, 7.1% | 10.2–10.5%; 6.9–7.1% | No | **No-go**: one field only |
| `pairs` | 10% | 4.1%, 4.1% | 2.7%, 2.8% | 4.0–4.3%; 2.5–2.8% | The pushes | **No-go** |
| `selection` | 10% | 5.2%, 5.2% | 3.5%, 3.6% | 5.1–5.5%; 3.5–3.6% | No | **No-go** |
| `setup` | 10% | 5.1%, 5.1% | 6.5%, 6.6% | 4.8–5.3%; 6.1–6.8% | No | **No-go** |
| `settle` | 10% | 6.7%, 6.7% | 5.0%, 5.0% | 6.6–6.8%; 4.9–5.1% | No | **No-go** |
| `extraction + update + other` | 10% | 0.6%, 0.6% | 0.9%, 0.9% | 0.5–0.8%; 0.8–1.0% | `rank` | **No-go** |
| Entry 1: `setup + settle` | 12% | 11.8%, 11.9% | 11.6%, 11.7% | 11.4–11.9%; 10.9–11.8% | No | **No-go**: under 12% on both rows, in every attempt |
| Entry 2: `pairs + criteria` | 10% | 14.5%, 14.6% | 9.7%, 9.9% | 14.3–14.9%; 9.6–9.9% | The pushes | **No-go**: under 10% at 2³¹ − 1, in every attempt |

**No term meets the rule. A failed go rule is a reject: nothing is built.**

Both conditional entries miss by a fraction of a point, and neither miss is noise: no one of the nine staged attempts of a row puts entry 1 at 12% or entry 2 at 10% at 2³¹ − 1, under either reading.

- **Entry 1 is above the plan's 10% and under the laptop stage's 12%.** The plan's package 0 names matrix build and row extraction as two terms, and as two each fails outright (5.1–6.7%). Read as one term at the plan's 10% it would pass on both rows. The 12% was set, before this read, as the share at which a build that removes three quarters of the term reaches the adoption bar; at the measured shares that build gives 1.09–1.10×, and one that removed all of it 1.13×.
- **Entry 2 is K's leftover and fails on one field.** At 2³¹ − 1, removing the whole of `pairs + criteria` from the call would give 1.11×, and the pushes inside it are serial by nature.
- **What decides the two fields apart is elimination**, 4.0 s at GF(31) against 6.5 s at 2³¹ − 1: the calling-thread seconds are the same on both rows, and the shares are larger where the lane makes the rest shorter.

## 4. What this leaves

- **Package N is complete as an attribution** (plan §8: a go rule that fails returns its hours; the laptop stage's §6: "if neither condition holds, N ends as this attribution"). It used 0.21 of its 5 bench hours; the rest are returned.
- **The two designs stay unbuilt** in [`1898-remainder-attribution.md`](1898-remainder-attribution.md) §7. If elimination shortens on these rows (a faster kernel, #1792), both entries' shares rise past their thresholds with no change to their seconds; that is a reason to read this split again then, not a go now.
- **Not read:** what grobx does in its own remainder (#1898's second question); `settle` divided between its row conversion and its store inserts (the laptop stage's inference, §4 there, needs a clock around one call); any family but planted MQ; a held-out seed.
- **One attempt at one worker**, three at 8 and 16: those cells say how the seconds move and enter no rule.
