# M43 N: the signature call by stage at 32 workers on the default routes (#1898)

**Verdict:** pending: declared, not yet read.
**Status:** M43 package N, bench-host stage, declared 2026-12-13. The laptop stage is [`1898-remainder-attribution.md`](1898-remainder-attribution.md); this note is the read its §8 asks for, against the go rule in [`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §6.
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
