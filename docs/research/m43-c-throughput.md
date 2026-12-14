# M43 C: the AIR chain basis against grobx on the bench host, by stage and worker count (#1909)

**Verdict:** reference: the laptop stage's verdict stands on the bench host, with its build re-ranked. On `main` at `21b3fe57`, Zeebra's basis call is 16.9 times grobx's on `poseidon2-air-chain-1@babybear` and 29.9 times on `-2` at one worker, and 15.1 and 27.6 times at 32 (three pairs a cell; grobx's default engine, its own clock). Elimination is 0.7–1.6% of the call, so there is no build on elimination throughput or route. Nothing in the call runs on a team: 32 workers take 1.00 and 0.98 of one worker's time. Symbolic preprocessing has fallen to 7–11% of the call since #1937; the pair update is now the largest term (27% and 39%), then the work before the first batch (18% and 15%) and the basis insert (16% and 12%). #1916 stays a go by the rule declared in §1.3, and what is left of it is its last step: the pair update and the term sorts (#1938), not the reducer search.
**Status:** M43 package C, bench-host stage, declared and read 2026-12-14, 0.15 of 1.0 bench-session hours used. §1 is the declaration as committed before any attempt. The laptop stage is [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md); this note is the read its §6 leaves for the bench host.
**Measured at:** Zeebra `21b3fe57` (`main`), `m34_matrix` and `comparand_arm` built `--release --locked` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` and no feature in an empty target directory (SHA-256 `faf72b3c…` and `b0deb0c4…`). grobx 0.202.1 at `0ac297af` through the `grobx-driver` of #1855 (SHA-256 `7e0e18e5…`, §1.1). Threadripper PRO 5995WX (64 cores, 502 GB), CCDs 1–4 reserved (CPUs 8–39), every cell a `tools/bench-job` attempt on whole CCDs with the SMT siblings idle.
**Records:** [`research/1909-c-throughput/`](../../research/1909-c-throughput/README.md).
**Issue:** #1909, M43 package C ([`MILESTONE-PARALLEL-FRONTIER.md`](../MILESTONE-PARALLEL-FRONTIER.md) §4, §8). The build it rules on is #1916.

## 1. Declared before the read

### 1.1 What is read, and with which binaries

- **Rows.** `poseidon2-air-chain-1@babybear` (314 variables) and `poseidon2-air-chain-2@babybear` (612), task `T-GB`. The records, limits and command line are package A's AIR chain job (`b7110f065937`, the discovery tier: 64 GiB), through `research/1805-r-adoption/adoption_manifest.py`, with the solver's wall lowered to 300 s.
- **One Zeebra binary, at its defaults.** `m34_matrix` from `main` at `21b3fe57`, `--engine adaptive`, no route flag. The dispatcher's `sparse_cubic` rule sends both rows to conventional F4 at every count ([`m43-r-adoption.md`](m43-r-adoption.md) §2.2); the reply's `route` is checked. This tree holds the wide-N changes made since the laptop stage: #1936 (one lcm per old element in the pair update), #1937 (the reducer search's support mask), #1935 (conventional F4's remainder clocks) and R's flip #2078.
- **Two Zeebra arms.** `stages` adds `--stages` and attributes time: the named stages and the ten fields of `remainder_stages`. `wall` is the unstaged call beside it, and is the numerator of every ratio to grobx.
- **grobx.** `comparand_arm --arm grobx` from the same build, under the same tier, with `order: grevlex`, `mode: raw`, `exact_reduction: true`: grobx's default engine (`echelon` and `signatures` on), the laptop note's *grobx default* column. Its *plain F4* arm needs the laptop stage's probe and is not read here.
- **The driver is #1855's build, not M40's pin.** The pinned driver (`9d23bd71…`, M40 package A's build) refuses both rows with `invalid ordered variables` ([`m43-a-z0.md`](m43-a-z0.md) §5): its adapter stops at 128 variables. #1855 removed that check. The driver used is the `--release --locked` build of `tools/external/grobx-driver` at `28f72318` (`7e0e18e5…`, the binary [`1855-grobx-air-chain.md`](1855-grobx-air-chain.md) measured); `git diff 28f72318 origin/main -- tools/external/grobx-driver` is empty. Same grobx, same commit. It was built without M40's `-C target-cpu=x86-64-v3`, so it is not the panel's comparand binary and its times enter no panel table.
- **Clocks.** Zeebra's `call_ns`. grobx's is its engine's `solve_ns`, read from the directory `comparand_arm --work-dir` keeps. The arm's own `call_ns` is the driver's process wall, which holds the read of the input and the basis digest (#2027); it is reported beside the engine clock and enters no ratio.

### 1.2 The job

| Job | Workers | Arms | Repetitions | Estimate |
|---|---|---|--:|--:|
| `c-air` | 1, 8, 32 | `stages`, `wall`, `grobx` | 3 | 25 min |

- **54 attempts**: two rows, three counts, three arms, three repetitions, the arms rotated inside a repetition. The estimate is process wall: each attempt reads its record first (128 MB and 490 MB of JSON), which is outside every clock.
- **Eight workers is read because it is cheap**; 1 and 32 are the counts the read owes.
- **Mode.** Publication mode is asked for first (#2066). If it is refused the job is submitted again in dev mode on the reserved CCDs and labelled *pinned beside other sessions*.
- **A valid attempt** completes and is not flagged. A Zeebra attempt reports conventional F4 as its route and the same basis digest as every other Zeebra attempt of its row. A grobx attempt has outcome `completed` and an engine clock. Where both sides report a `reduced-basis-v1` digest they are compared.
- **The plan as code:** [`research/1909-c-throughput/plan.py`](../../research/1909-c-throughput/plan.py).

### 1.3 What is reported, and how the verdict is read

- **Zeebra ÷ grobx** on each row at each count: the median of the per-repetition ratios, `wall`'s `call_ns` over grobx's `solve_ns`. Three pairs a cell, so a ratio is a read against the bounds below and not a speed claim.
- **Stage shares** of the staged call, as the median over attempts of stage ÷ that attempt's call: symbolic preprocessing, construction, elimination, extraction, interreduction, and the remainder's fields.
- **The change since the laptop read.** The laptop figures are a different machine and tree (`d048561f`, an M4 Pro), so only quotients are compared: Zeebra ÷ grobx default at one worker (32 and 74 there) and each stage's share (symbolic 24% and 40%; elimination 1.0% and 0.4%; not in a stage clock 60% and 50%).
- **The verdict has two parts**, each judged on both rows at every count read:
  1. *No build on elimination throughput or route* stands if elimination is under 10% of the staged call.
  2. *The wide-N bookkeeping build (#1916) stays a go* if Zeebra ÷ grobx is 10 or more at one worker and the stages that are bookkeeping (symbolic preprocessing and the remainder) hold half the staged call or more. If the ratio is under 10 on both rows, #1916's remaining steps are a no-go as a milestone build and return to the backlog. Anything between is *defer*.

### 1.4 Budget

1.0 hour of child wall, hard: package C's whole allotment (plan §8). The job's aggregate cap is 2,400 s. If the cap cuts it, the cells cut are not read, and `c-air-w1-w32` (1 and 32 workers only) is entered only if 25 minutes remain. One job and at most one corrective; at the cap the read stops and insufficient evidence is *defer*.

## 2. The read

One job (`74ff5ae05576`), 54 attempts, all complete, none flagged, 0.15 hours of child wall. Full tables: [`shares.md`](../../research/1909-c-throughput/shares.md).

- **Publication mode**, at 1, 8 and 32 workers alike. Load on the other CPUs was 0.1–2.9 during the attempts and no compiler was seen.
- **Every attempt is valid** by §1.2. Each Zeebra attempt reports `Shipping(SparseCubic)` and one digest for its row. grobx completed every attempt, and its `reduced-basis-v1` digest equals Zeebra's on both rows (`4e12d9b7…`, `fb8d35ab…`): 314 and 612 elements.
- **`--stages` costs under the noise here**: staged ÷ unstaged is 0.99–1.04 over the six cells.
- The build took 11 min 40 s beside other sessions' compiles, over the ten-minute budget.

### 2.1 Zeebra ÷ grobx

Seconds are medians of three attempts. The ratio is the median of the three per-repetition ratios, with their range.

| Row | Workers | Zeebra call (s) | grobx engine (s) | Zeebra ÷ grobx | Range | grobx driver process (s) |
|---|--:|--:|--:|--:|---|--:|
| chain 1 (314 variables) | 1 | 1.850 | 0.109 | **16.9** | 15.5–17.3 | 0.296 |
| | 8 | 1.805 | 0.109 | **16.5** | 15.6–16.5 | 0.293 |
| | 32 | 1.854 | 0.125 | **15.1** | 13.4–15.7 | 0.314 |
| chain 2 (612 variables) | 1 | 9.533 | 0.319 | **29.9** | 29.5–30.0 | 0.712 |
| | 8 | 9.194 | 0.305 | **30.2** | 29.2–30.7 | 0.709 |
| | 32 | 9.333 | 0.327 | **27.6** | 27.2–29.2 | 0.729 |

- **Neither side uses its workers.** Zeebra's 32-worker call is 1.00 of its one-worker call on chain 1 and 0.98 on chain 2; its CPU time is 0.99–1.06 of its wall at every count, and `pairs_team` is zero. grobx's engine clock at 32 is 1.15 and 1.03 of its one-worker clock.
- **The last column is not grobx's engine.** It is the driver's whole process as `comparand_arm` clocks it: reading the input and digesting the basis as well as the solve (#2027). Against it the quotients would be 6.3 and 13.4 at one worker. No ratio here uses it.
- **Three pairs a cell**: a read against §1.3's bounds, and no speed claim.

### 2.2 The staged call by stage

Shares of the staged call at one worker and at 32: the median over three attempts of stage ÷ that attempt's call. The remainder is the call less the five named stages, and the rows under it are its parts (#1935).

| Stage | chain 1, 1 w | chain 1, 32 w | chain 2, 1 w | chain 2, 32 w |
|---|--:|--:|--:|--:|
| Symbolic preprocessing | 11.1% | 9.5% | 10.3% | 8.1% |
| Construction | 1.8% | 2.1% | 1.4% | 1.8% |
| Elimination | 1.6% | 1.2% | 0.9% | 0.7% |
| Row extraction | 11.8% | 12.5% | 10.3% | 10.9% |
| Interreduction | 7.1% | 7.1% | 6.0% | 6.2% |
| Remainder | 64.7% | 65.6% | 69.8% | 71.0% |
| – pair update (`pairs`) | 26.8% | 27.3% | 38.7% | 39.0% |
| – before the first batch (`setup`) | 17.8% | 17.8% | 14.5% | 15.0% |
| – basis insert (`update`) | 15.6% | 16.1% | 12.2% | 12.5% |
| – criteria | 2.4% | 2.5% | 3.0% | 3.1% |
| – selection and other | 1.9% | 1.9% | 1.3% | 1.4% |

- **Seconds at one worker:** the pair update is 0.52 s of chain 1's 1.89 s staged call and 3.64 s of chain 2's 9.40 s; symbolic preprocessing is 0.21 s and 0.97 s; elimination is 0.030 s and 0.079 s.
- **The shares do not move with the worker count**, apart from symbolic preprocessing, which is 0.04 s shorter on chain 1 and 0.24–0.29 s shorter on chain 2 at 8 and 32 workers than at one.
- **From chain 1 to chain 2** the call grows 5.2× and the pair update 7.0×, on twice the work at twice the width. grobx's clock grows 2.9×.

## 3. What moved since the laptop read

The laptop stage read `d048561f` on an M4 Pro; this is `21b3fe57` on the bench host. The machine and the tree changed together, so the two columns are not a before and after.

| At one worker | Laptop, chain 1 | Bench, chain 1 | Laptop, chain 2 | Bench, chain 2 |
|---|--:|--:|--:|--:|
| Zeebra ÷ grobx default | 32 | 16.9 | 74 | 29.9 |
| Zeebra call (s) | 2.066 | 1.850 | 14.69 | 9.533 |
| grobx default (s) | 0.064 | 0.109 | 0.199 | 0.319 |
| Symbolic preprocessing, share | 24% | 11.1% | 40% | 10.3% |
| Elimination, share | 1.0% | 1.6% | 0.4% | 0.9% |
| Outside the five stage clocks, share | 60% | 64.7% | 50% | 69.8% |

- **The ratio is about half the laptop's on chain 1 and two fifths on chain 2.** Most of that on chain 1 is the machine: grobx is 1.7 and 1.6 times slower here than on the M4, and Zeebra is 1.12 and 1.54 times faster than the laptop's older tree was there.
- **Against this host's own earlier reads the ratio is unchanged on chain 1 and a fifth lower on chain 2.** #1855 read 17 and 38 here at `28f72318`, before #1936 and #1937: forced F4 at 16 workers, 2.01 s and 13.14 s, single attempts, against grobx's lex-route basis. Today's calls are 1.09 and 1.38 times faster than those. That is across sessions and not paired.
- **The laptop gains did not all carry over.** On the M4, #1936 and #1937 measured 1.27× and 1.19× on chain 1's call and 1.28× and 1.52× on chain 2's. The pair update is 0.52 s and 3.64 s here where the laptop read 0.26 s and 1.85 s after #1936, while symbolic preprocessing is near the laptop's (0.21 s and 0.97 s against 0.18 s and 0.83 s). Why the pair update costs twice as much on this host was not read: there is no paired before and after of #1936 here.
- **The reducer search is no longer the first term.** Symbolic preprocessing went from 24% and 40% of the call to 11% and 10%; the pair update, 27% and 39%, is now the largest.

## 4. Verdict

By §1.3, on both rows at every count:

1. **No build on elimination throughput or route.** Elimination is 0.7–1.6% of the staged call, against the 10% bound.
2. **#1916 stays a go.** Zeebra ÷ grobx at one worker is 16.9 and 29.9, against 10; symbolic preprocessing and the remainder hold 76% and 80% of the staged call, against half.

For the next plan:

- **What #1916 has left is its step 4.** Its steps 2 and 3, the reducer search, are #1937's and are spent: symbolic preprocessing is a tenth of the call. The terms that remain are the pair update (#1938's compact pair), the term sorts inside `setup` and the insert, and row extraction. Together they are 72% and 76% of the call.
- **#1916's own gate, the call twice as fast on both rows, is not met on this host**: about 1.09× and 1.38× against #1855's reads. A build entered under it should carry a paired bench read of the pair update, since the laptop's 2.6× on that stage did not show here.
- **The build is serial.** No count above one changes the call, so it moves a 32-worker cell only by what it moves the one-worker call. The chain's heights 3 and 4 in package F (23.5 s and 54.1 s at 32 workers) run the same route.

## 5. Limits

- Three pairs a cell, one job, one session.
- grobx is its default engine through #1855's driver build, not the panel's pinned binary (§1.1). Its plain F4, 2.5 and 2.3 times faster than its default on the laptop, was not read, so against grobx's fastest arm the ratios are larger than these.
- The comparison with the laptop confounds machine and tree, and the one with #1855 is across sessions.
- The stage shares are of the staged call. No profile was taken, so the split inside `setup`, `update` and row extraction is the laptop note's §4.
