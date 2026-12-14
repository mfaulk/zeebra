# M43 C: the AIR chain basis against grobx on the bench host, by stage and worker count (#1909)

**Verdict:** reference: pending the read. §1 is the declaration, committed before any attempt.
**Status:** M43 package C, bench-host stage, declared 2026-12-14. The laptop stage is [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md); this note is the read its §6 leaves for the bench host.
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
