# grobx's 32-worker MQ-20 cell between sessions (#2139)

**Verdict:** reference. A second publication session (2026-12-16) agrees with the first: grobx's
32-worker planted MQ-20 cell is 10.4–10.7 s at GF(31) and 13.2–13.9 s at 2³¹ − 1 on the pinned
driver. Only package A's dev-mode job, run beside other sessions, read it faster, at 5.63 s and
7.84 s, and that job does not qualify for scoring. The paired 32-worker ratio of Z0 to grobx is 1.84 at GF(31) (grobx
ahead) and 0.92 at 2³¹ − 1 (Zeebra ahead) in this session. The scoring rule is
`external-comparison-protocol.md` §7.5. What makes grobx faster when the machine is loaded is not
settled here.

**Measured at:** `9b61b171` (Z0, release profile; both arms built from it).

Zeebra arm: Z0 at commit `9b61b171`. grobx arm: the M43 driver, 0.202.1 `0ac297af`, SHA-256
`9d23bd71…`. Records are in `research/2139-session-spread/`.

## Method

Each job ran both arms at 8 and 32 workers, three repetitions, interleaved, in publication mode
under `tools/bench-job`. There were two jobs:

- `9a6190ee5588` (s1) ran on CPUs 8–39 with an exclusive reservation of CCDs 1–4.
- `ccd38970b8aa` (s2) ran on CPUs 32–63 with a reservation of CCDs 4–7.

s2 is **void**: 12 of its 24 attempts were flagged because SMT siblings 96, 97 and 103 were busy
with foreign work. Its cells are recorded but not scored. The table below gives process wall in
seconds, as the median of clean attempts.

| Row | w | Z0 s1 | grobx s1 | grobx s2 (void) | grobx, package I (2026-12-14) | grobx, package A (dev, loaded) |
|---|--:|--:|--:|--:|--:|--:|
| MQ-20 GF(31) | 8 | 56.30 | 8.64 | 9.36 | 8.59 | 8.62 |
| | 32 | 19.63 | 10.69 | 11.04 | 10.4–10.6 | 5.63 |
| MQ-20 2³¹ − 1 | 8 | 24.73 | 14.67 | 14.74 | 14.61 | 14.66 |
| | 32 | 12.80 | 13.88 | 14.03 | 13.2–13.4 | 7.84 |

Package I's and A's cells are grobx's own `solve_ns`, from #2139. Today's are process wall, which
adds well under 0.5 s on these rows.

## Reading under §7.5

| Row at 32 | Paired ratio s1 | Against the fastest qualifying cell | Against the slowest | Ranking |
|---|--:|--:|--:|---|
| MQ-20 GF(31) | 1.84 | 1.89 (10.4 s) | 1.84 (10.69 s) | grobx ahead, stable |
| MQ-20 2³¹ − 1 | 0.92 | 0.97 (13.2 s) | 0.92 (13.88 s) | Zeebra ahead, stable |

Against package A's non-qualifying cells the ratios would be 3.49 and 1.63. That job is disclosed
beside the ratio and never scored.

## Not settled

grobx's 8-worker cells agree to 1% across all four jobs. Its 32-worker cell was faster only when
other sessions were loading the machine. That points at idle-state or frequency behaviour of a
32-thread pool on an otherwise idle box, which a busy box masks. It was not tested here, and the
rule in §7.5 does not depend on it.
