# M45 L: the standing panel against grobx 0.202.2 and msolve 0.12.0 (#2279)

**Verdict:** reference: a mixed standing, moved against msolve. Against grobx at 32 workers Zeebra is ahead on all eight of M43's workstation rows (geometric mean 0.224, from 0.248) and behind on five of eight at 8 workers and five of seven at one, as at M43; on the eighth one-worker row, Poseidon2 R_P = 3, Zeebra completes in 1,682.6 s and grobx stops at the tier's 1,740 s wall, one attempt each. Against msolve 0.12.0 as it ships the mean is 0.50 at 32 workers, where it was 0.20 against 0.11.0: msolve's 32-worker times fell 1.2–3.6× and Zeebra's did not move. msolve's conventional F4 arm (`--signature-f4 0`) leads Zeebra by 2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear 4×12. On the AIR chain's basis Zeebra is behind all three arms by 1.4–10.9×. Package P's clause holds: a verified point on AIR heights 1 and 2 in 0.45–0.50 of grobx's lex pipeline, nine pairs a cell. The 32-worker readings were one session when this note was written; a second session on 2026-12-27 repeats the twenty cells of M43's workstation rows and ranks every one the same way ([`m46-a-baseline.md`](m46-a-baseline.md) §5), and the AIR chain's 32-worker cells remain one session.
**Status:** M45 package L, 2026-12-26. One publication session; the second-day session §7.5 asks for is #2439, run on 2026-12-27 and reported in [`m46-a-baseline.md`](m46-a-baseline.md) §5.
**Measured at:** Zeebra `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (tag `measured/m45-final-tree`), `m34_matrix` SHA-256 `3ae82ea4…2101`, a `--release` build run with no flag; grobx 0.202.2 `4062aef6b7e226675071e2732f1f9d59ed50969d` through the scored driver of #2304 (SHA-256 `eba286ec…456d`); msolve 0.12.0 `ee8e27aa` (SHA-256 `dd49faeb…242f`); `comparand_arm` built at `559a2b7f` (SHA-256 `7256d4c4…548e`). Bench host, `tools/bench-job` publication mode on CPUs 8–39, 2026-12-26, fourteen jobs, 443 attempts, none flagged.
**Issue:** #2279; plan [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 L and P; previous panel [`m43-i-integration.md`](m43-i-integration.md) §2.6–2.7. Records: [`research/2279-panel/`](../../research/2279-panel/README.md).

## 1. Declared before any attempt

The declaration is `research/2279-panel/plan.py` at `a771f3cb` and the comment that opens #2279.

**Rows.** M43's workstation rows, from the bytes M43's jobs read: planted MQ-20 at 2³¹ − 1 and at
GF(31), the held-out GF(31) seed, dense MQ-14 at BabyBear, dense MQ-13 at Goldilocks, MinRank d=3
q=8 at GF(32003), bilinear 4×12 at BabyBear and Poseidon2 R_P = 3 at Goldilocks. The plan adds the
Poseidon2 AIR chain at heights 1–4, which M43 did not hold.

**Arms.** `zeebra` is `m34_matrix` on the final tree with no flag. `grobx` is its grevlex exact
reduction. `msolve` is msolve as it ships, which runs its signature F4; `msolve-f4` passes
`--signature-f4 0`. Both msolve arms run with `-g 2`, and a refusal is recorded as a typed refusal
(#2163). M43 read msolve 0.11.0, which had one arm.

**Clocks.** Zeebra: `call_ns`. grobx: `solve_ns`. msolve: its own `overall(elapsed)`, which
resolves 10 ms. Each is the engine's clock of the solve and excludes parsing and output.

**Limits.** The `discovery` tier: a 1,740 s wall on the solve and 64 GiB, with 300 s of output
grace for a comparand.

**Pairing.** Arms rotate one place a repetition inside one job under one reservation. A ratio
divides a Zeebra sample by the comparand sample of the same repetition, and the interval is the
95% paired bootstrap. Three pairs on a short cell, nine on the held-out seed at 8 and 32 workers,
one where an attempt runs for minutes; a single pair has no interval and is marked `¹`.

**The AIR point.** #2276's `air` job with the scored driver: Zeebra's default point entry against
grobx's lex request on AIR heights 1 and 2 at 8 and 32 workers, nine pairs, every point checked
against the input. Heights 3 and 4 take three pairs.

**Budget.** 7.0 hours of child wall. The twelve declared jobs were estimated at 5.39 hours, and
two more were held back as conditional: msolve on MQ-14 and every arm on Poseidon2, at one worker.

### Amendments

1. The msolve arms' configuration names were changed to `default` and `no-signature-f4` after
   `bench-job submit` refused the first spelling. No attempt had run.
2. The jobs ran attended from the study's worktree and not through the drain, whose checkout
   predates #2272 and stopped three jobs at their first comparand attempt (#2421). Each was
   resumed and lost no attempt. `w32-long` started before `w32` and `w32-held` finished.
3. Both conditional jobs ran: the declared twelve took 3.13 hours.

## 2. The read

Zeebra ÷ comparand, the median paired ratio; below 1 Zeebra is faster. `¹` is one pair, *r* a
refusal. The intervals, the cells in seconds and the outcome of every attempt are in
[`tables.md`](../../research/2279-panel/tables.md) §1–2.

| Row | grobx 1 | grobx 8 | grobx 32 | msolve 1 | msolve 8 | msolve 32 | msolve-f4 1 | msolve-f4 8 | msolve-f4 32 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| planted MQ-20, 2³¹ − 1 | 1.27¹ | 1.35 | 0.56 | 2.57¹ | 1.22 | 0.75 | 2.28¹ | 2.56 | 2.49 |
| planted MQ-20, GF(31) | 1.55¹ | 1.43 | 0.49 | 2.12¹ | 0.89 | 0.51 | 4.03¹ | 3.97 | 2.70 |
| planted MQ-20, GF(31), held-out seed | 1.55 | 1.34 | 0.48 | 2.11 | 0.89 | 0.50 | 4.04 | 3.95 | 2.59 |
| MQ-14, BabyBear | 1.55¹ | 1.59 | 0.19 | 0.21¹ | 0.22¹ | 0.23¹ | 0.24¹ | 0.26¹ | 0.29¹ |
| MQ-13, Goldilocks | 0.51¹ | 0.41 | 0.15 | *r* | *r* | *r* | *r* | *r* | *r* |
| MinRank d=3 q=8, GF(32003) | 1.26¹ | 1.22 | 0.12 | 0.46¹ | 0.45¹ | 0.29¹ | 0.50¹ | 0.51¹ | 0.35¹ |
| bilinear 4×12, BabyBear | 0.16¹ | 0.08¹ | 0.05¹ | 0.84¹ | 1.10 | 1.26 | 1.51¹ | 2.33 | 3.31 |
| Poseidon2 R_P = 3, Goldilocks | *t* | 0.66¹ | 0.30¹ | *r* | *r* | *r* | *r* | *r* | *r* |
| AIR chain height 1, BabyBear | 5.59 | 5.55 | 5.04 | 3.16 | 3.39 | 3.09 | 6.01 | 6.77 | 1.37 |
| AIR chain height 2, BabyBear | 8.31 | 8.69 | 7.71 | 2.49 | 2.58 | 2.00 | 7.54 | 8.90 | 3.59 |
| AIR chain height 3, BabyBear | 8.10¹ | 8.83¹ | 8.31¹ | 1.64¹ | 1.69¹ | 1.54¹ | 6.55¹ | 8.06¹ | 2.87¹ |
| AIR chain height 4, BabyBear | 9.53¹ | 10.86¹ | 10.59¹ | 1.53¹ | 1.64¹ | 1.50¹ | 7.25¹ | 8.44¹ | 4.02¹ |

Of 443 attempts, 422 completed and are samples, 20 are refusals and one is a timeout; there is
no memory stop and no error on any arm, and no attempt is flagged. The refusals are msolve's on
the two Goldilocks rows, whose characteristic is above its bound of 2⁶². The timeout is grobx's on
Poseidon2 R_P = 3 at one worker (§2.3).

### 2.1 Geometric means, and the change from M43

Over M43's workstation rows, the cells that have a ratio:

| Comparand | Workers | Cells | Geometric mean | Ahead | Level | Behind | Refused | Comparand stopped |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| grobx | 1 | 7 | 0.905 | 2 | 0 | 5 | 0 | 1 |
| grobx | 8 | 8 | 0.760 | 3 | 0 | 5 | 0 | 0 |
| grobx | 32 | 8 | 0.224 | 8 | 0 | 0 | 0 | 0 |
| msolve | 1 | 6 | 0.986 | 3 | 0 | 3 | 2 | 0 |
| msolve | 8 | 6 | 0.688 | 4 | 0 | 2 | 2 | 0 |
| msolve | 32 | 6 | 0.502 | 5 | 0 | 1 | 2 | 0 |
| msolve-f4 | 1 | 6 | 1.369 | 2 | 0 | 4 | 2 | 0 |
| msolve-f4 | 8 | 6 | 1.521 | 2 | 0 | 4 | 2 | 0 |
| msolve-f4 | 32 | 6 | 1.346 | 2 | 0 | 4 | 2 | 0 |

On the cells both panels hold, against M43's final tree `6c1e9ad3` over grobx 0.202.1 and msolve
0.11.0. *Change* is this panel's mean over M43's; below 1 Zeebra stands better than it did.

| Comparand | Workers | Cells | Geometric mean, M45 | Geometric mean, M43 | Change |
|---|--:|--:|--:|--:|--:|
| grobx | 1 | 6 | 0.828 | 0.816 | 1.01 |
| grobx | 8 | 7 | 0.700 | 0.761 | 0.92 |
| grobx | 32 | 8 | 0.224 | 0.248 | 0.91 |
| msolve | 1 | 4 | 1.205 | 0.476 | 2.53 |
| msolve | 8 | 4 | 0.858 | 0.427 | 2.01 |
| msolve | 32 | 5 | 0.502 | 0.199 | 2.52 |
| msolve-f4 | 1 | 4 | 1.623 | 0.476 | 3.41 |
| msolve-f4 | 8 | 4 | 1.860 | 0.427 | 4.36 |
| msolve-f4 | 32 | 5 | 1.180 | 0.199 | 5.93 |

The grobx column moved little and in Zeebra's favour, and most of that is bilinear 4×12, which
M44's package D made 1.9× faster at 32 workers (21.8 s at M43, 11.4 s here; 29.7 s and 16.9 s at
8). Every other Zeebra cell is within 4% of M43's at all three counts.

The msolve column moved because msolve did. On the same bytes and at 32 workers, 0.11.0 and
0.12.0's default arm read 37.9 s and 10.4 s on planted MQ-20 at 2³¹ − 1, 12.5 s and 10.4 s at
GF(31), 105.2 s and 31.9 s on MinRank, and 18.2 s and 9.1 s on bilinear 4×12. At 8 workers the
same four fell 1.5–5.9×. Its `--signature-f4 0` arm is faster again on planted MQ and bilinear:
3.2 s, 2.0 s and 3.4 s.

### 2.2 By family

The means of each family are in `tables.md` §3. By family:

- **Planted MQ-20.** Ahead of grobx at 32 workers (0.48–0.56) and behind it at 8 and 1
  (1.27–1.55), as at M43. Ahead of msolve's default arm at 32 (0.50–0.75); at 8, 0.89 at GF(31)
  and 1.22 at 2³¹ − 1; 2.1–2.6× behind at one worker. msolve's conventional F4 is 2.3–4.0×
  ahead at every count: 2.0 s against 5.3 s at GF(31) and 3.2 s against 7.9 s at 2³¹ − 1 at 32
  workers. The held-out seed agrees with the development seed in every column.
- **Dense MQ.** MQ-14 is 0.19 of grobx at 32 workers and 1.55–1.59 of it at 8 and 1; grobx's own
  32-worker cell is 3.3× slower than its 8-worker cell. Both msolve arms take 3.4–4.8× Zeebra's
  time at every count. MQ-13 at Goldilocks is 0.15–0.51 of grobx, and msolve refuses the field.
- **MinRank and bilinear.** MinRank is 0.12 of grobx at 32 workers, where grobx's cell is 5.3× its
  8-worker one, and 1.22–1.26 at 8 and 1; it is 0.29–0.51 of both msolve arms. Bilinear 4×12 is 0.05–0.16 of grobx. Against msolve's default
  arm it is 1.26 at 32 workers and 1.10 at 8, where M43 read 1.20 and 1.12, and 0.84 at one;
  against the conventional F4 arm it is 3.31, 2.33 and 1.51.
- **Poseidon2 R_P = 3.** 0.30 of grobx at 32 workers and 0.66 at 8, as at M43 (0.31, 0.66).
  At one worker Zeebra completes in 1,682.6 s and grobx stops at the wall (§2.3). msolve refuses
  the field.
- **The AIR chain's basis.** Behind every arm at every height and count: 5.0–10.9× behind grobx,
  1.5–3.4× behind msolve's default arm, 1.4–8.9× behind its conventional F4. Zeebra takes 0.6 s,
  2.6 s, 5.2 s and 11.3 s at heights 1–4 and does not speed up with workers; grobx takes 0.11 s to
  1.2 s. Zeebra's peak is 2.3, 8.4, 14.7 and 31.8 GiB against grobx's 0.06–0.27 GiB. This is the
  basis, not the point task of §3.

### 2.3 Rows behind, and rows refused

| Workers | Behind grobx | Behind msolve | Behind msolve-f4 | Refused by msolve |
|--:|---|---|---|---|
| 32 | AIR 1–4 | bilinear 4×12; AIR 1–4 | planted MQ-20 (all three); bilinear 4×12; AIR 1–4 | MQ-13, Poseidon2 |
| 8 | planted MQ-20 (all three); MQ-14; MinRank; AIR 1–4 | planted MQ-20 at 2³¹ − 1; bilinear 4×12; AIR 1–4 | planted MQ-20 (all three); bilinear 4×12; AIR 1–4 | MQ-13, Poseidon2 |
| 1 | planted MQ-20 (all three); MQ-14; MinRank; AIR 1–4 | planted MQ-20 (all three); AIR 1–4 | planted MQ-20 (all three); bilinear 4×12; AIR 1–4 | MQ-13, Poseidon2 |

A refusal is not a loss and enters no mean. No Zeebra attempt stopped.

**Poseidon2 R_P = 3 at one worker.** Zeebra's call returns in 1,682.6 s with the basis the
8- and 32-worker cells return (digest `063b306b…`, 1,915 elements, peak 7.2 GiB). grobx is stopped
by the supervisor at the tier's 1,740 s wall with its solve not returned, a `timeout`. msolve
refuses the field, so grobx is the one applicable comparand. That is the shape of a lead in the
plan's sense (§4 of the plan): a completion where every applicable comparand records a time stop
at the same count and tier. It is a thin one. Each side had one attempt, Zeebra finished 57 s
inside the wall, and the wall is this study's choice of tier. The session does not say how far
past the wall grobx's solve runs, so a longer tier may turn the cell into a ratio on either side
of 1. Whether it counts is the integration's call; this note records the two outcomes and claims
no more. It enters no mean.

### 2.4 What a 32-worker reading is worth

Protocol §7.5 scores the paired cell and withholds a ranking at 16 or more workers until a second
session on another day repeats it. No earlier session qualifies: these are the first publication
cells of these rows on grobx 0.202.2's scored driver and on msolve 0.12.0. So the 32-worker
columns above describe one session.

What can be said about their stability: grobx 0.202.1 read planted MQ-20 at 32 workers as
13.2–13.9 s at 2³¹ − 1 and 10.4–10.7 s at GF(31) in two qualifying sessions (§7.5), and 0.202.2
reads 14.0 s and 11.0–11.1 s here. Against the fastest of those the ratios are 0.60 and 0.51, the
same side of 1. The widest interval against grobx in this session is planted MQ-20 at 2³¹ − 1's,
[0.364, 0.627]: grobx's three samples there are 12.6 s, 21.4 s and 14.0 s. The 8-worker and
one-worker columns are not under the rule.

**Since this note (#2439).** The three 32-worker jobs ran again on 2026-12-27 from the same
binaries ([`m46-a-baseline.md`](m46-a-baseline.md) §5, records in
`research/2439-panel-second-session/`). All twenty cells of M43's workstation rows fall on the
same side of 1 in both sessions and against the comparand's fastest and slowest medians: grobx 8
ahead, msolve 5 ahead and 1 behind, msolve `--signature-f4 0` 2 ahead and 4 behind, none
unstable. The table of §2 is the first session's and is not edited. The AIR chain's 32-worker
cells were not repeated and stay descriptive.

### 2.5 Agreement

Zeebra and grobx return one `reduced-basis-v1` digest on every row both completed, twelve rows.
msolve reports a basis of the same size on every row it accepts. The digests are in
`tables.md` §5.

## 3. Package P: the AIR point

Zeebra's clock is the call of the default point entry, which returns one point; the point is then
checked against the input outside the call. grobx's clock is `solve_ns` of its lex request, which
ends at a lex basis and returns no point. Both sides of a pair run in one job, interleaved.

| Row | Workers | Zeebra (s) | min–max | Points | grobx lex (s) | min–max | Zeebra ÷ grobx, paired | Reading | With the check |
|---|--:|--:|---|---|--:|---|--:|---|--:|
| AIR chain height 1, BabyBear | 8 | 0.059 | 0.058–0.061 | 9/9 found and verified, by propagation | 0.121 | 0.120–0.124 | 0.486 [0.478, 0.490] (9) | faster | 0.713 [0.699, 0.730] (9) |
| AIR chain height 1, BabyBear | 32 | 0.059 | 0.058–0.063 | 9/9 found and verified, by propagation | 0.131 | 0.127–0.136 | 0.447 [0.439, 0.465] (9) | faster | 0.657 [0.648, 0.677] (9) |
| AIR chain height 2, BabyBear | 8 | 0.172 | 0.171–0.174 | 9/9 found and verified, by propagation | 0.342 | 0.338–0.361 | 0.502 [0.497, 0.506] (9) | faster | 0.748 [0.741, 0.754] (9) |
| AIR chain height 2, BabyBear | 32 | 0.171 | 0.170–0.181 | 9/9 found and verified, by propagation | 0.369 | 0.358–0.410 | 0.461 [0.454, 0.476] (9) | faster | 0.688 [0.676, 0.713] (9) |
| AIR chain height 3, BabyBear | 8 | 0.330 | 0.329–0.332 | 3/3 found and verified, by propagation | 0.734 | 0.731–0.737 | 0.452 [0.446, 0.453] (3) | faster | 0.666 [0.660, 0.667] (3) |
| AIR chain height 3, BabyBear | 32 | 0.330 | 0.329–0.331 | 3/3 found and verified, by propagation | 0.783 | 0.771–0.787 | 0.423 [0.418, 0.428] (3) | faster | 0.623 [0.618, 0.632] (3) |
| AIR chain height 4, BabyBear | 8 | 0.521 | 0.517–0.525 | 3/3 found and verified, by propagation | 1.397 | 1.395–1.403 | 0.373 [0.369, 0.376] (3) | faster | 0.553 [0.546, 0.557] (3) |
| AIR chain height 4, BabyBear | 32 | 0.519 | 0.518–0.532 | 3/3 found and verified, by propagation | 1.442 | 1.435–1.487 | 0.361 [0.349, 0.369] (3) | faster | 0.535 [0.517, 0.546] (3) |

**The clause holds.** On AIR heights 1 and 2 at 8 and 32 workers the default point entry is
0.447–0.502 of grobx's lex pipeline, nine pairs a cell, every interval below 0.51. All 36 points
were found, by propagation, and verified. Charging the check to Zeebra's side leaves the ratio at
0.66–0.75. Heights 3 and 4, three pairs each, read 0.36–0.45, and all twelve points verify.

The clause's other half, no control slower than 1.02×, is #2276's and is not re-read here.

## 4. Standing, ready for `docs/guide/status.md`

> - **M45**, the standing panel ([`m45-l-panel.md`](../research/m45-l-panel.md); measured at
>   `1d0cf1e0`, bench host, `--release`, publication mode on reserved cores; grobx 0.202.2 and
>   msolve 0.12.0 in the same jobs, msolve in two arms; one session, so the 32-worker cells rank
>   nothing yet):
>   - Against grobx on M43's eight workstation rows the geometric mean is 0.224 at 32
>     workers, 0.760 at 8 and 0.905 at one (seven rows; on the eighth, Poseidon2 R_P = 3, Zeebra
>     completes in 1,682.6 s and grobx stops at the 1,740 s wall). Zeebra is ahead on all eight at
>     32 and behind on planted MQ-20, MQ-14 and MinRank at 8 and at one worker.
>   - msolve 0.12.0 is 1.2–3.6× faster than 0.11.0 at 32 workers on the four rows both versions
>     read. Against it as it ships the mean is 0.50 at 32 workers (0.20 against 0.11.0 on the
>     shared cells), 0.69 at 8 and 0.99 at one. Its conventional F4
>     (`--signature-f4 0`) leads Zeebra by 2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear
>     4×12; over the six rows it accepts the mean is 1.35 at 32 workers.
>   - On the Poseidon2 AIR chain's basis Zeebra is 5–11× behind grobx and 1.4–8.9× behind msolve
>     at heights 1–4. The default point entry returns a verified point on heights 1 and 2 in
>     0.45–0.50 of grobx's lex pipeline, nine pairs a cell.

| Geometric mean, Zeebra ÷ comparand, M43's workstation rows | 1 worker | 8 workers | 32 workers |
|---|--:|--:|--:|
| grobx 0.202.2 | 0.905 (7 rows) | 0.760 (8 rows) | 0.224 (8 rows) |
| msolve 0.12.0, as it ships | 0.986 (6 rows) | 0.688 (6 rows) | 0.502 (6 rows) |
| msolve 0.12.0, `--signature-f4 0` | 1.369 (6 rows) | 1.521 (6 rows) | 1.346 (6 rows) |

## 5. Budget

| Job | Label | Mode | Attempts | Samples | Flagged | Child wall (h) | Running total (h) | Load on the other CPUs |
|---|---|---|--:|--:|--:|--:|--:|---|
| `ba33697632ed` | air-point | publication | 72 | 72 | 0 | 0.06 | 0.06 | 0.1–1.6 |
| `b44b8e940552` | w32 | publication | 57 | 51 | 0 | 0.40 | 0.46 | 0.1–0.7 |
| `fb570defebb9` | w32-held | publication | 36 | 36 | 0 | 0.07 | 0.53 | 0.1–1.5 |
| `95237a1a41f3` | w32-long | publication | 12 | 10 | 0 | 0.29 | 0.82 | 0.1–0.3 |
| `ee9ef889e70c` | w1 | publication | 22 | 20 | 0 | 0.75 | 1.58 | 0.2–0.3 |
| `57821da26fc0` | w8 | publication | 57 | 51 | 0 | 0.38 | 1.96 | 0.2–0.9 |
| `10cc39e73176` | w8-long | publication | 12 | 10 | 0 | 0.44 | 2.40 | 0.2–0.5 |
| `c84b5f7b51ff` | air | publication | 72 | 72 | 0 | 0.15 | 2.55 | 0.1–1.4 |
| `fbb98bfb4c5a` | air-tall | publication | 24 | 24 | 0 | 0.23 | 2.78 | 0.1–0.4 |
| `5f1b564465f6` | w8-held | publication | 36 | 36 | 0 | 0.10 | 2.88 | 0.2–0.9 |
| `408d9fda56d4` | w1-held | publication | 12 | 12 | 0 | 0.16 | 3.04 | 0.2–0.3 |
| `6db9910a7aad` | air-point-tall | publication | 24 | 24 | 0 | 0.09 | 3.13 | 0.1–0.5 |
| `a12f8e6d7a67` | w1-mq14-msolve | publication | 3 | 3 | 0 | 0.75 | 3.88 | 0.2–0.3 |
| `c91ba4309c6c` | w1-poseidon | publication | 4 | 1 | 0 | 0.95 | 4.83 | 0.2–0.4 |

Child wall in all: 17,397 s, 4.83 hours of the 7.0-hour cap, in publication mode. Every job ran
alone under the exclusive benchlock with CCDs 1–4 reserved; the load on the other CPUs is the
table's last column.

Two development jobs ran before the panel to prove the manifests, `fb7b49a5fbea` and
`877e7d70f45b`, one repetition each of the AIR point and the AIR basis: 0.06 hours of child wall
in dev mode, scored nowhere. Capability probes of the three engines on AIR heights 1 and 4 ran
outside the queue on unreserved CPUs for five minutes on 2026-12-25 and overlapped one attempt of
#2278's job `beacc65af7d1`; that is disclosed on #2278.

## 6. What this read does not say

- **No ranking at 32 workers.** One session (§2.4).
- **Single pairs.** A cell marked `¹` is one pair, with no interval: MQ-14, MinRank and
  Poseidon2 against msolve or grobx where an attempt runs for minutes, every one-worker cell but
  the held-out seed and AIR heights 1–2, and AIR heights 3–4.
- **msolve's clock resolves 10 ms.** On AIR height 1 its cells are 0.09–0.45 s, so those ratios
  carry up to a tenth from the clock alone.
- **The clocks are the engines' own.** They exclude each engine's parsing and output. An attempt's
  wall is longer: Zeebra's one-worker MQ-14 call is 263 s inside a 296 s attempt.
- **msolve at 32 workers on small rows.** Its conventional F4 arm is slower at 32 workers than at
  8 on AIR heights 1–4 (0.45 s against 0.09 s at height 1), which is why that column improves for
  Zeebra at 32. That is msolve's scaling and not a Zeebra gain.
- **The AIR point compares unlike outputs.** grobx's pipeline ends at a lex basis, from which
  every solution can be read; Zeebra returns one verified point.
- **One stop, read narrowly.** The only comparand stop is grobx's on Poseidon2 R_P = 3 at one
  worker, 57 s after Zeebra's completion and at a wall this study chose (§2.3).
