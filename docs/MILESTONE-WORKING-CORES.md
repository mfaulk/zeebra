# M46 — Working Cores

**Status:** planned 2026-12-26. Tracker [#2461](https://github.com/mfaulk/zeebra/issues/2461).

**Measured at:** `1d0cf1e0` (M45's final tree) beside Z0 `7c194615` for the
[combined read](research/m45-s-combined.md), the [matched cells](research/m45-l-matched-cells.md)
and the [standing panel](research/m45-l-panel.md); `5eb4e3a7` for the
[M45 integration read](research/m45-i-integration.md); `f9e3459f` and `2d4b8e75` (development
mode) for the [band kernel](research/m45-k-band-kernel.md); `dc6cdf88` for the switch reads
([signature](research/m45-s-signature.md), [conventional](research/m45-s-conventional.md),
[dispatch](research/m45-s-dispatch.md), [point](research/m45-s-point.md)); `5c678e6d`
(development mode) for the [point probe's cost](research/2329-point-probe-cost.md). grobx 0.202.2
`4062aef6`, msolve 0.12.0 `ee8e27aa`. Every measurement quoted below comes from those notes, and
the M46 figures here are targets and budgets.

## 1. Objective

Put the cores that are reserved to work, and stop paying for variables that are zero: **a
signature cascade whose workers compute instead of spinning, a conventional F4 whose bookkeeping
does not walk every exponent of a wide ring, and a count of where msolve's F4 does less.**

M45 scored Minimum. It settled the switches and re-read the standing; what it measured points at
three places, each with a cause named or one count away from it:

| M45 observation | Decision for M46 |
|---|---|
| On bilinear 8×8 at 32 workers the team runs at an effective 1.35 GHz a worker on a 3.56 GHz clock. A waiting cascade worker spins and yields; the scatter kernel is 51.6% of user cycles and 18–21% of worker time. A kernel 2.45× faster on the replay read 0.988 on the call. | Count who computes, then raise it (C). No kernel work before that. |
| Held-out bilinear 4×12 reads T32 ÷ T8 = 0.675 with the ranked cascade on, against 0.60. Both counts got 1.8–1.9× faster, so the ratio hid the gain. | Same package. Targets are set on T32 against Z0; the ratio is reported beside it. |
| The AIR chain's basis is 1.4–10.9× behind all three comparand arms at every worker count, the only family behind everyone. The point task on the same input was three dense reads; removing them took it from behind grobx to 0.45–0.50 of it. | Wide-ring bookkeeping in conventional F4 (W), with #1916's counts first. |
| msolve 0.12.0's conventional F4 arm leads Zeebra by 2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear 4×12, and is ahead on the panel mean at every count (1.35–1.52). Zeebra's conventional F4 does 5.2–20× the coefficient products of msolve's default run ([`msolve-012-work.md`](research/msolve-012-work.md)). | A product count by stage on those rows (F). A study with a go rule, not a build. |
| Nineteen switches stay opt-in, each with one blocking row; the ranked cascade failed as a global default and passed as a rule on bilinear shapes. | Give the largest of them a shape rule and read the set together (R). |
| `scripts/preflight` compiled beside publication jobs in four sessions; the drain runs a checkout that cannot read pinned manifests; the panel's 32-worker columns are one session. | Phase 0, before any scored read. |

## 2. Work and budget

**Phase 0.** Before any scored read: `preflight` refuses or queues beside a live publication job
([#2442](https://github.com/mfaulk/zeebra/issues/2442)), the drain runs current tooling and
reserves what a job asks for ([#2421](https://github.com/mfaulk/zeebra/issues/2421)), and the
lockfile drops its yanked versions ([#2449](https://github.com/mfaulk/zeebra/issues/2449)).
Laptop work in C, W, F and R starts immediately.

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Baseline, tooling, the panel's second session | P0 | 4 | [#2442](https://github.com/mfaulk/zeebra/issues/2442), [#2421](https://github.com/mfaulk/zeebra/issues/2421), [#2449](https://github.com/mfaulk/zeebra/issues/2449) | [#2456](https://github.com/mfaulk/zeebra/issues/2456), [#2439](https://github.com/mfaulk/zeebra/issues/2439) |
| C · Cascade concurrency | P0 | 18 | [#2443](https://github.com/mfaulk/zeebra/issues/2443), [#2444](https://github.com/mfaulk/zeebra/issues/2444) | the same two, then [#2457](https://github.com/mfaulk/zeebra/issues/2457) |
| W · Wide rings in conventional F4 | P0 | 6 | [#1916](https://github.com/mfaulk/zeebra/issues/1916), [#2339](https://github.com/mfaulk/zeebra/issues/2339) | [#1916](https://github.com/mfaulk/zeebra/issues/1916) |
| F · Where msolve's F4 does less | P1 | 4 | [#2458](https://github.com/mfaulk/zeebra/issues/2458) | [#2458](https://github.com/mfaulk/zeebra/issues/2458) |
| R · Rules for the opt-in switches | P1 | 10 | [#2374](https://github.com/mfaulk/zeebra/issues/2374), [#2325](https://github.com/mfaulk/zeebra/issues/2325), [#2326](https://github.com/mfaulk/zeebra/issues/2326), [#997](https://github.com/mfaulk/zeebra/issues/997) | [#2459](https://github.com/mfaulk/zeebra/issues/2459) |
| I · Integration, report, release 0.12.0 | P0 | 6 | — | [#2460](https://github.com/mfaulk/zeebra/issues/2460) |

The packages sum to 48 hours under a ceiling of 60 P620 child-wall hours across all solvers;
twelve are held in reserve (M45 used 43.03 of 72). Return unused time to C. A is first. C's
census, W, F and R's rules depend on nothing but A. C's build waits on its census. R's read and
C's scored read share one final tree. I closes the measured tree.

## 3. Experiments and decisions

### A · Baseline, tooling and the second session

Z0 is the 0.11.0 tree, tag `v0.11.0`, with M45's guard rows and held-out seed, built once and
put in the pinned store. The comparand pins stay at grobx 0.202.2 and msolve 0.12.0 unless a
stable release has moved; a bump is recorded before any cell is allocated. Then, on a day other
than 2026-12-26, repeat the panel's three 32-worker jobs from the same binaries
([#2439](https://github.com/mfaulk/zeebra/issues/2439)) so that M45's 32-worker columns rank or
are marked unstable. No scored read starts before #2442 and #2421 are merged.

### C · Cascade concurrency

**Census (#2443).** Per worker and per batch on bilinear 8×8 at BabyBear and Goldilocks at 32
workers, and on held-out bilinear 4×12 at 8 and 32: time in sweeps against time in
`claim::backoff`, and the number of workers holding a claim at each instant. The stage split of
#2444 comes from the same runs, with what one thread holds in each stage.

**One build ([#2457](https://github.com/mfaulk/zeebra/issues/2457)), chosen by the census.** If workers wait while claimable rows exist, the
wait is the defect: park on a condition and wake on promotion. If the rank order admits only a
few claims at a time, the order is the limit: wider or speculative claims, or a second lane of
rows that do not depend on the pending pivots. The note states the projected saving on the 8×8
call before anything is built, and the build proceeds only at 1.25× or more. Bases are identical
by construction and by digest.

**After a go.** Re-read the blocked two-pass sweep of [K](research/m45-k-band-kernel.md) on the
new scheduler, one pair on the 8×8 call: its live loss was attributed to the same starvation, and
that attribution is an inference this read tests. Do not contradict #1972, #2250 or
[`2149-elimination-reuse.md`](research/2149-elimination-reuse.md).

### W · Wide rings in conventional F4

Counts first ([#1916](https://github.com/mfaulk/zeebra/issues/1916)): divisor queries and scan
steps, the pair update's work and the sort's on AIR chain heights 1 and 2, and what share of each
touches exponents that are zero. Then, in the issue's order: a divisibility test that writes
nothing unless it succeeds, a support prefilter on the reducer scan if the counts say it decides
most negative tests, and only then the pair update and the sorts. The point probe's two remaining
dense reads ([#2339](https://github.com/mfaulk/zeebra/issues/2339)) share the representation
question and are settled in the same package. Narrow rings must not pay: Katsura-7, Cyclic-5,
planted MQ-20 and the guards stay inside 1.02.

### F · Where msolve's F4 does less

On planted MQ-20 and bilinear 4×12 ([#2458](https://github.com/mfaulk/zeebra/issues/2458)), count coefficient products by stage and by degree
for Zeebra's shipped route and for msolve 0.12.0 `--signature-f4 0`, with the method of
[`msolve-012-work.md`](research/msolve-012-work.md), and name the mechanism behind the largest
gap: pair selection, the symbolic step, reducer choice, or the echelon form. A mechanism becomes
a build issue only if it projects 1.5× on planted MQ-20 at 8 workers; otherwise the table is the
result. Nothing from F is built in M46. The rejections of the row cache, linear substitution and
the hand-over probe stand.

### R · Rules for the opt-in switches

M45's combined read is the template ([#2459](https://github.com/mfaulk/zeebra/issues/2459)). Candidates, by claimed gain: the F4 lanes
(Katsura-11 at 0.578; blocked by one attempt's peak, #2326), `interreduction_lane` (MinRank at
0.745), `coprime_stop` (planted 16×29 at 0.755), `dense_quadratic_fewest_fl` (0.758; #997),
`promote_first` (Katsura-12 at 0.795; #2325), the dependence team's size rule (#2374) and
`sparse_bilinear_conventional` (one row at 2.1×). Each gets a rule stated on the input's shape or
size, a route census showing where it fires, and the same verdicts as M45: default, kept opt-in
with its blocking row, or removed. A rule that fires on a guard row is read on it. The three
entries M45 left unread (R3, R5, P7) are read or struck here. The adopted rules are built into
one binary with C's change and read together before any flip lands.

### Scope decisions

- **No four-hour attempt on bilinear 9×9 or Poseidon2 R_P = 4** unless C's scored read projects
  9×9 inside the tier. #2136 and #2137 stay open and unscheduled.
- **No lead hunt.** grobx completes most matched cells; M46 reports ratios with a second
  comparand attempt where a ratio is published.
- **32 workers stays the primary count**, and a 32-worker ranking is published only from two
  sessions on different days (protocol §7.5): every scored 32-worker cell is scheduled twice.
- **The hand-over boundary is not reopened.** `LeadFall` is 1.8× the per-row oracle and no
  candidate rule exists.
- The wider algebra API ([#2345](https://github.com/mfaulk/zeebra/issues/2345)) continues on the
  laptop track and is not scored here.
- Deferred: GF(2) and GF(256) kernels (#2259, #2363), block Wiedemann (#1964), off-shape
  conversion (#1967), the workspace split (#1302), moving the records (#1301).

## 4. Adoption and scoring

Carry forward [M45 §4](MILESTONE-DEFAULTS-AND-LEADS.md#4-adoption-and-scoring): no guard slower
than 1.02× Z0, no completed rung regressing to a stop, median paired peak ratio ≤ 1.10 with every
attempt ≤ 1.25, one basis digest a row, verified points only, nine clean pairs on a held-out row
for a speed claim. Two changes:

- **A scaling target is a time, not a ratio of two of our own times.** Each clause below is
  T ÷ Z0's T at the same worker count; T32 ÷ T8 is reported beside it and scores nothing.
- **A long row may carry a claim on five pairs** when one pair costs more than 20 minutes, if
  every pair falls on the same side of the bar.

Targets are reported independently, and a package can close with a measured rejection.

| Tier | Required evidence, on the no-flag final tree with all guards passing |
|---|---|
| Minimum | The cascade census is published with the projected saving of each candidate. #1916's counts are published. The panel's 32-worker columns have their second session. Phase 0 is merged and no scored read was taken beside a compile. |
| Successful | Held-out bilinear 4×12 at 32 workers ≤ 0.80 of Z0 (11.4 s today), nine pairs, and bilinear 8×8 at BabyBear at 32 workers ≤ 0.80 of Z0 (811 s today), five pairs. AIR chain basis heights 1 and 2 at least 2× faster than Z0 at 8 workers with digests unchanged. |
| Strong | Bilinear 8×8 ≤ 0.67 of Z0 at BabyBear and at Goldilocks. AIR chain basis heights 1–4 at least 4× faster than Z0 and no longer behind msolve as it ships. At least three opt-in switches leave R as rule-gated defaults. |
| Exceptional | Bilinear 9×9 at BabyBear completes inside 4 h at 32 workers, or F's go rule is met and the panel's geometric mean against msolve `--signature-f4 0` is projected at or below 1.0 at 32 workers. |

## 5. Integration report

[#2460](https://github.com/mfaulk/zeebra/issues/2460) will append the frozen revisions and pins, the census and what was built from it, the
wide-ring counts and gains, F's table, R's switch table with one verdict a row, the guards and
memory results, both sessions of every 32-worker ranking, the budget ledger and the deviations.
It rewrites the standing paragraph of the [status page](guide/status.md), regenerates the
research index, tags the measured commits and releases 0.12.0.
