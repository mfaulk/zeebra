# M45 — Defaults and Leads

**Status:** integrated 2026-12-26 at `5eb4e3a7`; scored **Minimum** (§6). Planned 2026-12-23. Tracker [#2270](https://github.com/mfaulk/zeebra/issues/2270).

**Measured at:** `7c194615` (M44's final tree, released as 0.10.0) beside Z0 `9b61b171` for the
[M44 integration read](research/m44-i-integration.md); `2d4da7d0` for the
[M44 frontier](research/m44-f-frontier.md); `7e10f19d` for the
[ranked cascade](research/2137-ranked-cascade-p620.md) and the
[R_P = 4 read](research/2136-rp4-fit-read.md); `b49e7e85` for the
[M43 frontier](research/m43-f-frontier.md); `f51dd22f` (development mode) for the
[first-point orchestrator](research/1981-first-point.md). grobx 0.202.1 `0ac297af`, msolve 0.11.0.
Every measurement quoted in §§1–5 comes from those notes, and the M45 figures there are targets
and budgets. §6 reports M45's own measurements: Z0 `7c194615`, the final tree `1d0cf1e0` and the
release candidate `5eb4e3a7`, with grobx 0.202.2 `4062aef6` and msolve 0.12.0 `ee8e27aa`.

## 1. Objective

Make the tree that ships the tree that wins, and make one claim no other engine can match: **a
no-flag build that carries M44's gains, a standing re-read against msolve 0.12.0, and the first
frontier lead at matched worker counts.**

M44 scored Minimum *with an opt-in switch*. Its best results do not run unless a caller asks for
them, and its primary rows are further off than a milestone:

| M44 observation | Decision for M45 |
|---|---|
| 84 research notes carry the verdict `pending`. Most name a switch that is built, off by default and waiting on a pinned read. | Read them. Every switch leaves M45 as a default, a kept option with its blocking row named, or deleted code. |
| The ranked cascade takes bilinear 4×12 to 0.479 of Z0 at 32 workers and 8×8 to 0.28–0.46. It is off: BabyBear Eco-14 read 1.18× at 8 workers, and the fix (#2255) has no pinned read. | First switch read. |
| No rung gives a matched lead. Feistel-MiMC r10 completes for Zeebra in 69 s at 32 workers and stops grobx at 4 h at **8**. Bilinear 8×8 at Goldilocks and the D = 16,807 point have no comparand outcome at 32. | Run the comparand at 32. Three cells, 12 hours at worst. |
| msolve 0.12.0 rebuilt its F4 and runs a signature-based F4 by default. Every msolve figure in the guide is against 0.11.0. | Re-pin and re-read the panel. |
| The AIR chain's point takes 0.16 s and 0.50 s by propagation on a laptop, behind an opt-in entry point. The default route times out at 30 min where grobx takes 0.42 s (#1895). | Adopt the orchestrator or name why not. |
| Bilinear 9×9 is modelled at 13–16 h with 30.2 of 32 cores busy and 89.7% of cycles in one scatter kernel. Poseidon2 R_P = 4 stops at the same batch as in M43. Its conversion, at D = 117,649, is infeasible on every modelled route. | No barrier attempt in M45. One bounded kernel study (K). |
| Pinned binaries were deleted from the build cache twice during the campaign. | Fix before the first long job. |

## 2. Work and budget

**Phase 0.** Before any scored read: the artifact store ([#2272](https://github.com/mfaulk/zeebra/issues/2272)),
the msolve pin ([#2256](https://github.com/mfaulk/zeebra/issues/2256)), what a comparand tier's
wall bounds ([#2163](https://github.com/mfaulk/zeebra/issues/2163)) and the harness cost outside
the call on Noon ([#2266](https://github.com/mfaulk/zeebra/issues/2266)). Laptop work in S, P, K
and M starts immediately.

| Package | Priority | P620 hours | Laptop development | P620 validation |
|---|---|---:|---|---|
| 0 + A · Baseline, pins and the frozen switch list | P0 | 6 | [#2256](https://github.com/mfaulk/zeebra/issues/2256), [#2163](https://github.com/mfaulk/zeebra/issues/2163), [#2266](https://github.com/mfaulk/zeebra/issues/2266), [#2272](https://github.com/mfaulk/zeebra/issues/2272) | [#2271](https://github.com/mfaulk/zeebra/issues/2271) |
| S · Settle the switches | P0 | 22 | [#2254](https://github.com/mfaulk/zeebra/issues/2254), each switch's own issue | [#2273](https://github.com/mfaulk/zeebra/issues/2273), [#2274](https://github.com/mfaulk/zeebra/issues/2274), [#2275](https://github.com/mfaulk/zeebra/issues/2275), [#2276](https://github.com/mfaulk/zeebra/issues/2276), [#2277](https://github.com/mfaulk/zeebra/issues/2277) |
| L · Leads and standing | P0 | 22 | — | [#2278](https://github.com/mfaulk/zeebra/issues/2278), [#2279](https://github.com/mfaulk/zeebra/issues/2279) |
| P · One verified point on wide systems | P1 | 3 | [#1981](https://github.com/mfaulk/zeebra/issues/1981), [#1895](https://github.com/mfaulk/zeebra/issues/1895) | in [#2276](https://github.com/mfaulk/zeebra/issues/2276) and [#2279](https://github.com/mfaulk/zeebra/issues/2279) |
| K · The band kernel | P1 | 5 | [#2280](https://github.com/mfaulk/zeebra/issues/2280) | [#2280](https://github.com/mfaulk/zeebra/issues/2280) |
| M · What msolve 0.12.0 does | P2 | 0 | [#2257](https://github.com/mfaulk/zeebra/issues/2257), [#2258](https://github.com/mfaulk/zeebra/issues/2258) | — |
| I · Integration, report, release 0.11.0 | P0 | 8 | — | [#2281](https://github.com/mfaulk/zeebra/issues/2281) |

The packages sum to 66 hours under a ceiling of 72 P620 child-wall hours across all solvers; six
are held in reserve. Return unused time to L. A is first. The four S reads run independently after
A, then the combined read. L's comparand arms need only A and the artifact store; its Zeebra arms
and the panel run on the final tree. K and M depend on nothing. I closes the measured tree.

## 3. Experiments and decisions

### A · Baseline, pins and the list

Z0 is the 0.10.0 tree, `7c194615`, with M44's guard cells and held-out seed. Check the current
stable grobx and msolve, pin both, and record each engine's capabilities by field before any cell
is allocated. Then publish **the frozen switch list**: every performance option that is off by
default, with its note, its issue, the rows it claims and the rows it could hurt, assigned to one
of the four S reads. The 84 pending notes are the seed; a note that is a census, a proposal or an
owner decision is marked *not a switch* in one line. Nothing in S is read before the list is
frozen, and nothing is added to it afterwards.

### S · Settle the switches

Four pinned reads by engine: signature F4 (#2273), conventional F4 (#2274), dispatch rules
(#2275), conversion and point tasks (#2276). Each switch is read on ÷ off on one binary and
on ÷ Z0, on M40's guard rows at 1 and 8 workers and on the rows it claims at 8 and 32. Order
within a read is by claimed gain times rows touched: the ranked cascade first.

Each switch leaves with exactly one verdict.

- **Default:** every gate of §4 passes. The flip keeps a `--no-…` escape and gets a changelog fragment.
- **Kept opt-in:** it wins somewhere and a named row blocks it. The note names the row and the
  issue that would unblock it.
- **Removed:** no row inside the gates gains 1.05×. The code is deleted and the note records the
  last commit that carried it.

Switches interact, so the adopted set is built into one binary and read together (#2277) before
any flip lands. If a guard fails, bisect the set and drop the smallest subset that clears it.
A switch the budget does not reach is listed by name as *unread*; it is not carried silently.

### L · Leads and standing

**Matched cells (#2278).** One 32-worker arm per engine at the selected tier, 4 h and 256 GiB,
Zeebra on the no-flag final tree:

1. `feistel-mimc-r10@w59` by the lex route.
2. `bilinear-8x8-s1@goldilocks`.
3. The D = 16,807 point on Goldilocks Poseidon2 R_P = 3, one verified point.

With returned hours, in order: dense MQ-16 at Goldilocks at matched 32 workers (grobx completed
in 10,971 s at 16, Zeebra in 2,168 s at 32), then MQ-16 at 2³¹ − 1. A comparand that completes
turns its row from a lead into a ratio, and that is recorded as such.

**The panel (#2279).** M43's workstation rows and AIR heights 1–4 at 1, 8 and 32 workers: Zeebra
with no flags, the pinned grobx, and msolve 0.12.0 in its default and `--signature-f4 0` arms
where they differ. Arms rotate inside one reservation. Rankings that change sign across sessions
are withheld.

### P · One verified point on wide systems

Read the first-point orchestrator ([#1981](https://github.com/mfaulk/zeebra/issues/1981)) and
fill-gated projection on the bench host inside #2276: AIR chain heights 1 and 2, both Poseidon2
fields, dense controls and planted MQ. The orchestrator may return *found* or *unknown*; only a
complete route may return *none*. Target: the default point entry returns a verified point on AIR
heights 1 and 2 no slower than grobx's lex pipeline, nine pairs, with no control slower than
1.02×. Then close or re-scope #1895.

### K · The band kernel

A count before a build ([#2280](https://github.com/mfaulk/zeebra/issues/2280)). Replay a
degree-9 and a bounded degree-10 batch of bilinear 9×9, separate memory traffic from arithmetic
in `apply_band`, and rank at most three candidates. Build one only if it projects 1.5× on the
replay. The result is either a faster kernel or a measured ceiling that says whether 9×9 is a
kernel problem or an algorithm problem. Do not contradict #1972, #2250 or
[`2149-elimination-reuse.md`](research/2149-elimination-reuse.md).

### M · What msolve 0.12.0 does

The source study and three-arm recount ([#2257](https://github.com/mfaulk/zeebra/issues/2257))
and the offline score of its hand-over probe ([#2258](https://github.com/mfaulk/zeebra/issues/2258)).
A mechanism reopens only as its own issue with a projected saving. Nothing here is built in M45.

### Scope decisions

- **No four-hour attempt on Poseidon2 R_P = 4 or bilinear 9×9.** #2136 and #2137 stay open and
  unscheduled. A re-attempt needs K's go or a per-batch clock in the stopped record.
- **32 workers stays the primary count.** The 56- and 64-worker questions (#2130, #1762) stay deferred.
- **A switch merged during M45 files its pinned-read issue in the same PR**, so the list does not
  refill behind the read.
- Deferred: GF(2) and GF(256) kernels (#2259), block Wiedemann (#1964), off-shape conversion
  (#1967), the workspace split (#1302), moving the records (#1301).

## 4. Adoption and scoring

Carry forward [M44 §4](MILESTONE-FOUR-HOUR-BARRIER.md#4-adoption-and-scoring) unchanged: no guard
slower than 1.02× Z0, no completed rung regressing to a stop, median paired peak ratio ≤ 1.10 with
every attempt ≤ 1.25, one basis digest a row, verified points only. A speed claim needs nine clean
pairs on a held-out row at matched worker counts. A single clean completion establishes reach.

A **lead** is a verified Zeebra completion on a row where every applicable comparand records a
time or memory stop at the same worker count and tier, with at least one applicable comparand.
Unsupported input, a driver failure or a budget stop is not a stop. Distinct system types count
separately from field ladders. Targets are reported independently, and a package can close with a
measured rejection.

| Tier | Required evidence, on the no-flag final tree with all guards passing |
|---|---|
| Minimum | Every switch on A's list has its verdict. The standing panel is read against msolve 0.12.0 and the pinned grobx. |
| Successful | Held-out bilinear 4×12 T32/T8 ≤ 0.60 with no flags (0.731 today), and one lead. |
| Strong | Leads on two distinct system types, and P's target on AIR heights 1 and 2. |
| Exceptional | Three leads, and K's go rule met: 1.5× on the replay and 1.25× on bilinear 8×8's call at 32 workers. |

## 5. Integration report

[#2281](https://github.com/mfaulk/zeebra/issues/2281) will append the frozen revisions and pins,
the switch table with one verdict a row, the lead cells with every arm's outcome, the panel, the
point breakdown, K's bound, guard and memory results, the budget ledger and the unread list. It
rewrites the standing paragraph of the [status page](guide/status.md), regenerates the research
index, tags the measured commits and releases 0.11.0.

## 6. Integration report (#2281)

**M45 scores Minimum.** Every one of the 35 frozen switches has a verdict and the standing panel is
re-read against msolve 0.12.0 and grobx 0.202.2. *Successful* is missed on one clause: held-out
bilinear 4×12 reads T32 ÷ T8 = 0.675 on the no-flag final tree against 0.60, although the tier's
other clause, one lead, is met. The final tree is `1d0cf1e0` (`m34_matrix` `3ae82ea4…`), read
beside Z0 `7c194615` (`15273c65…`) on reserved CCDs 1–4 in publication mode; 0.11.0 is cut from
`main` thirty merges later, `5eb4e3a7` (`31329d16…`), whose guards were read again. The full read
is [`m45-i-integration.md`](research/m45-i-integration.md); the records are
[`research/2281-integration/`](../research/2281-integration/README.md).

| Tier | Status | Evidence |
|---|---|---|
| Minimum | **met** | 35 switches: 5 default, 8 removed, 19 opt-in with a blocking row each, 3 unread ([`m45-s-combined.md`](research/m45-s-combined.md) §5). The panel: 443 attempts against grobx 0.202.2 and msolve 0.12.0 in two arms ([`m45-l-panel.md`](research/m45-l-panel.md)) |
| Successful | missed | One lead, Feistel-MiMC r10 ([`m45-l-matched-cells.md`](research/m45-l-matched-cells.md)). Bilinear 4×12 T32 ÷ T8 is 0.675 [0.673, 0.676] on nine pairs against 0.60 (0.730 at Z0) |
| Strong | missed | One lead, not two. P's clause holds: a verified point on AIR heights 1 and 2 in 0.447–0.502 of grobx's lex pipeline, nine pairs a cell |
| Exceptional | missed | One lead, not three. K's go rule failed: 2.45× on the degree-10 cascade's replay and 0.988 on bilinear 8×8's call against 1.25 ([`m45-k-band-kernel.md`](research/m45-k-band-kernel.md)) |

- **Pins.** grobx 0.202.2 `4062aef6` through the scored driver `eba286ec…456d`; msolve 0.12.0
  `ee8e27aa` (`dd49faeb…242f`) in two arms, as it ships and `--signature-f4 0`; `comparand_arm`
  `7256d4c4…548e` built at `559a2b7f` ([`m45-a-baseline.md`](research/m45-a-baseline.md) §2.1).
- **Switches.** Defaults: `support_term_sort`, `bilinear_conventional`, the first-point
  orchestrator as the point entry, the moment certificate and parked products, each with a
  `--no-…` escape, and the ranked cascade on bilinear shapes (`ranked_on_bilinear`, a rule built
  during M45). Removed: `narrow_columns` and the projection entry by this milestone's reads, six
  more by citation. Reverted: the dependence team of 16, which read 1.067–1.092 of Z0 on two
  KoalaBear point rows (#2376; size rule #2374). The table with one verdict a row is
  [`m45-s-combined.md`](research/m45-s-combined.md) §5. Unread: R3, R5, P7.
- **Gains on the no-flag tree, against Z0.** Held-out bilinear 4×12: 0.568 at 8 workers and 0.525
  at 32, nine or more pairs (the ranked rule alone: 0.569 and 0.524 on ÷ off; 0.411 on bilinear
  8×8 at BabyBear, one pair). The AIR chain's point: 0.05–0.07. Nine Kipnis–Shamir rows:
  0.005–0.175, and four more that Z0 does not finish in 120 s complete. The D = 16,807 point:
  0.743 [0.724, 0.754] at 32 workers.
- **Guards.** On the final tree, 24 rows at 1, 8 and 32 workers: worst 1.012 of Z0, none over
  1.02; worst median peak 1.093 and worst pair 1.208; one digest a row. On the release
  candidate, 48 cells at 8 and 32 workers: worst 1.010 (`katsura-12@babybear` at 8), none above
  1.015, worst median peak 1.047 and worst pair 1.093; the held-out row's T32 ÷ T8 reads 0.674 on
  three pairs and the AIR point 1.000–1.015 of the final tree.
- **The lead.** Feistel-MiMC r10 at w59 by the lex route, 32 workers, 13,920 s and 256 GiB:
  Zeebra completes in 18.05 s (median of five clean attempts, 0.09 GiB); grobx 0.202.2, the one
  applicable comparand, is stopped at the wall with its solve not returned; msolve refuses the
  field. The row is a chain whose lex basis follows by back-substitution in 1.5 s with no engine,
  and that basis has Zeebra's digest. The lead says grobx's change of order does not finish at
  quotient dimension 59,049; it does not say the row is hard.
- **Ratios, one grobx attempt each, in no speed claim.** Bilinear 8×8 at Goldilocks: Zeebra
  2,691.0 s and 2,694.5 s, grobx 9,578.8 s, 0.281. The D = 16,807 point: 241.7 s against
  8,539.1 s, 0.028. Dense MQ-16 at Goldilocks: 2,217.4 s against 7,246.2 s, 0.306. msolve
  refuses Goldilocks in each. Equal digests and the same verified point.
- **The standing changed against msolve.** Geometric mean of Zeebra ÷ comparand on M43's
  workstation rows at 1 / 8 / 32 workers: grobx 0.905 / 0.760 / 0.224 (0.91–1.01 of M43's standing
  on shared cells); msolve as it ships 0.986 / 0.688 / 0.502, 2.0–2.5× worse than against 0.11.0
  because msolve got faster; msolve `--signature-f4 0` 1.369 / 1.521 / 1.346, ahead of Zeebra by
  2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear 4×12. The 32-worker cells are one session
  and rank nothing until #2439 repeats them (protocol §7.5).
- **Observation, not a lead.** Poseidon2 R_P = 3 at one worker in the panel: Zeebra completes in
  1,682.6 s and grobx stops at the 1,740 s wall, one attempt each. The lead tier is 4 h, 256 GiB
  and 32 workers, and a 57 s margin at the discovery tier does not qualify.
- **What did not work.** The scaling clause (#2444). None of S1–S5 passes the guard gate as a
  default. The dependence team as a default. K: no kernel lands, because a waiting cascade worker
  spins and the scatter is 18–21% of bilinear 8×8's worker time (#2443). msolve's hand-over probe
  takes 2.05× the better pure route and is not built. The AIR chain's basis is 1.4–10.9× behind
  all three comparand arms (#1916). MQ-16 at 2³¹ − 1 was not run.
- **Hours.** 43.03 of 72 P620 hours (plan 66): A 0.28 of 6, S 19.68 of 22, L 18.71 of 22, K 2.98
  of 5, M 0.68 of 0, I 0.70 of 8. The ledger by record set is
  [`m45-i-integration.md`](research/m45-i-integration.md) §6.
- **Deviations.** `scripts/preflight` compiled beside publication jobs in several sessions, which
  cost #2277 38 attempts, voided one #2278 session and flagged one #2276 attempt (#2442); a second
  #2278 session was void on its clock; both were rerun whole. The drain could not run the
  pinned-store manifests (#2421), so the panel and the integration read ran attended. The second
  32-worker panel session is not in this report.
- **Release.** 0.11.0 was cut from `main` at this report's merge, `1b55dac7` (tag `v0.11.0`), and
  published to crates.io on 2026-12-26. Between the measured release candidate `5eb4e3a7` and
  that commit `main` took two factorization merges (#2440, #2447) and a repair of two research
  instruments (#2446); none touches a file the guards run. Before the tag: push CI green on
  `1b55dac7`, and on the release tree on the bench host 5,325 debug tests with msolve required,
  195 doctests and 5,314 optimized tests passed. The nightly of 2026-12-26 was red in four
  research jobs: one instrument the ranked-cascade default had left stale and one test's timing
  assertion (both #2446), and two lost runners (#2167) whose sets pass on the bench host (#2386).
- **Next milestone's inputs.** Filed here: #2444, #2443, #2442, #2439. Open from the packages:
  #2374, #2339, #2325, #2326, #2421, #1916, #1981. Carried over and unscheduled: #2136, #2137,
  #2259, #1964, #1967, #1302, #1301, #997.
