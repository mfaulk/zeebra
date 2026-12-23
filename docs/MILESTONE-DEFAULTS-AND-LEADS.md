# M45 — Defaults and Leads

**Status:** planned 2026-12-23; no M45 measurement exists yet. Tracker [#2270](https://github.com/mfaulk/zeebra/issues/2270).

**Measured at:** `7c194615` (M44's final tree, released as 0.10.0) beside Z0 `9b61b171` for the
[M44 integration read](research/m44-i-integration.md); `2d4da7d0` for the
[M44 frontier](research/m44-f-frontier.md); `7e10f19d` for the
[ranked cascade](research/2137-ranked-cascade-p620.md) and the
[R_P = 4 read](research/2136-rp4-fit-read.md); `b49e7e85` for the
[M43 frontier](research/m43-f-frontier.md); `f51dd22f` (development mode) for the
[first-point orchestrator](research/1981-first-point.md). grobx 0.202.1 `0ac297af`, msolve 0.11.0.
Every measurement quoted here comes from those notes. The M45 figures are targets and budgets.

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
