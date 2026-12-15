# M44 E: blocked Schur complement, selective interreduction and cross-batch reuse, counted (#2149, #2150)

**Verdict:** rejected: no candidate for #2158. No mechanism projects 20% net whole-call savings over package B's winner on the route its row runs. The projection is 0% on every route that the barrier and frontier rows take. On conventional F4's Poseidon2 R_P = 2 and 3, the blocked form `(C A⁻¹) B` does exactly the sweep's products, at 1.6–1.8× its one-thread clock. Every arm that removes work spends more than it saves. Interreducing the reducers first (`C (A⁻¹ B)`) loses 37–74% of the sweep, the best selective threshold 26–55%, and a never-evicting cross-batch store 50–76%. Under the signature engine, which dense MQ and bilinear route to, every arm loses 11–64% of the claim kernel's products. The one positive case is overdetermined dense MQ (2n equations) under conventional F4. There `C (A⁻¹ B)` saves 17–31% of the sweep path's products net, but that family routes to the signature engine, which runs it 3–8× faster at one worker. On the frontier family, `mq-full-N`, the same arm is −11% to +10% under conventional F4. #2158 should return its five hours to F.

**Status:** laptop-scale evidence for M44 package E, 2026-12-15. It covers exact counts on every batch of Poseidon2 R_F = 2, R_P = 0–2 at Goldilocks and on R_P = 3's first 24 batches. It covers overdetermined dense MQ-10 to MQ-18 and `mq-full-9` to `mq-full-12` under conventional F4, and the same families under the signature engine at 2³¹ − 1. It covers bilinear 5×5 whole, and 7×7 and 4×12 to their 55-minute bound (§5). Nothing in the library changed. The instrument is an example.

**Measured at:** `3ced7e72` (bilinear), `72e56236` (Poseidon2, overdetermined MQ), `509b0956` (cross-field calls) and `e76a5d0d` (`mq-full`), kept reachable as tags `measured/2149-bilinear`, `measured/2149-poseidon2-mq`, `measured/2149-cross-field` and `measured/2149-mq-full`. Later commits add options and clocks to the instrument and change no count. Threadripper PRO 5995WX bench host, rustc 1.99.1, `release` profile, one thread a run. **Up to thirteen runs at once, unpinned, no CCD reservation, beside other sessions' builds (load 25–60): every clock is a development figure.** Counts are exact and deterministic. Records: [`research/2149-elimination-reuse/`](../../research/2149-elimination-reuse/README.md), full tables in its `tables.md`.

**Issues:** #2149 and #2150, for #2158; plan `MILESTONE-FOUR-HOUR-BARRIER.md` §3 E.

## 1. The questions

Package B (#2146) found that the Faugère–Lachartre sweep cuts conventional F4's forward-plus-
backward products to 0.79× and makes 85–91% of them row-independent; #2155 is building it.
Package E asks what is left after that, by removing work rather than adding workers.

- **#2149, blocked elimination.** With the reducer block `[A B]` (`A` unit upper triangular on
  the reducer-led columns) and the lower rows `[C D]`, the residual is `S = D − C A⁻¹ B`. Computed
  with triangular solves and a product, how much fill and temporary storage does it carry, how
  singular are its panels, and does it save work over the sweep?
- **#2150, redundant interreduction and reuse.** The sweep applies a reducer, then the reducers
  whose columns that reducer's tail filled, and so on. Inside a batch, reducing selected reducers'
  tails first (a delayed reduction) removes those chains. Across batches, a store of tail-reduced
  reducer rows (Faugère's `Simplify`, the M4GB and M5GB stores) serves them again. How much is
  repeated, what does a store cost, how often is it invalid, and what do signatures forbid?

Prior work: #1031 ([`reduced-multiple-reuse-census.md`](reduced-multiple-reuse-census.md)) found a
store of tail-reduced multiples net-negative on every pinned row, and at most 1.4% net on
overdetermined dense MQ, all in the **forward** order. #835 deferred `Simplify`
([`simplify-reducer-reuse.md`](simplify-reducer-reuse.md)). #1193 rejected a dense blocked echelon
as F4's dense-MQ fix ([`blocked-dense-elimination.md`](blocked-dense-elimination.md)), and #1030
rejected an M4GB build ([`m4gb-m5gb-reference.md`](m4gb-m5gb-reference.md)). None measured these
mechanisms against the sweep, the order #2155 will ship, and none measured Poseidon2.

## 2. Method

`examples/elimination_reuse_replay.rs` runs exact conventional F4 at one worker as #2146's
instrument does, or the signature engine at one worker with every claim kernel captured as #1952
does. Each batch is split into the monic reducer block and the lower rows (the targets, under
signatures). Every arm must reproduce its reference rows exactly before its counts are kept:

| Arm | What it computes | Checked against |
|---|---|---|
| forward | head reduction in row order, then each new pivot row's tail (#2146's `canonical`) | (#2146 checked it against the shipped kernel) |
| sweep | each lower row cleared of every reducer column it may use, in column order; then, f4 only, the echelon and tails | f4: the forward arm's reduced rows |
| `(C A⁻¹) B` | `X = C A⁻¹` by a row triangular solve on the reducer columns, then `S = D − X B` | the sweep, row by row, and its product total |
| interreduced ≥ k | reducers the sweep applied at least `k` times are tail-reduced first, rightmost lead first; the sweep is repeated | the sweep, row by row |
| store | every applied reducer kept tail-reduced under a run-wide key, once; a later hit is served only if, re-reduced against the current block, it equals that batch's own tail-reduced row | the sweep, row by row |

`C (A⁻¹ B)` is the interreduced arm at `k = 1`: every applied reducer is reduced, so no lower row
meets fill in a reducer column. An interreduced arm's **upkeep** is the products of its tail
reductions. A store hit is **exact** (equal as stored) or **reworked** (equal after re-reduction,
whose products are charged). It is **outside** if a stored monomial is not a column of this batch,
and **divergent** if re-reduction gives another row. Those two are invalidations: the row is
discarded with its rework, and the current row is stored in its place. The store's **upkeep** is
every stored row's tail reduction, whether or not it is ever served. The **bound** arm serves every
hit reduced and free, which no store can beat.

Under signatures a reducer applies to a target only at a smaller signature (`Signature::cmp_in`:
grevlex, then index). A reducer's tail is reduced only by reducers of smaller signature than its
own. Reducing a target fully against the reducers its signature admits has a unique result, and a
tail reduction stays inside that set: if `r'` reduces `r` and `r` reduces `t`, then `r'` admits
`t`. So the signature arms are checked by exact equality too. A **blocked incidence** is an entry
at a reducer column whose reducer the target's signature forbids.

Products are multiply-accumulates with the pivot's lead included, as #2146 counts them. On
Poseidon2 the replay reproduces #2146's totals exactly (R_P = 2: 3,056,858,018 forward,
1,343,392,197 backward and 2,998,369,399 sweep products). The example's unit tests pin the blocked
arm against the sweep, every arm on random batches, full tail reduction, signature-safe
interreduction, an exact store hit on a repeated batch, a whole Katsura-5 run and a small
bilinear run under the signature engine.

## 3. #2149: the blocked Schur complement

| Row (conventional F4) | Sweep path / forward | Solve share | nnz X / nnz C | nnz S / nnz D | Dense tiles / sparse `X B` | Singular panels | `(C A⁻¹) B` / sweep, s |
|---|---:|---:|---:|---:|---:|---:|---:|
| Poseidon2 R_P = 2 | 0.79× | 6.0% | 2.59× | 3.72× | 9.8× | 473 of 533 | 1.59× |
| Poseidon2 R_P = 3, batches 1–24 | 0.80× | 3.0% | 2.57× | 4.35× | 12.1× | 577 of 674 | 1.78× |
| dense MQ-16 | 0.67× | 23.5% | 3.29× | 5.51× | 4.9× | 13 of 140 | 1.03× |
| dense MQ-18 | 0.69× | 13.0% | 3.15× | 6.61× | 4.4× | 23 of 223 | 1.73× |
| `mq-full-10` | 0.82× | 12.3% | 2.21× | 4.07× | 5.5× | 133 of 168 | 1.22× |

- **`(C A⁻¹) B` is the sweep, reassociated.** It applies the same reducers with the same factors,
  split at the reducer columns, so its products equal the sweep's in every batch of every row. It
  saves no work. On Poseidon2 the solve is 3–6% of the products and `X B` is the rest.
- **Fill and storage.** `X` holds 2.2–3.3× the nonzeros of `C`, since every fill entry in a
  reducer column is one more application. `S` holds 3.7–6.6× the nonzeros of `D`. The sweep never
  materializes `X`; the blocked form holds it for the product. Over all batches that is 118 MB at
  R_P = 2 and 159 MB on R_P = 3's first 24 batches, at twelve bytes an entry. The largest batch
  holds most of it.
- **Dense tiles do not pay.** Storing every occupied 64 × 64 tile of `X` and `B` dense multiplies
  the product's work by 4.4–12× (24× at R_P = 1, 136× at R_P = 0). A dense kernel would have to
  run that much faster per product than the sparse accumulator to break even, and at Goldilocks it
  has no `f64` trick to draw on (#1193 measured 25 G products a second only below 2²⁶).
- **The panels are singular.** Cut `S`'s columns into 64-wide panels in order. At R_P = 2, 473 of
  533 panels find fewer pivots than both their occupied columns and the rows still unpivoted; at
  R_P = 3, 577 of 674. Half the lower rows reduce to zero (#2146 §3), so a block echelon of `S`
  would need rank-revealing pivoting in almost every panel. The current fallback, a row echelon
  of the swept rows, stays.
- **Clocks.** On one thread the two passes take 1.6–1.8× the fused sweep on Poseidon2 and
  1.0–1.7× on dense MQ (development figures).

The other association, `C (A⁻¹ B)`, is §4's interreduced arm at `k = 1`. It does change the work.

## 4. #2150 inside the batch: interreducing the reducers

Net saving of the interreduced arms against the sweep's products, upkeep charged; full rows in
`tables.md`.

| Row | Tail-chain share of sweep | k = 1 (`C (A⁻¹ B)`) | k = 4 | k = 16 | k = 64 | Reduced rows' nnz, k = 1 |
|---|---:|---:|---:|---:|---:|---:|
| Poseidon2 R_P = 1 | 64% | −251% | −64% | −72% | −7.2% | 4.35× |
| Poseidon2 R_P = 2 | 64% | −74% | −70% | −55% | −80% | 3.48× |
| Poseidon2 R_P = 3, batches 1–24 | 66% | −37% | −34% | −26% | −61% | 4.41× |
| dense MQ-14 (f4) | 66% | +46% | +46% | +46% | +42% | 1.36× |
| dense MQ-16 (f4) | 75% | +64% | +64% | +64% | +64% | 1.60× |
| dense MQ-18 (f4) | 76% | +51% | +51% | +51% | +50% | 2.28× |
| `mq-full-10` (f4) | 62% | −9.5% | −7.9% | −3.7% | −5.9% | 2.29× |
| `mq-full-11` (f4) | 63% | −6.5% | −5.7% | −2.6% | −2.3% | 2.55× |
| `mq-full-12` (f4, 10 of 12 batches) | 66% | +9.0% | +9.0% | +9.6% | +10.3% | 2.84× |
| dense MQ-16 (sig) | | | | | best −26% | |
| `mq-full-12` (sig) | 24% | −127% | | | best −64% | 1.10× |
| bilinear 4×12 (sig, partial) | | | | | best −27% | |

- **Most of the sweep is tail chains.** 62–76% of the sweep's products under conventional F4
  land at columns only fill reached.
- **On Poseidon2, removing them costs more than they cost.** A tail-reduced reducer row is 3.5–4.4×
  as long, and a lower row still meets it once per original entry. So the sweep shrinks by at most
  15% (R_P = 2, k = 1) while the upkeep is as large as the sweep itself. Partial reduction is
  worse: at k = 64 the sweep *grows*, to 1.40× at R_P = 2, because fill now lands on longer rows.
  No threshold is positive above R_P = 0, where the best saves 3.0% of half a million products.
- **On overdetermined dense MQ under conventional F4, it pays.** A batch has a few hundred to ten
  thousand reducers, each used by many lower rows. The upkeep is 2.6–6% of the sweep and the
  reduced rows halve it or better. Net: 46–64% of the sweep, 17–31% of the sweep path's products
  (sweep, echelon and tails), and 0.33–0.64× the sweep's one-thread clock. The threshold hardly
  matters, since almost every reducer is used.
- **On the frontier family it does not.** `mq-full-N` (N equations in N variables, full support;
  M43 ran `mq-full-16`) has 9,000–71,000 applied reducers a run. `C (A⁻¹ B)` nets −11%, −9.5% and −6.5% of the
  sweep at N = 9, 10 and 11. The first 10 of 12 batches at N = 12 net +9–10%, at most 8% of
  the conventional call (465 s, against 11.7 s on the signature route).
- **Under signatures it never pays.** The best threshold loses 12–26% of the claim kernel on
  overdetermined MQ, 11–64% on `mq-full`, getting worse with N, and 15–45% on bilinear. Admissible
  tail reductions lengthen rows by 1.1–2.4× without the reuse that would repay them.
- **What signatures forbid.** Neither MQ family has a single blocked incidence. On bilinear,
  23–34% of the targets keep at least one reducer-column entry their signature forbids: 2,596
  incidences on 5×5, 381,572 on 4×12's first 7 kernels. A single `C A⁻¹` for the batch does not
  exist there; each target has its own admissible set.

## 5. #2150 across batches: a store of tail-reduced rows

| Row | Hits / applied | Reworked | Invalidated | Bound | Served, net of upkeep | Store peak |
|---|---:|---:|---:|---:|---:|---:|
| Poseidon2 R_P = 2 | 74% | 37% | 0 | −20% | −76% | 167 MB |
| Poseidon2 R_P = 3, batches 1–24 | 53% | 25% | 0 | −17% | −50% | 569 MB |
| dense MQ-16 (f4) | 41% | 75% | 0 | +27% | +23% | 14 MB |
| `mq-full-10` (f4) | 83% | 56% | 0 | +5.9% | −26% | 28 MB |
| dense MQ-16 (sig) | 23% | 0 | 0 | −2.8% | −28% | 46 MB |
| `mq-full-12` (sig) | 61% | 0 | 0 | −2.6% | −67% | 266 MB |
| bilinear 5×5 (sig) | 59% | 5% | 0 | −6.6% | −57% | 5 MB |

Shares of the sweep's products (the claim kernel's phase A under signatures). *Reworked* is the
share of hits that needed re-reduction; the store charges twelve bytes an entry.

- **Hits are common, and no store row was invalid.** Across rows, 9–83% of applied reducers had
  been applied and stored in an earlier batch. No stored row had a monomial outside a later batch,
  and none re-reduced to a different row. Under conventional F4 a quarter to three quarters of
  hits needed re-reduction against the current block; under signatures almost none did.
- **Serving them does not save work.** On Poseidon2 R_P ≥ 2 and on every signature row, even the
  bound (every hit reduced and free) *raises* the sweep's products by 2–20%, for the reason in §4.
  Charged for storing every applied row, the store loses 50–76% of the sweep on Poseidon2 and
  27–94% under signatures. Charging only the rows it later serves, it still loses 70% at R_P = 2.
- **Overdetermined dense MQ under conventional F4** is the exception again, at 3–23% net, below
  the in-batch arm on every row. A store adds nothing that a batch's own interreduction does not do
  better.
- **#1032's gates.** #1032's route needs #1030's reference to beat grobx by 1.5× and #1031's census
  to show 25% avoidable work. #1030 was rejected and #1031 disproved. This census does not reopen
  them. Under the signature engine, the M5GB setting, every store arm is negative, and the exact
  hits counted here are the only admissible ones (#1031 §3).

The bilinear 7×7 and 4×12 census runs stopped at their 55-minute bound after 8 of 14 and 7 of 15
claim kernels. Every counted kernel of both is negative on every arm. The uncounted ones are the
largest, past the degree of regularity, where #2147 found the work.

## 6. The projection against the 20% bar

The bar is net whole-call savings over the B or C winner on the row's own route. *Saving* is the
best arm's net products over the route's elimination products (f4: sweep, echelon and tails; sig:
the claim kernel), times the elimination share of a plain call at one worker.

| Row and route | Plain call s | Elimination share | Best arm, net / elimination | Projected call saving |
|---|---:|---:|---:|---:|
| Poseidon2 R_P = 2, f4 | 11.8 | 88% | −47% (k = 16) | 0% |
| Poseidon2 R_P = 3 (batches 1–24), f4 | 2,969.9 | 98% | −21% (k = 16) | 0% |
| `mq-full-10`, sig | 0.25 | 60% | −31% (k = 64) | 0% |
| `mq-full-12`, sig | 11.7 | 81% | −64% (k = 64) | 0% |
| dense MQ-16, sig | 13.1 | 96% | −26% (k = 64) | 0% |
| bilinear 7×7 (partial), sig | 267.5 | 85% | −45% (k = 64) | 0% |
| bilinear 4×12 (partial), sig | 190.0 | 87% | −27% (k = 64) | 0% |
| *dense MQ-16, f4 (off route)* | 97.8 | 99% | +31% (k = 16) | *31%* |
| *dense MQ-18, f4 (off route)* | 507.6 | 99% | +22% (k = 16) | *22%* |
| *`mq-full-12`, f4 (off route, partial)* | 465.5 | 98% | +10% (k = 64) | *8%* |

- **Poseidon2, conventional F4 (the barrier row).** Every arm is negative against the sweep: 0%.
  Package B's own saving (the sweep at 0.79× the forward products, with elimination 99.5% of M43's
  R_P = 4 call) belongs to #2155.
- **The signature engine (bilinear, both MQ families).** Every arm is negative: 0%.
- **Overdetermined dense MQ under conventional F4** clears 20% of a conventional call. That call
  is not the route. Dense quadratic input from 11 variables goes to the signature engine at every
  worker count (`SIGNATURE_CROSSOVER_VARIABLES` is `10..=10`). At one worker that engine took 13.1 s
  on MQ-16 at 2³¹ − 1, and 10.1–14.5 s at Goldilocks in three interleaved calls. Conventional F4
  took 41.7–75.0 s at 2³¹ − 1 and 97.8 s at Goldilocks. Scaling those calls by the sweep's 0.67×
  and this arm's further 0.69× of products leaves conventional F4 at about 19–45 s, still 1.5–4×
  the signature engine. The candidate changes no route. On the frontier family it is negative
  under both engines, and conventional F4 is 25–40× slower there (`mq-full-10`: 8.5 s against
  0.25 s, at different fields).

**No candidate clears 20% on its route. #2158 should not build one and should return the five
hours to F.** If overdetermined dense MQ ever routes to conventional F4, the arm to build is
`C (A⁻¹ B)` inside #2155's sweep: tail-reduce every applied reducer, then sweep. It is exact,
needs no cross-batch state, and took 0.33–0.64× the sweep's clock on those rows.

## 7. Reproducing

Build `--release` at `e76a5d0d` or later, no feature, then run the commands in
[`research/2149-elimination-reuse/README.md`](../../research/2149-elimination-reuse/README.md).
`python3 -B research/2149-elimination-reuse/summarize.py` rebuilds `tables.md`. A census run holds
a batch three to four times over and repeats the sweep six times, so bound large rows with
`--max-batches`.

## 8. The instrument

`examples/elimination_reuse_replay.rs` is an example with no feature of its own, so the
instrument-retirement rule for `research-*` features does not apply. It should leave with #2158's
note, which records its last commit.
