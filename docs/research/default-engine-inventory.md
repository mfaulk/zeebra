# One default engine: the opt-ins and what blocks each (#1354, item 1)

**Verdict:** superseded by [the default-engine decision](m40-d-default-engine.md) for shipping defaults. The inventory records the pre-adoption tree.

**Options read at:** `acdce5362b3a836b90615a57f0c07c34a6c412db`.
**Measured at:** unrecorded: nothing was timed for this note. Every figure is quoted from its linked
source, which names its own commit, so figures in different rows were taken on different engines and
cannot be compared with each other.
**Status:** inventory. No default changes. The last column is a proposal for item 2, which belongs
to the bench host and the owner. §3b (2026-12-05) settles the routing exceptions the default
change has to carry; it times nothing. The default itself moved with #1354's second PR, so where
§1 to §3a say a default call runs conventional F4 they describe the tree they were read at; the
deciding read is [`research/1354-default-engine/`](../../research/1354-default-engine/README.md).

Scope: options that change speed or memory and not the reduced basis. Budgets, diagnostics,
certification and options behind research Cargo features are out.

## 1. The main finding

**The three conditions #937 set for a grevlex-only `Adaptive` default are closed.** The owner kept
`GradedEngine::Adaptive` opt-in after Gate Q failed on T4, T7 and T8
([M32 qualification](m32-qualification.md) §3), and said a grevlex-only default may be proposed once
these are resolved:

| Condition | State | What changed |
|---|---|---|
| #961 graded-lex exhausts memory | closed | The dispatcher sends graded-lex to conventional F4 (`ShippingReason::Order`) |
| #962 no live budget at one worker | closed | The serial cascade charges `max_live_bytes`, the same at every worker count (#1271) |
| #958 katsura-9, M32 against M31 | closed | Not re-read here; see the issue |

The issue's other blockers: #978 (crossover band) and #1186 (limit stops) are closed. **#1249 is
open** for an owner decision. It is not a regression against today's default, because the rows it
names run conventional F4 either way. What remains is a qualification read of `Adaptive` as the
default on the current engine, since Gate Q's figures are from M32.

## 2. Off at `recommended()`

| Opt-in | Last measured effect | What blocks a default | Proposal |
|---|---|---|---|
| `F4Reduction::graded_engine = Adaptive` (and `f4_signature`) | M32, bench host, 16 workers, against F4: 0.46 on Katsura-11 and MQ11, 0.73 on Eco-12; small and unfavourable rows ≤ 1.03 ([note](m32-qualification.md)) | A fresh qualification. MQ10's crossover band is fitted to one row ([note](m32-adaptive-dispatch.md)) | **Read for default**, grevlex only |
| Wider signature routing for spread degrees (#1249; no switch today) | Bench host: dense mixed-degree 0.15 at one worker, 0.34 at 16; near-homogeneous 0.29 at one worker ([note](degree-spread-dispatch.md)) | 14 cells at 16 workers never reached nine clean pairs; near-homogeneous peaks at up to 1.19× RSS against a 1.15× bound | Owner decision on #1249 |
| `F4Lanes::small_prime_lane` (signature, p ≤ 46,337) | Bench host, dev: 0.15 on dense MQ-15 and MQ-18 at one worker ([#1123](../../research/1123-m35-lane-dispatch/README.md)) | Forced on at 16 workers, katsura-8 and cyclic-6 lose 3.6–7.3% ([#945](../../research/945-lane-kernel/README.md)). It has an entry-count threshold but not the 31-bit lane's reuse rule | **Read for default** behind a rule; largest unused gain here |
| `F4Lanes::prime31_lane` (conventional F4) | Laptop, with #1308's rule: Noon-8 0.98, MQ-10 0.83 ([note](f4-lane-rule.md)) | Bench-host read and the RSS item of #1308 | Read under #1308 |
| `F4Lanes::prime64_lane` (conventional F4) | Laptop: 0.55 on Katsura-11 and 0.63 on Eco-12 at Goldilocks, +23% peak RSS on Katsura-11 ([note](m37-f4-accumulator-profile.md)) | Bench-host read, #1409. The signature engine's lane reversed there (next row) | Read under #1409 |
| `F4Lanes::signature_prime64_lane` | **Bench host: rejected.** Beside the column scan, 1.09–1.16 on Katsura, Eco and Chandrasekhar-H and 1.69–1.82 on dense MQ, the opposite of the laptop's 0.46–0.59 ([note](reducer-column-scan.md) §6, #1408) | Failed M37 package K's rule | **Retire, or keep with that reason** |
| `F4Reduction::tail_only_interreduction` | Katsura-11 with echelon tails: 2,880 → 636 MB; level under the shipping default, one unpinned rep ([note](interreduction-cost.md) §3k) | #877: pinned A/B, lex included | Read under #877 |
| `F4Reduction::promote_first` | Products 0.61 on MQ10, 0.77 on Katsura-12, 0.91 on MQ11, 0.96 on Eco-12; walls are unpinned laptop only ([note](exact-pass-promotion.md)) | Bench-host wall read. #1423, which added it, is closed, and a search found no open issue naming it | **Read for default**; needs an issue |
| `F4Reduction::batch_order = FaugereLachartre` | 1.23–1.28× faster on Katsura-11 but 0.94–0.98× on Cyclic-7, 16 workers ([note](residual-split.md) §8) | Regresses Cyclic-7 | Keep: no rule separates them |
| `F4Reduction::reducer_selection` | `LargestLeadingMonomial`: Katsura-7 887 → 3,045 ms (M16). `FewestTerms` regresses 25–30% under grlex, 100–230% under lex ([note](pair-scheduling.md)) | Rejected twice | Keep for ablation, or retire |
| `F4Reduction::reducer_cache` | Counts only; serving was slower and was removed | Not a speed option | Move to diagnostics, or retire |
| `F4Pairs::schedule` | Structural counters improve 7–14.5% on large instances, under M22-I's 20% bar ([note](pair-scheduling.md)) | Below threshold | Keep for ablation, or retire |
| `F4Pairs::max_pairs_per_batch` | A clear win on overdetermined MQ, a clear loss on square Poseidon systems ([note](pair-scheduling.md)) | Input-dependent. grobx's two batch rules miss their 15% gate ([note](batch-size-policy.md)) | Keep: it also bounds the matrix |
| `F4Pairs::hilbert`, limiting modes | Deferral ran 1.28× faster on one Fukuoka row and 214× slower on one Poseidon row ([note](hilbert-driven.md)) | Rejected | Keep for ablation, or retire |
| `F4Pairs::hilbert = CertifiedZeros` | No gate measurement taken ([note](hilbert-count-acceptance.md)) | Unread | Read or close |
| `F4Verification::monte_carlo` | 1.34–2.46× behind grobx's default at one worker ([status](../guide/status.md)) | Probabilistic; opt-in by owner decision | **Keep**: settled |
| `f4_columns_reported` (`ColumnBasis`) | With `id_terms`, 38–52% lower peak, no row slower ([note](m37-id-terms-default.md)) | A different return type, so not a switch | Keep: document as the low-memory call |

`F4Lanes::min_entries` (0) and `F4Lanes::forward_lane_min_reuse` (40) are thresholds of the rows
above and follow them.

## 3. Already adopted

These were opt-ins and are now on at `recommended()` or in `SigF4Options::default()`. The first is
on the issue's own list; the issue's `id_terms` entry is the second.

| Option | Adopted by | Remaining reason for a switch |
|---|---|---|
| `F4Lanes::signature_prime31_lane` | #1273 | Control arm |
| `F4Reduction::signature_id_terms` | #1240 | #933's symbolic replay needs full terms |
| `F4Reduction::signature_shared_coefficients` | #1415 | Control arm; it applies only under `signature_id_terms` |
| `SigF4Options::column_scan` | #1407 | Control arm |
| `SigF4Options::lead_index` | #1434 | Control arm |

They reach a caller only through the signature engine. **A default `f4_with_options` call gets none
of them** while `graded_engine` is `Conventional`, so the first row of §2 decides how much of M35 to
M37 a default call sees.

## 3a. M38's and M39's switches (#1656)

Read at `4851f7293a0c` on 2026-12-05; nothing was timed, and each figure is its source note's.
All of these are fields of `SigF4Options`. `signature_options` (`src/grobner/sigf4/dispatch.rs`)
copies `band` and `shared_coefficients` from `F4Options` and leaves the rest at
`SigF4Options::default()`, so **a caller of `f4_with_options` cannot set the other six under any
engine**: they are reachable only through `sig_f4`, which needs the `research-sigf4` feature.
Every one leaves the basis and the work counters unchanged.

| Switch | Today | Last read | Disposition |
|---|---|---|---|
| `band` (`F4Lanes::signature_band`), #1607 | **on** at `recommended()` since #1610 | Bench host, one worker, 2³¹ − 1: Chandrasekhar-H 1.22×, Eco 1.54×, Katsura-12 1.53×, no read row below 1.17× ([note](m39-b-band.md) §5). It does not run under the parallel cascade (#1641) | **Default**, already. It reaches a default call only when `Adaptive` does. The switch stays as the control arm |
| `shared_coefficients` (`F4Reduction::signature_shared_coefficients`), #1415 | **on** | Adopted in M37 ([note](m37-reducer-row-coefficients.md)); listed in §3 | **Default**, already |
| `row_reuse`, #1608 | off (`None`) | Bench host, pinned: 1.038× on Katsura and 1.028× on dense MQ against Z0, where adoption needs 1.05× on two families; peak RSS at most 1.035× ([note](m39-u-flat-reuse.md) §11) | **Opt-in, research only.** Rejected for adoption by its own gate; no row is slower, so it is kept for M40's symbolic work to re-read, and gets no `F4Options` field |
| `packed_keys`, #1569 | off | Bench host, pinned: 1.03–1.08× on nine rows at 2³¹ − 1, no family with every row at 1.05× ([note](m38-n-symbolic.md) §7); with `row_reuse`, 1.051× and 1.037× | **Opt-in, research only**, for the same reason |
| `narrow_columns`, #1542 | off | A laptop count: Eco-13's peak inside 1.5 × grobx at 2⁶⁴ − 59, short of the 20% cut at 2³¹ − 1 ([note](m38-eco13-peak.md)). No bench-host read | **Opt-in until read.** It is a memory option; D's RSS clause (1.10×) is where it would matter, so read it there or retire it |
| `table_prefetch`, #1410 | off | Laptop only: the call at 0.985–1.008× ([note](monomial-table-probes-m38.md)). The issue's 16-worker read was not taken | **Opt-in until #1410 closes**, then retire unless that read finds 3% |
| `syzygy_levels`, #1570 | off | No pinned read: its stage failed N's go rule ([M38 report](../MILESTONE-SPARSE-LANE.md)) | **Retire, or keep for #1638's count**, which reads the same stage |
| `interreduction_lane`, #1571 | off | No pinned read: its stage qualified on dense MQ only | **Opt-in, research only**, pending #1638 |

`band_min_sparse_percent` (50) is `band`'s threshold and follows it.

What this changes for #1354: with `Adaptive` as the default, a default call gets the band and
shared coefficients and nothing else from M38 and M39, which is the configuration every M39 figure
was read at. No switch in this table has to move for the default to change.

The equality corpus that the default change waits on, with the limit behaviour and the routing
exceptions, is [`adaptive-equality-corpus.md`](adaptive-equality-corpus.md).

## 3b. The routing exceptions, settled (#1354)

The six exceptions of [`adaptive-equality-corpus.md`](adaptive-equality-corpus.md) §6, each with a
rule that names no benchmark or a reason. Nothing was timed for this section. Two facts carry most
of it:

- **Every rule but the last moves an input to conventional F4, never away from it.** Such an
  input runs what the conventional default ran, so D's time and RSS clauses hold for it by
  construction, and the cost of a wrong rule is a saving not taken.
- **A signature-engine size stop is never returned.** The call falls back to conventional F4
  under the caller's limits as written (`ShippingReason::Fallback`), so `Adaptive` stops only
  where conventional F4 stops, and returns conventional F4's own error when it does.

| # | Exception | Settlement | Rule or reason |
|---|---|---|---|
| 1 | `DegreeSpread` keeps Cyclic and Reimer on conventional F4 | **Kept**, with its reason | The rule reads the spread of the nonlinear generator degrees (more than `SIGNATURE_MAX_DEGREE_SPREAD` = 1 apart) and nothing else. Widening the signature route is #1249, an owner decision whose last read left 14 cells unread at 16 workers and one family at 1.19× RSS against a 1.15× bound ([note](degree-spread-dispatch.md)). The deciding read times Cyclic-7 and -8 on both routes for it |
| 2 | `WorkerCrossover` | **Kept**, with its reason | Fitted to one row (#927) and wrong on 11 of 20 held-out cells at 16 workers (#1141), but it reads variables, degree, terms, pure powers and the worker cap, and only ever picks conventional F4. A miss is a saving not taken, so these rows are listed, not regressed. The deciding read times the three 10-variable quadratics it catches on both routes, and the rule goes if the signature engine wins there |
| 3 | `Order`: graded-lex runs conventional F4 | **Kept** | #961: the signature engine passed 8 GiB there. The default changes nothing under graded-lex, the Noon-9 and Noon-10 stops included |
| 4 | GF(2) had no rule (#1674) | **New rule**, `ShippingReason::Packed` | An input conventional F4 may eliminate bit-packed stays on it: characteristic two, every coefficient one (`DispatchFeatures::unit_characteristic_two`), and `Gf2Elimination` other than `Generic` under structured reduction of batch rows. The signature engine has no packed pass and no row has been read where it beats one. A GF(2⁸) input with a coefficient outside GF(2), or a caller who turns packing off, keeps the signature route |
| 5 | The ×10 on a caller's matrix limits (#1386) | **Kept**, documented on `F4Limits` | `max_matrix_rows` and `max_matrix_columns` are stated in conventional F4's matrices. The signature engine is held to ten times them and falls back under the limit as written, so the limit refuses nothing conventional F4 admits. `max_live_bytes` is charged unscaled on every route (#1271) and is the limit that bounds memory. Held to the limit unscaled, Noon-10 stops at the default where it completes at 526,074 rows. #1386's question, what the two defaults should be, is open and unchanged |
| 6 | `max_basis_elements` counts a different basis in each engine | **Kept**, documented on `F4Limits` | The signature basis is neither a multiple of the reduced basis (4.2× on Cyclic-7, 10.8× on Cyclic-8, 1.0× on the dense quadratic) nor always the larger working basis, so no scale is right. The fallback makes the cap mean "stop where conventional F4 stops": `test_a_basis_cap_the_signature_basis_passes_falls_back_to_a_completion` |

**Limit stops under D's rule** ("a limit stop under one engine is a limit stop or a completion
under the other, never a wrong answer"), by limit:

| Limit | Conventional F4 stops | Conventional F4 completes | Asserted by |
|---|---|---|---|
| `max_matrix_rows`, `max_matrix_columns` | `Adaptive` stops with the same error, or completes on the signature route inside ten times the limit | `Adaptive` completes | `equality_corpus` ladders; `test_noon_completes_on_the_signature_route_under_a_conventional_matrix_limit` |
| `max_live_bytes`, `max_live_nonzeros` | the same error, or a completion on the signature route inside the same bytes | completes | ladders; `test_live_budget_that_suffices_at_one_worker_suffices_at_every_team` |
| `max_basis_elements` | the same error, or a completion | completes, by fallback if the signature basis passed the cap | ladders; the test named in row 6 |
| `max_wall_time` | a time stop under either; the fallback gets what remains of the budget | machine-dependent, as any clock is | `test_wall_budget_is_a_typed_error` |
| `max_batches`, `max_pairs_per_batch` | the call is conventional F4 under either option | the same | `graded_engine_tests` |

The one cost the fallback has: an input whose signature run crosses a limit pays for that run
before conventional F4 starts. At the default limits no corpus row takes that route.

**What the default leaves a caller to choose.** `F4Options::conventional()` is the recommended
configuration on conventional F4 under every order, and is what every test and harness that
measures conventional F4 now names, so none of them changed meaning with the default.

## 4. Suggested order for item 2

1. `Adaptive` as the grevlex default, on the small-prime and M36 panels, controls included.
2. `small_prime_lane` behind a reuse rule, read on top of 1.
3. `promote_first` and the two conventional lanes. They matter on rows `Adaptive` keeps on
   conventional F4, and for lex and block orders, so read them after 1 fixes which rows those are.
4. The retirements, in one breaking change.

## 5. Not checked

- No figure was re-measured, and several are laptop or single-run figures, marked as such.
- FGLM, solver and linear-algebra options were not inventoried; the issue's list is F4's.
- The guide page and the default change (items 3 and 4) wait for item 2.
