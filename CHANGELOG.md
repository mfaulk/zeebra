# Changelog

All notable changes to this crate are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the crate follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html): while the version is `0.y.z`, a
change to `y` may break the public API.

Changes merged since the last release are one file each under [`changelog.d/`](changelog.d/) until
the release folds them in below.

## [Unreleased]

## [0.10.0] - 2026-12-23

### Added

- `SignatureTuning::band_width` (#2250): 4 (the default) or 8 targets in a band-cascade claim,
  eight sweeping one 64-byte cell per column. Same basis. Breaking: a struct literal of
  `SignatureTuning` without `..`.
- `F4Reduction::ordered_row_insert` (#2177) and `F4Reduction::indexed_term_sort` (#1941): opt-in
  term handling for conventional F4, off at every preset; the basis is unchanged.
  `BatchOutcome::ordered_candidates` carries a batch's rows under the first. Breaking: a struct
  literal of `F4Reduction` or `BatchOutcome` without `..` must name the new fields.
- `SignatureTuning::ranked_cascade` and `SigF4Statistics::claim_promotion_ranked` (#2156):
  opt-in parallel cascade that admits promoted reducer rows instead of redoing the batch on one
  thread. Off by default. Breaking: exhaustive `SignatureTuning` and `SigF4Statistics` literals
  need the new fields.
- `F4Reduction::fit_parallel_workers` (#2155): a batch too wide for the whole worker team's 64 MiB
  workspace runs on the workers that fit instead of serially; off at every preset. With it,
  `ParallelForwardStatistics::fitted_batches`. Breaking: a struct literal of either without `..`.
- `grobner::memory_forecast` (#2153): an advisory forecast of one batch's payload bytes by
  component and phase (`BatchShape`, `MemoryForecast`, spill candidates, a limit verdict), and
  `PhaseRecorder`, an opt-in observer recording live heap by phase. Breaking: none.
- `grobner::first_point::{solve, solve_batch}` (#1981) seek a verified point under a
  cooperative wall budget and report each attempt. Breaking: none.
- `transform::eliminate_affine_gated` and `FillGate` (#1978): affine elimination that takes a
  substitution only while a bound on the system's term count stays within a factor of the input's.
  `solve_one_projected` solves after it, lifts and verifies the point. Opt-in. Breaking: none.
- `AffineElimination::defined_by` and `AffineElimination::pin` (#1978). Breaking: none.
- `research-team-idle` feature and `m34_matrix --team-idle` (#1953): per-stage busy, waiting and
  empty thread-seconds in signature and conventional F4 replies. Off by default; the probes
  compile out without the feature. Breaking: none.
- `grobner::signature_capture` and `SignatureBatchObserver::capture` (#1952): copy a signature
  claim batch on the small or 31-bit lane and replay it with checked pivots and rows; the
  `signature_matrix` example drives it. Breaking: none (the new trait method has a default).
- `SignatureTuning::interreduction_lane_min_column_entries` optionally gates
  small-prime final interreduction by mean column occupancy (#1949).
  Breaking: exhaustive `SignatureTuning` literals need the new field. Set it
  to zero to preserve existing behavior.
- `SignatureStages::setup_sort` (#1941): on conventional F4 under `F4Diagnostics::measure_stages`,
  the monic basis's term sorts alone, inside `setup`. Breaking: a struct literal of
  `SignatureStages` without `..` must name the new field.
- `F4Reduction::sparse_symbolic` and `MonicBasis::index_sparse_terms` (#1939): above 32
  variables, the serial symbolic closure on support lists. Same rows, columns and basis; off by
  default. Breaking: a struct literal of `F4Reduction` without `..`.
- `F4Pairs::sparse_leads` and `PairQueue::with_sparse_leads` (#1939): above 32 variables, the
  Gebauer–Möller update on support lists, forming a full-width lcm only for a stored pair. Same
  pairs and basis; off by default. Breaking: a struct literal of `F4Pairs` without `..`.
- `evaluate_parallel`, `interpolate_parallel` and `try_interpolate_parallel` (#1367): the forward
  and inverse transforms on a team of worker threads, with results identical to `evaluate` and
  `interpolate`. Power-of-two domains from 2^12 points take the cache-blocked multicore kernel;
  every other case runs the serial transform. Breaking: none.
- `grobner::sig_f4_resumable` and `grobner::sig_f4_checkpointed` (#1228): checkpoint and resume
  for the signature engine at batch boundaries, exact and with cumulative counters, plus
  `SigF4Checkpoint`, `SigF4ResumableError` and `SigF4Resumed`. Breaking: none.
- `PowModRoute::{Shift, Transform, Wrapped}` and new `PowModStats` counters (`shifts`, transforms,
  transform points) for the doc-hidden Frobenius-power hook (#1205). The default route is
  unchanged. Breaking: none for callers; an exhaustive `match` on `PowModRoute` needs new arms.
- `F4Reduction::dense_quadratic_fewest_fl` and `F4Reduction::admits_dense_quadratic` (#997):
  fewest-terms reducers with the Faugère–Lachartre order, only on dense quadratic grevlex input.
  Same basis; off by default. Breaking: a struct literal of `F4Reduction` without `..`.

### Changed

- `F4Pairs::sparse_leads`, `F4Reduction::ordered_row_insert`, `indexed_term_sort` and
  `sparse_symbolic` (#2244) are on at `recommended` and `conventional`, behind their width gates;
  `baseline` keeps them off. The basis is unchanged. Breaking: `reduce_batch` at the default now
  returns generic-path candidates in `BatchOutcome::ordered_candidates`, not `candidates`.
- `examples/comparand_arm` writes `comparand-arm-v2` (#2027): v1's `call_ns` (the process wall)
  is `process_wall_ns`, beside `engine_solve_ns`, `engine_clock`, `engine_stages` and
  `solve_returned`. `tier_arm::Attempt` gains `engine: EngineClock`. Breaking: a struct literal of
  `Attempt`, and a reader of the arm's `call_ns`.
- `grobner::first_point::solve` (#1981) passes each route's wall into F4 as a cancel, and a
  cancelled conventional F4 (`f4_observed`, an observer's `should_stop`) now stops during input
  normalisation and pair seeding, not only once batches start. Breaking: none.
- `DispatchFeatures::sparse_bilinear()`, and so the opt-in `sparse_bilinear_conventional` rule
  (#1858), now needs at least `SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES` (14, new) variables, a
  degree-two share under 2/3 (was 9/10) and at least 6/5 generators a variable (was 5/4). The
  rule stays off by default. Breaking: none.
- `DispatchFeatures::partial_bilinear()`, and so the opt-in `SignatureTuning::bilinear_conventional`
  rule (#1850), now also needs more generators than variables, so square bilinear inputs keep the
  signature route. The rule stays off by default. Breaking: none.
- `MsolveSolver` returns `Unsupported` for a `-l 42` tool cap at 2³¹ − 1 on a host whose C `rand()`
  is Park–Miller (macOS, BSD), where msolve returns a smaller ideal's basis (#1593). glibc hosts
  are unaffected. Breaking: none.

### Fixed

- The conventional F4 pair update no longer forms an lcm for every older element on every push,
  as #1936 made it. The pair set and its order are unchanged. `PairUpdateCounts::lcms` and
  `coprimality_tests` count the full-width update's work again (#2201). Breaking: none.
- `SigF4Options::shared_lane_reducers` (#1595) no longer makes an indirect call per product, which
  had made it up to 1.29× slower at one worker. Breaking: none.
- CCS expansion now counts zero products for an empty matrix row in any factor position
  (#1368). Unrepresentable counts return a limit error even with `max_products` set to
  `usize::MAX`. No API changes.
- F4, Wiedemann and resultant checkpoint writes now preserve occupied temporary files
  and isolate concurrent writes. On Unix they also sync the current directory for a
  bare filename (#1228). Breaking: none.

## [0.9.0] - 2026-12-15

### Added

- `grobner::transform::propagate` (#1983) searches for a verified point by substitution with
  bounded branching. A stalled search can pass its partial assignment to another solver.
  Breaking: none.
- `grobner::first_point` (#1982) distinguishes verified witnesses, certified absence and
  inconclusive stops and records each route's outcome and cost. Breaking: none.
- Experimental `FglmControl::with_parked_products` reuses workers across scalar
  Wiedemann products in one conversion (#1969). Breaking: none.
- Experimental `fglm_to_lex_with_isolated_factors` converts a smaller quotient when monic
  univariate factors use variables absent from every other relation (#1967). Breaking: none.
- `FglmControl::with_moment_certificate()` enables experimental exact verification using fresh
  scalar Wiedemann moments (#1965). Checkpoint sessions keep forward evaluation. Breaking: none.
- `sig_f4_observed` supports stopping after signature rounds. Stage measurement retains each
  round and the cost of a discarded attempt (#1947). Breaking for exhaustive literals of
  `SignatureDispatch` and `SigF4Statistics`, which gain `signature_attempt` and `batch_series`.
- `F4Reduction::reducer_support_mask` (#1937): above 32 variables the first-applicable reducer
  search tests a folded support mask before the exponents; same divisor and basis. On at
  `recommended`. A struct literal of `F4Reduction` must name it. Breaking: that literal only.
- `SymbolicCounts` and `F4Statistics` gain `support_decided` and `support_folded_decided`, counted
  by the divmask probe (#1937). Breaking: a struct literal of either must name them.
- Conventional F4 splits its remainder under `measure_stages` (#1935): setup, selection,
  criteria, pair update and basis insert, in `F4Statistics::signature_stages`. The new field
  `SignatureStages::setup` must be named in a struct literal. Breaking: that literal only.
- `F4Statistics::pair_update` (`PairUpdateCounts`, from `PairQueue::update_counts`) and
  `F4Statistics::inserted_terms` (#1935): always-on counts of the pair update. Breaking: none.
- `F4Statistics::signature_stages` and `SigF4Statistics::remainder` (#1907): a signature call
  outside its symbolic, elimination and interreduction clocks, by stage (`SignatureStages`).
  Breaking: a new public field on both structs, for a caller that builds one exhaustively.
- `SigF4Options::measure_stages` (#1907): reads the per-query criteria clock. Off by default;
  the dispatcher sets it from `F4Diagnostics::measure_stages`. Breaking: none.
- `grobner::stage_heartbeat` (#1907): `start(path, interval)` writes the running basis call's
  stage clocks to a file by rename, so a killed process leaves its last split. Breaking: none.
- `grobner::external::tier_arm` (#1907): grobx or msolve on one instance under a wall, a memory
  ceiling and a worker count, with a typed outcome. Breaking: none.
- `SignatureTuning::sparse_cubic_linear` (#1895), off by default: at one worker, hold
  `sparse_cubic` to inputs with a linear generator (`DispatchFeatures::sparse_cubic_linear()`,
  `DispatchFeatures::linear_generators`), so Poseidon2 at KoalaBear keeps the signature engine
  there. Breaking: a `SignatureTuning` or `DispatchFeatures` literal without `..` needs the field.
- `KnownOrder::two_sylow_generator` (#1894), default `None`: a generator of the 2-Sylow subgroup
  a field keeps as a constant. The 4- and 6-limb prime fields compute one at compile time.
  Breaking: none.
- `FiniteField::double` (#1893): `self + self`, with a default. The 4- and 6-limb prime fields
  override it. Breaking: none.
- `SignatureTuning::sparse_cubic` (#1878), off by default: from two workers, send a sparse input
  whose nonlinear generators all have degree 3 or more (`DispatchFeatures::sparse_cubic()`) to
  conventional F4. Breaking: a `SignatureTuning` literal without `..` needs the new field.
- `linalg::lane::Lane::new_byte` and `Lane::byte_for` (#1792): a byte lane for primes below 256,
  with `u8` pivot values in `u32` or `u16` cells (`ByteCells`). No engine selects it; it is a
  prototype for matrix-level reads. Breaking: none.

### Changed

- Conventional F4's Gebauer–Möller update forms each `lcm(new, old)` once and prefilters its
  divisibility tests by degree and a support mask (#1936). The pair set is unchanged.
  `PairUpdateCounts` gains `prefiltered`, and `lcms` counts one per older element. Breaking: none.
- `SignatureTuning::sparse_cubic` is on by default and holds from one worker (#1895, #1878): a
  sparse input whose nonlinear generators all have degree 3 or more starts on conventional F4.
  Breaking: the default graded route changes for such inputs, and the basis does not.
  `sparse_cubic = false` restores the earlier route.
- `sqrt` on the 4- and 6-limb prime fields no longer draws on its rng and may return the other of
  the two roots (#1894). Breaking: a seeded caller sees different draws after the call.
- `+` on the 4- and 6-limb prime fields is branch-free on x86-64 (#1893), about 3.4 times faster
  on random operands. Results are unchanged. Breaking: none.
- `SignatureTuning::sparse_cubic_linear` is on by default (#1878): at one worker a sparse cubic
  input with no linear generator, which is Poseidon2 at KoalaBear's shape, keeps the signature
  engine. Breaking: a default changes at one worker; the basis does not, and
  `sparse_cubic_linear = false` gives the earlier route back.
- The signature engine's pair loop runs on the call's workers by default (#1874):
  `SignatureTuning::pairs_team`, and so `SigF4Options::pairs_team`, defaults to `true`. Breaking:
  a default changes above one worker; the basis and every count but the lengths of the syzygy
  store's scans do not. At one worker nothing changes.
- The small-prime lane is on by default under its reuse rule (#1843):
  `SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT` is `true`, so `F4Lanes::small_prime_lane` and
  `SigF4Options::small_prime_lane` default to `true` and `small_prime_lane_min_reuse` to 4.
  Breaking: a default changes for primes up to 46,337; the basis does not.
- F4 and signature F4 share `linalg::dispatch` (#1716). Replace the three field
  lane hooks with `LaneOptions::select` at call sites and
  `FiniteField::word_representation` in field implementations.
- Use `Dispatch::for_field` in place of `FiniteField::concurrent_elimination`.
  Enable `research-blocked` to build the blocked prototype and its comparand.
- `FglmOptions::recommended()` routes a dense last operator by `DenseOperatorRule::OperationCount`
  (#1233). The lex basis is unchanged; `conversion_route` changes where the last operator holds
  between about 0.18 and 0.47 of a dense matrix's cells. `QuarterDense` restores the old rule.

### Removed

- Fourteen `research-*` Cargo features whose studies closed (#1303): `research-multirow`,
  `research-sigf4-replay`, `-split`, `-usage`, `-variants`, `research-reuse`, the six
  `research-*-census` features and `research-table-rounds`/`-trace`, with their modules.
  Breaking only for builds that named one; `6f22e1e7` is the last commit carrying them.

### Fixed

- `F4Limits::max_wall_time` (#1867): conventional F4 now reads the limit inside a batch's forward
  pass on workers (`parallel.forward`), stopping with the same `TimeBudgetExceeded`, where a long
  batch used to run to completion past it. Runs without a limit are unchanged. Breaking: none.

## [0.8.0] - 2026-12-11

### Added

- `SignatureTuning::sparse_bilinear_conventional` (#1858), off by default: send a sparse,
  overdetermined bilinear input (`DispatchFeatures::sparse_bilinear()`) to conventional F4.
  Breaking: a `SignatureTuning` or `DispatchFeatures` literal without `..` needs the new fields.
- `SignatureTuning::bilinear_conventional` (#1850), off by default: send a partial bilinear input
  (`DispatchFeatures::partial_bilinear()`) to conventional F4. Breaking: a `SignatureTuning` or
  `DispatchFeatures` literal without `..` needs the new fields.
- Singular and M4GB adapters (#1849) admit GF(16) modulo `t^4+t+1` and GF(256) modulo
  `t^8+t^4+t^3+t^2+1` and refuse every other defining polynomial by name, AES's included.
  `ZeebraSolver::with_binary_instantiation` registers a reference over such a field, and
  `fields::Gf16` / `fields::X4_X_1` name GF(16). Breaking: none.
- `SignatureTuning::small_prime_lane_min_reuse` (#1843): the small-prime lane's per-batch reuse
  rule, read as `prime31_lane_min_reuse` is. `0`, the default, keeps today's behaviour, and the
  lane itself stays off at every preset. Breaking: only a struct literal that names every field.
- `ZeebraSolver::answering_in_msolve_layout` and `skipping_the_quotient_dimension` (#1824): the
  basis in msolve's `-g 2` layout, written on the run's workers, and no quotient-dimension
  invariant. The `zeebra` command line uses both, so it no longer parses its own answer back;
  its output is byte for byte the same. The defaults are unchanged. Breaking: none.
- `F4Reduction::uncounted_forward` (#1818), off at every preset: under `Backend::Adaptive` the
  serial forward pass skips the nonzero count on applications that cannot move the peak. Rows,
  statistics and budget errors are unchanged. Breaking: a literal naming every field.
- `SignatureTuning::pairs_team` (#1806, M42 package T), off by default: the signature engine's
  pair loop reads the syzygy store on the call's workers. `SigF4Statistics::pairs_team_blocks`
  counts the blocks that did. Breaking: a struct literal of either type without `..`.
- `SignatureTuning::narrow_by_terms`, `sparse_high_degree`, `resident_live_share` and
  `team_by_work` (#1805, #1769, #1759): four dispatcher rules sized to the row, each off by
  default, so no route, team or limit changes. Breaking: a `SignatureTuning` literal without
  `..` needs the new fields.
- `ShippingReason::SparseHighDegree`, `DispatchFeatures::sparse_high_degree`,
  `SigF4Statistics::matrix_entries` and `small_team_batches`, `ResourcePolicy::watched_*`, and the
  constants `SIGNATURE_TEAM_WORK`, `SIGNATURE_SPARSE_MIN_DEGREE` and `SIGNATURE_SPARSE_DENSITY`
  for those rules. Breaking: a `SigF4Statistics` literal without `..` needs the new fields.
- `FglmOptions::dependence_workers` and `with_dependence_workers` (#1779): a team for the classical
  walk's dependence stage, with the lex basis and every counter unchanged at every count. Off (1)
  in every preset; `m34_matrix --dependence-workers N` sets it. Breaking: only a struct literal
  that names every field.
- `FglmOptions::wiedemann_workers` and `with_wiedemann_workers` (#1779): a team for the Wiedemann
  route's operator–vector products, with the answer and every counter unchanged at every count.
  Off (1) in every preset until M42's adoption read; `m34_matrix --wiedemann-workers N` sets it.
  Breaking: only a struct literal that names every field.
- Opt-in border-batch memory bounds (#1778, M42 package O): `BorderBatch::max_live_bytes`,
  `BorderBatch::closure` (`ClosureRows`), `ResourcePolicy::border_batch`,
  `FglmOptions::with_border_ceiling`. Defaults are unchanged. Breaking: a struct literal of
  `BorderBatch` or `BorderBatchStatistics` (`peak_closure_bytes`, `peak_live_closures`).
- `SolveOptions::measure_stages` and `SolveStatistics::stages` (#1803): a solve's basis, operators,
  sequence, dependence, extraction and check clocks, as `SolveStages`. Breaking: an exhaustive
  `SolveOptions` or `SolveStatistics` literal; `..Default::default()` is unaffected.
- `SignatureTuning::coprime_stop` (#1538), off by default: the signature engine stops once its
  minimal leads are pairwise coprime and every input reduces to zero by them, with the same basis.
  `SigF4Statistics::coprime_stop`, `coprime_stop_checks`, `coprime_stop_products`. Breaking: a
  struct literal of `SignatureTuning` or `SigF4Statistics`.
- `FglmOptions::dense_operator_rule`, `DenseOperatorRule` and `with_dense_operator_rule` (#1233):
  `OperationCount` routes a dense last operator by the two conversion routes' counted work.
  `QuarterDense`, the rule so far, stays the default in every preset.
  Breaking: only a struct literal that names every field.

### Changed

- `SignatureTuning::pairs_team` (#1874), still off by default: a block's syzygy-store drops are
  marks compacted once a block, blocks hold 64 elements, and `rejected_koszul` and
  `rejected_zero_row` now each equal the serial loop's, not only their sum. Breaking: none.
- `SignatureTuning::interreduction_lane` (#1840) now also takes primes up to 46,337: the final
  interreduction sweeps in the small lane (`u16` values, `u32` cells), as `small_prime_lane`'s
  batches do. Still off by default; the reduced basis and every counter are unchanged. Breaking:
  none.
- `FglmOptions::wiedemann_workers` (#1828) now also puts the Wiedemann certificate's and closure
  test's forward products on its team; the verdict, the lex basis and every counter are unchanged.
  Still off (1) in every preset. Breaking: none.
- `FglmOptions::dependence_workers`' operator products split the operator's columns and sum one
  buffer a member, in place of blocks of output rows (#1828); the answer is unchanged.
  Breaking: none.
- `SignatureTuning::narrow_by_terms`, `sparse_high_degree` and `resident_live_share` are on by
  default (#1805): a sparse input of degree five or more goes to conventional F4, a narrow input
  of 1,000 terms or more to the signature engine, and under a memory ceiling the signature
  route stops on resident memory and not on its live share. Breaking: no API; routes change.
- The `zeebra` command line prints a basis in about a third of the time it took outside the engine
  (#1800), byte for byte the same output; `-t` also spreads printing a large basis over the workers,
  and `-v` adds `[zeebra] cli …` stage clocks. `polynomial_to_string` is faster. Breaking: none.
- `GradedEngine::Adaptive` holds a signature input to `SIGNATURE_SMALL_TEAM` workers only when it
  also has fewer than the new `SIGNATURE_SMALL_TEAM_TERMS` (1,000) terms (#1784): a long input in
  few variables, such as MinRank d = 3, q = 8, now keeps the caller's worker count. Breaking: none.
- `FglmOptions::recommended()` sets `wiedemann_workers` to 16 (#1779): the Wiedemann route shares
  its operator–vector products across up to sixteen threads. The lex basis and every counter are
  unchanged; `with_wiedemann_workers(1)` restores one thread.

### Fixed

- The `zeebra` solver adapter (and its command line) caps the conversion's border-batch and
  Wiedemann teams at the run's worker limit, as it already capped F4's; a one-worker row could
  use up to 16 threads building the conversion's operators (#1779).
- `RuntimePrimeField` arithmetic no longer branches on its modular corrections on x86-64 (#1742),
  so the `zeebra` command line at a prime it does not build in, BabyBear among them, runs level
  with the built-in primes there: Cyclic-7 had run 2.5x slower. Breaking: none.
- Under `GradedEngine::Adaptive` a signature-route run's `F4Statistics` now carries the stage
  clocks (under `measure_stages`), reducer and zero rows and the basis peak (#1680). Breaking: none.

## [0.7.0] - 2026-12-09

### Added

- `ResourcePolicy` and `with_memory_ceiling` on `F4Options`, `FglmOptions` and `SolveOptions`
  (#1730): the live budget, the matrix caps of both engines, the quotient-dimension cap and the
  operator and span budgets derived from one memory ceiling. With none stated every limit is as
  before. Breaking: none.
- `F4Error::exhausted_resource`, `FglmError::exhausted_resource` and `ExhaustedResource` (#1730):
  the resource a stop names. Also `util::resident_bytes` and `grobner::parse_memory_size`.
  Breaking: none.
- `zeebra --memory-ceiling <size>` (#1730), such as `64G`. Breaking: none.
- Left-hand scalar multiplication for 384-bit prime fields, binomial extensions, binary towers,
  and runtime prime fields across polynomials, matrices, and vectors (#1718).

### Changed

- Under a memory ceiling the resident check also runs in final interreduction, on both engines,
  and at a conversion's safe points (#1744). With no ceiling nothing is read. Breaking: none.
- `FglmOptions` gains a public field `memory_ceiling` and `FglmError` a variant
  `MemoryCeilingExceeded` (#1744). Breaking: a struct literal naming every field, or an
  exhaustive `match`, needs the new member; `..FglmOptions::default()` and a wildcard arm do not.
- `grobner::external::corpus::dense_mq_shaped` (#1731) accepts every prime below 2^64, and GF(2)
  below full density; it refused 2^63 and above. A full-density GF(2) row panics, as before.
  Existing rows and their digests are unchanged. Breaking: none.
- `F4Limits` and `SigF4Options` gain a public field `memory_ceiling`, `F4Error` a variant
  `MemoryCeilingExceeded` and `StopKind` a variant `Memory` (#1730). Breaking: a struct literal
  naming every field, or an exhaustive `match` on either enum, needs the new member; `F4Limits {
  .., ..F4Limits::default() }` and a wildcard arm are unaffected.
- F4 dispatch and direct signature F4 share `SignatureTuning` (#1715). Breaking:
  options are non-exhaustive and support `configured` builders. Signature tuning
  and research controls move to subgroups, and shared statistics use `F4Work`.
  Run `tools/migrate-f4-options.py signature` to migrate older options literals.
- Experimental `SigF4Options::shared_lane_reducers` (#1595) shares sparse 31-bit
  lane reducer coefficients with the signature basis. Breaking: explicit
  `LaneRow` type annotations now take the field type as `LaneRow<F>`.

### Removed

- `PrimeFieldElement128`, `Zp221360928884514619393` and `integers::U256` (#1719), deprecated since
  0.1.0. Breaking: use `PrimeFieldElement256` with a two-limb `PrimeModulus256`, as `Proth68Fr`
  does.

## [0.6.0] - 2026-12-06

### Added

- `SigF4Options::interreduction_team` and `F4Lanes::signature_interreduction_team` (#1655): the
  signature engine's final interreduction sweeps its minimal elements on the call's workers. The
  basis and every work counter are unchanged; `SigF4Statistics::interreduction_team` counts the
  threads the sweep ran on. On by default (`F4Options::recommended()`,
  `SigF4Options::default()`), off at `F4Options::baseline()`: 1.42× on dense MQ's 8-worker call,
  no kernel row slower at one worker (`docs/research/m40-n-interreduction-team.md`). Breaking: an exhaustive `SigF4Options`,
  `F4Lanes` or `SigF4Statistics` literal needs the new field.
- `SigF4Options::parallel_symbolic`, `F4Reduction::signature_parallel_symbolic` and
  `SigF4Statistics::symbolic_pieces` (#1652): above one worker, symbolic preprocessing's rows are
  built on the team, round by round, with the basis, the matrices and every counter unchanged.
  On by default (`F4Options::recommended()`, `SigF4Options::default()`), off at
  `F4Options::baseline()`: 1.20–1.27× on the 8-worker call on three kernel families
  (`docs/research/1652-parallel-symbolic.md`). Each adds a public field, which breaks a struct
  literal of its type.
- `F4Statistics::signature_band_rows` (#1639): the targets an Adaptive solve's signature engine
  reduced four to a sweep. Zero off the signature route, with `F4Lanes::signature_band` off, and
  above one worker unless `F4Lanes::signature_band_cascade` is on.
- `F4Options::conventional()` and `F4Reduction::conventional()` (#1354): the recommended
  configuration with `GradedEngine::Conventional`, so a caller, test or measurement of
  conventional F4 names it and does not inherit whatever the default engine is.
- `ShippingReason::Packed` and `DispatchFeatures::unit_characteristic_two` (#1674): under
  `GradedEngine::Adaptive` an input conventional F4 may eliminate bit-packed (characteristic two,
  every coefficient one, `Gf2Elimination` other than `Generic`) runs conventional F4. The
  signature engine has no packed pass. `DispatchFeatures` gains a public field, which breaks a
  struct literal of it.
- `SigF4Options::band_cascade` (#1641): under `parallel_cascade` a worker claims four adjacent
  targets and sweeps them as one band in both of the cascade's passes, on the batches `band`
  sweeps. `F4Lanes::signature_band_cascade` sets it under `GradedEngine::Adaptive`. The basis
  and every work counter are unchanged. On by default (`F4Options::recommended()`,
  `SigF4Options::default()`), off at `F4Options::baseline()`: with #1649's kept rows, 1.16–1.17×
  on Eco-13 and 1.39–1.41× on Katsura-13 on the 8-worker call
  (`docs/research/1641-cascade-band.md`). Breaking: an exhaustive `SigF4Options` or `F4Lanes`
  literal needs the new field.
- `SigF4Options::keep_cascade` (#1649), on by default: under `parallel_cascade`, a batch in
  which the serial pass would promote a reducer row keeps the cascade's rows when no promoted
  row ends as an element, and is redone on one thread otherwise, as before.
  `F4Reduction::signature_keep_cascade` sets it under `GradedEngine::Adaptive`. The basis and
  every work counter are unchanged. On at every preset: 1.39× on Eco-12 and 1.49× on Eco-13 at 8
  workers over M40's Z0 (`docs/research/1649-keep-cascade.md`).
  `SigF4Statistics::claim_promotion_kept`, `claim_discarded_products` and `claim_promoted`
  count the batches kept, the products the cascade spent on batches it abandoned, and the time
  spent on promoted rows. Breaking: an exhaustive `SigF4Options`, `F4Reduction` or
  `SigF4Statistics` literal needs the new fields.

### Changed

- **The default engine under a graded order is `GradedEngine::Adaptive`** (#1354, M40 package D).
  `F4Options::default()`, `F4Options::recommended()`, `GradedEngine::default()`, `f4`, the solvers
  built on them and the `zeebra` command (`--engine adaptive` is now its default; `--engine f4`
  selects conventional F4) run the pre-solve dispatch: the signature engine on grevlex inputs
  with six or more variables and nonlinear degrees within one of each other, conventional F4
  elsewhere, under lex, weighted and block orders, and as the fallback from a signature-engine
  size limit. The reduced basis is the same, coefficient for coefficient
  (`docs/research/adaptive-equality-corpus.md`). What changes for a caller:
  - `F4Statistics` on the signature route carries batches, matrix extents, elements added,
    `signature_band_rows` and `max_live_nonzeros`; the stage clocks and counters are zero, and
    `graded_route` is `Some`.
  - `max_matrix_rows` and `max_matrix_columns` admit ten times the caller's value on the
    signature route, so Noon-9 and Noon-10 complete at the defaults where they stopped on
    `TooManyColumns`. No call stops where conventional F4 completes.
  - `f4_decomposed` reads its cancel flag between components on the signature route.
  - `F4Options::conventional()` restores the previous default; `F4Options::baseline()` is
    unchanged. `docs/guide/grobner-bases.md`, *What a default call runs*, has the rules.
  - The signature route runs with the switches `recommended()` sets, M40's
    `signature_parallel_symbolic`, `signature_band_cascade`, `signature_keep_cascade` and
    `signature_interreduction_team` among them.
- `randomized_output_check` (#1190) finds the monomials its reductions reach once a call, and
  each repetition reduces a dense vector over them in place of a hash map and a heap. The report
  is unchanged, draw for draw. The check is 2.3–2.8× faster at 2³¹ − 1 and 4.4–4.5× at 541 on
  Katsura and Eco (laptop, unpinned), which makes `ReplayTrace::apply` 1.5–2.6× faster there.
- `SigF4Options::row_reuse`'s buffer is charged to `SigF4Options::max_live_bytes` (#1634): the
  handles an elimination holds count with the batch's fixed bytes, on either cascade, and
  `SigF4Statistics::claim_peak_live_bytes` includes them. A run could hold up to a sixteenth more
  than the limit before. The switch is off by default.
- `GradedEngine::Adaptive` (#1354): a call that sets a Hilbert-driven pair mode
  (`F4Pairs::hilbert` other than `Off`) stays on conventional F4, as one with `max_batches` or
  `max_pairs_per_batch` already did. On the signature route `F4Statistics::max_live_nonzeros` is
  the peak charge against the live budget in entries, where it was zero, and
  `graded_route.dispatch` is zero unless `F4Diagnostics::measure_stages` is set, so two runs'
  statistics compare equal. `F4Limits` documents what `max_matrix_rows`, `max_matrix_columns`
  and `max_basis_elements` mean on the signature route; none of them changed.
- `util::build_profile()` and the stamp embedded in every artifact carry `incremental=true` or
  `incremental=false` before `rustflags=` (#1629): whether cargo compiled the build incrementally,
  from `CARGO_INCREMENTAL` and the profile. `tools/bench-job` refuses an incremental arm beside a
  non-incremental one (`docs/guide/benchmarking.md`, *Incremental compilation*).

## [0.5.0] - 2026-12-05

### Added

- `grobner::sig_f4_monte_carlo` (#1184, #1496), a prototype: the signature engine with a
  randomized zero test, returning a `ProbabilisticBasis`. `SigF4Options::sketch_zeros` carries its
  `SketchZeros` (seed, sketch vectors, a cap on tested nonzero rows, a batch gate, an optional
  output check); it is `None` by default and the exact signature entry points refuse it. The mode
  is one worker only: above one, or with `parallel_cascade`, it fails with
  `SigF4Error::Unsupported` and does not fall back to the exact engine. `SigF4Options`,
  `SigF4Statistics`, `SketchZeros`, `SketchState` and `SketchStatistics` are exported from
  `grobner` for it. A false zero here also prunes later pairs; see `docs/guide/grobner-bases.md`,
  *Probabilistic bases*, and `docs/research/m37-sketch-lane-kernel.md`.
- `SigF4Options::table_prefetch` and `sigf4::TablePrefetch` (#1410), off by default: the signature
  engine's symbolic stage hints the monomial table's slots and entries ahead of its lookups,
  rolling a distance ahead or sixteen terms at a time. The basis and every work counter are
  unchanged (`docs/research/monomial-table-probes-m38.md`).
- `SigF4Options::narrow_columns` (#1542), off by default: a shared reducer row holds its columns in
  two bytes each when the batch has at most 2^16 columns. The basis and every counter are
  unchanged; Eco-13's heap peak at 2⁶⁴ − 59 is 11% lower (`docs/research/m38-eco13-peak.md`).
  Under `research-sigf4`, `SigF4Statistics::held` counts what each serial batch holds.
- `SigF4Options::band` and `band_min_sparse_percent` (#1607): a batch in the 31-bit lane reduces
  its targets four to a sweep, one 256-bit step per pivot entry where the CPU has AVX2.
  `F4Lanes::signature_band` sets it under `GradedEngine::Adaptive`, and
  `SigF4Statistics::band_rows` counts the rows swept. The basis and every work counter are
  unchanged (`docs/research/m39-b-band.md`). On by default; see *Changed*. Breaking: an
  exhaustive `SigF4Options`, `F4Lanes` or `SigF4Statistics` literal needs the new fields.
- `SigF4Options::interreduction_lane` (#1571), off by default: the signature engine's final
  interreduction sweeps in the 31-bit lane over a prime above 46,337 and below 2^31. The basis and
  every counter are unchanged (`docs/research/m38-n-interreduction.md`).
- `SigF4Options::syzygy_levels` (#1570), off by default: the signature engine's syzygy store
  answers its covering checks from an index by exponent level. The basis and every count but the
  store's masks and divisibility tests are unchanged (`docs/research/m38-n-bookkeeping.md`).
- `SigF4Options::packed_keys` (#1569), off by default: the signature engine's monomial table keys
  each monomial by its exponents packed into a `u128`, so a symbolic lookup needs no monomial
  product or exponent compare on a hit. The basis and every work counter are unchanged
  (`docs/research/m38-n-symbolic.md`).
- `SigF4Options::row_reuse` and `sigf4::row_reuse` (#1608), off by default: the signature engine
  keeps each batch's rows as two-byte batch-local handles, up to the given bytes, and serves a row
  the next batch builds again by one table read a term. The basis and every work counter are
  unchanged at any worker count. `SigF4Statistics::row_reuse` reports what was served and held.
  Breaking: an exhaustive `SigF4Options` or `SigF4Statistics` literal needs the new field
  (`docs/research/m39-u-flat-reuse.md`).
- `SigF4Statistics::elimination_setup`, `elimination_settle` and `elimination_prereduce`
  (#1609): the two parts of the signature engine's elimination clock that run on the calling
  thread at every worker count, and the wall of design 2's parallel pass on a batch that takes
  it, beside `claim_phase_a` and `claim_cascade`. Breaking: an exhaustive `SigF4Statistics`
  literal needs the new fields (`docs/guide/benchmarking.md`, *Stage clocks above one worker*).
- The `zeebra` command line takes `--engine adaptive` (#1566): the graded basis by the dispatcher
  (`GradedEngine::Adaptive`) in place of conventional F4, which stays the default
  (`docs/guide/cli.md`).

### Changed

- The optional grobx adapter follows grobx 0.202.1 (#1549):
  `grobner::external::grobx::PINNED_REVISION` is that release's commit, and the adapter accepts
  the driver's contract 2 reply, which has no checker echo. A driver built at the earlier pin is
  refused (`docs/guide/external-engines.md`, *grobx*).
- The four-row band is on by default (#1607, #1610): `SigF4Options::band` at
  `SigF4Options::default()` and `F4Lanes::signature_band` at `F4Options::recommended()`, the
  default; `F4Options::baseline()` keeps it off. A one-worker solve at a prime between 46,337 and
  2^31 that takes the signature engine sweeps the lane batches whose reducer block is at least
  half sparse-stored. The basis, the batches and the work counters are those of the switch off;
  more than one worker, 64-bit primes and the randomized zero test run as before. Measured
  1.22× on Chandrasekhar-H and 1.54× on Eco at 2³¹ − 1 against the milestone baseline
  (`docs/research/m39-b-band.md`), and 1.26× on Chandrasekhar-H, 1.52× on Eco and 1.75× on
  Katsura at BabyBear, with dense MQ-12 2% slower
  (`docs/MILESTONE-BAND-ELIMINATION.md` §13.3, measured at `55320494`); `band: false` or
  `signature_band: false` restores the one-row pass.
- The four-row band takes a NEON step on aarch64 (#1640), where it had run the one-row step on
  each of a cell's four rows. On an Apple M4 Pro at 2³¹ − 1 and one worker that step read 0.98×
  of the band off on Katsura-12; the NEON step reads 1.28× on Katsura-12 and Eco-12 and 1.14× on
  Chandrasekhar-H 12, unpinned laptop ratios. The basis and the counters are unchanged, and
  x86-64 is untouched (`docs/research/1640-band-aarch64.md`).

## [0.4.0] - 2026-12-03

### Added

- `grobner::ReplayTrace` (#1190), experimental: `learn` records what a conventional-F4 run kept, and
  `apply` replays it on another instance of the same shape. Every computed pivot is checked, and the
  finished basis passes a randomized check or the exact certificate, or full F4 runs. A replayed
  basis is a `ProbabilisticBasis` under the new `ProbabilisticRoute::TraceReplay`. No existing entry
  point uses it (`docs/guide/grobner-bases.md`, *Replaying a trace*).
- `grobner::resultant::bivariate_resultant_checkpointed` (#1228): the reference and predicted
  resultant routes, with their completed sample determinants kept in a file. A killed run continues
  from it (`docs/guide/solving-systems.md`, *Checkpointing a conversion or a resultant*).
- `grobner::fglm_to_lex_resumable` and `fglm_to_lex_checkpointed` (#1228): an FGLM conversion that
  saves its scalar Wiedemann Krylov sequence, in memory on an `FglmControl` stop or in a file on a
  `StepCheckpointSchedule`. The classical walk has no checkpoints.
- `Zeebra.jl` (#1355), in `bindings/julia`: `groebner_basis`, `solutions` and `eliminant` on an
  Oscar, Nemo or AbstractAlgebra ideal over a prime field, through the `zeebra` binary
  (`docs/guide/julia.md`).
- Python bindings (#1344), in `bindings/python`: `groebner_basis`, `lex_basis`, `eliminant`,
  `solutions` and `one_solution` over any prime up to 2^31 - 1, Goldilocks, and the BN254 and
  BLS12-381 scalar fields, with budgets and typed exceptions (`docs/guide/python.md`). A separate
  PyO3 crate, so the core crate gains no dependency.
- `zeebra::halo2` (#1368): reads the JSON that halo2 (zcash) renders for a circuit under
  `unstable-circuit-fixtures`, and lowers its gates, copies and fixed-table lookups to `Ccs`
  (`docs/guide/r1cs.md`, *halo2 circuits*).
- `zeebra::air` (#1368): reads the JSON of Plonky3's base-field symbolic constraints and lowers it to
  `Ccs` over a trace of fixed height (`docs/guide/r1cs.md`, *Plonky3 AIRs*).
- `zeebra::uniqueness` (#1368): `unique_at` and `unique_everywhere` ask whether a constraint system's
  inputs force a wire, over any R1CS, CCS or ACIR expansion (`docs/guide/r1cs.md`, *Witness
  uniqueness*).
- `RuntimePrimeField::replace_modulus` (#1344): changes the runtime modulus between solves, under a
  stricter `unsafe` contract than `set_modulus`, which still refuses to change one.
- The `zeebra` command line serves Goldilocks and the BN254 and BLS12-381 scalar fields at 1 to 10
  variables (#1345), and reads a characteristic of any size. `ZeebraSolver::run_over::<N, F>` is the
  library route: it names the field by its type, so the characteristic need not fit a `u64`.
- `sage-zeebra` takes `transport="inprocess"` (#1512), or `ZEEBRA_TRANSPORT=inprocess`, and then
  calls the `zeebra` Python package and not the binary. The subprocess stays the default.
- `sage-zeebra` (#1345), in `bindings/sage`: `groebner_basis`, `variety` and `eliminant` on a Sage
  ideal over a prime field, through the `zeebra` binary (`docs/guide/sage.md`).
- `fields::PrimeFieldElement384` and `PrimeModulus384` (#1369): prime fields of up to 384 bits, with
  `Bls12_381Fq` and `Bls12_377Fq` declared. The 4-limb fields are unchanged.
- `zeebra-differential --ideal-operations` (#1356): compares `saturate`, `ideal_quotient`,
  `intersect` and `saturate_by_variable` with Singular. 48 recorded cases run in CI.
- `F4Options::signature_id_terms` (#1240), on at every preset: passes `SigF4Options::id_terms`
  through `GradedEngine::Adaptive`. Adding the field breaks an exhaustive `F4Options` literal;
  `..F4Options::default()` is unaffected.
- `SigF4Options::shared_coefficients` and `F4Reduction::signature_shared_coefficients` (#1415),
  both on by default: a signature-engine reducer row holds its columns and a reference to its
  basis element's coefficients, in place of a copy of every term. The basis and every count are
  unchanged; the call's peak falls by 17–57% on the rows measured and no row is slower. Adding
  the fields breaks an exhaustive `SigF4Options` or `F4Reduction` literal;
  `..Default::default()` is unaffected.
- `grobner::ColumnBasis` and `grobner::f4_columns_reported` (#1342): the Gröbner basis as sparse
  rows over one shared, descending monomial list, at `size_of::<(u32, F)>()` bytes a term, beside
  the `Vec<MultivariatePolynomial>` entry points, which are unchanged. On
  `GradedEngine::Adaptive`'s signature route the reduced rows are returned as they are and no
  hash-map polynomial is built; other routes convert. `ColumnBasis::into_polynomials` gives the
  same polynomials in the same order (`docs/research/m37-output-type.md`).
- `acir::Acir` (#1368): reads the ACIR text `nargo compile --print-acir` prints and lowers `main` to
  `ccs::Ccs`. `RANGE`, `AND` and `XOR` lower by bit decomposition, and memory by one selector per
  cell; the databus, calls and the other black boxes are refused (`docs/guide/r1cs.md`, *Noir
  circuits*).
- `ccs::Ccs` (#1368): customizable constraint systems, with `Ccs::from_r1cs`, assignment checking,
  and expansion to the same `r1cs::Expansion` that R1CS produces.
- `zeebra --task saturate --by <g>` (#1357): the saturation `I : g^∞` from the command line, by
  the Rabinowitsch construction on the `eliminate` path.
- `F4Options::forward_lane_min_reuse` (#1308), 40 at every preset, and
  `F4Options::FORWARD_LANE_MIN_REUSE`. With `prime31_lane` or `prime64_lane` set, a batch's serial
  forward pass takes the lane only when the batch before it did at least that many row operations
  per matrix row. `0` restores the forced pass. The lanes stay off by default
  (`docs/research/f4-lane-rule.md`).
- `grobner::{saturate, saturate_by_variable, ideal_quotient, intersect}` (#1356): saturation,
  ideal quotients and intersections by elimination, under the caller's order and F4 budgets.
- `F4Options::prime64_lane` (#1409), off at every preset. It runs conventional F4's serial
  structured forward pass in the 64-bit lane (`u128` cells, one reduction per column) for a prime
  from 2^32 up whose field offers it, such as Goldilocks or 2^64 - 59. The echelon form and the
  basis are unchanged. On a laptop, Goldilocks Katsura-11 and Eco-12 ran in 0.55-0.63x the time
  (`docs/research/m37-f4-accumulator-profile.md`).
- `zeebra --task eliminate --eliminate <k>` and `zeebra --task dimension` (#1357): the
  elimination ideal of the first `k` variables, and the Krull dimension, degree and Hilbert series.
- Binary tower fields (#1371): `BinaryTower8`, `16`, `32`, `64` and `128`, as
  `fields::BinaryTower<T>`, in Binius's tower and basis.
- `fields::Mersenne31Complex3` (#1371), the cubic extension of `Mersenne31Complex` by Plonky3's
  `x³ − 5i`. `BinomialExtension` and `binomial_extension!` now take any base field of order below
  2⁶⁴, and the macro takes a `W` that is an expression in parentheses.
- Binomial extension fields (#1371): `BabyBear4`, `KoalaBear4`, `Goldilocks2`, `Goldilocks3` and
  `Mersenne31Complex`, as `fields::BinomialExtension`, with binomial-modulus multiplication, a
  precomputed Frobenius, norm-based inversion, and the `binomial_extension!` macro.
- `grobner::external::ZeebraCliSolver` (#1316): the `zeebra` binary as a subprocess comparand,
  id `zeebra-cli`, for the basis task under the same supervisor and RSS accounting as msolve.
- `zeebra --probabilistic`, with `--error-bound` and `--seed` (#1336): the `gb`, `lex` and
  `eliminant` tasks compute their basis by `f4_monte_carlo` and state the bound and seed in the
  output header; `one-solution` takes the screened basis and still checks its point. In the
  library, `ZeebraSolver` runs `f4_monte_carlo` when its `F4Options::monte_carlo` is set, and
  `external::Answer::probabilistic` carries the guarantee. It is a new public field, so a struct
  literal of `Answer` needs `..`. `ProbabilisticGuarantee` is `Eq`.
- The negacyclic transform and `F[x]/(x^n + 1)` arithmetic (#1372): `NegacyclicDomain` (forward,
  inverse, leaf products, and incomplete transforms that stop at `x^leaf - γ_i` as ML-KEM's
  does), `NegacyclicPolynomial` with `+`, `-` and transform-backed `*`, and
  `negacyclic_schoolbook`. Also `fields::Zp3329`, `Zp8380417` and `Zp12289`, the ML-KEM, ML-DSA
  and Falcon moduli, and `examples/ring_lwe_toy.rs`.
- `F4Options::promote_first` and `MacaulayMatrix::promote_first` (#1423), a research option off at
  every preset: structured forward elimination takes the first pair row at each lead no reducer
  holds as a pivot before the other pair rows. The basis is unchanged; on MQ10 and Katsura-12 the
  elimination products fall to 0.61x and 0.77x (`docs/research/exact-pass-promotion.md`).
- Eight more 253- to 256-bit prime fields on the four-limb backend (#1369): `Bn254Fq`,
  `Bls12_377Fr`, `PallasFr` and `VestaFr` (with `PallasFq` and `VestaFq` aliasing them across the
  cycle), `Secp256k1Fq`, `Secp256k1Fr`, `Curve25519Fq` and `Curve25519Fr`, each with its modulus
  marker and published decimal constant. The secp256k1 moduli fill all 256 bits.
- `RuntimePrimeField` (#1315): a prime field whose modulus is set at run time, once per process,
  with `RuntimePrimeField::set_modulus`, for any prime up to `MAX_RUNTIME_MODULUS = 2^31 - 1`.
  One monomorphization serves every such prime, and both elimination lanes serve it.
  `set_modulus` is `unsafe`: no other thread may use the type while the first call runs.
  `ModulusError` says why a modulus was refused.
- A 64-bit elimination lane (#1408): `u64` values and `u128` cells that accumulate raw products
  and reduce once per column. `FiniteField::prime64_lane` offers it, and `PrimeFieldElement64`
  does so for primes from `MIN_LANE64_PRIME = 2^32` up, Goldilocks included; `Lane::new_64`
  builds one. `Lane::kernel` is each width's row-storage policy, and a 64-bit row goes dense only
  from `LaneKernel::DENSE_PERCENT_64 = 50` percent of its span. `SigF4Options::prime64_lane` and `prime64_lane_min_reuse` turn it on in the
  signature engine under the 31-bit lane's per-batch rule, and `F4Options::signature_prime64_lane`
  passes the switch through Adaptive. Off by default; the basis is unchanged either way.
- `SigF4Options::lead_index` (#1434): the switch for the reducer search's lead index. On by
  default; off, the search scans, and the basis and every statistic are the same. Adding a field
  to this struct breaks code that builds it without `..Default::default()`.
- `FFTDomain::is_power_sequence` (#1465): whether a domain is known to be the powers of a
  primitive root from one. True for `try_from_generator`, `from_generator`, the even half of their
  `split` and their `inverse`; false for `FFTDomain::new`, which does not check its vector.

### Changed

- `F4Error::DegreeTooLarge` (#1505): under a graded order, a batch whose degree could take an
  exponent past `u32` is a typed `StopKind::Resource` stop, where both engines used to panic with
  `monomial exponent overflow`. The new variant breaks an exhaustive match on `F4Error`. Orders that
  are not graded still panic there.
- **Breaking:** `F4Options` groups its fields into `F4Limits`, `F4Pairs`, `F4Reduction`,
  `F4Parallel`, `F4Lanes`, `F4Verification` and `F4Diagnostics` (#1304), each `Copy` with
  `baseline()`, `recommended()` and `Default`. `options.max_wall_time` is now
  `options.limits.max_wall_time`, and a literal sets
  `limits: F4Limits { max_wall_time, ..F4Limits::default() }`. Renamed: `reduction` to
  `reduction.strategy`, `parallel_forward` to `parallel.forward`, `parallel_symbolic` to
  `parallel.symbolic`, `lane_min_entries` to `lanes.min_entries`, and
  `F4Options::FORWARD_LANE_MIN_REUSE` to `F4Lanes::FORWARD_LANE_MIN_REUSE`. Every preset's values
  are unchanged. `tools/migrate-f4-options.py` rewrites a tree; entries below that name an
  `F4Options` field use its old flat path.
- `SigF4Options::id_terms` is on by default (#1240): the signature engine holds each basis term
  as a monomial-table id and a coefficient. Bases, batches and work counters are unchanged, and
  the engine's peak memory is lower (`docs/research/m37-id-terms-default.md`). Set it to `false`
  for the previous layout.
- The signature engine finds reducers through an index over the basis leads (#1434) when its
  per-column scan would be long. The basis and every statistic are unchanged. Switched in one
  binary on the bench host, Noon-9 is 1.11–1.14× faster and Noon-10 1.28× at one worker
  (`docs/research/m37-reducer-index.md`).
  Under `research-sigf4-usage`, `reducer_scanned` also counts index entries visited.
- The grobx comparand's identity names the system allocator (#1403): `GrobxSolver` records
  `allocator=system`, not `allocator=grobx-small-blocks`, and the driver's `allocator` field
  says the same. grobx 0.155.1 forwards every request to the system allocator; records made
  before this carry the old string and the driver's old build identity.
- The signature engine's live budget charges a batch the same whether or not it reduces in a lane
  (#1384). Rows are charged in field form and the workspace at the cells of the lane the field and
  options allow. Over a prime between 46,337 and 2^31 the 31-bit lane's per-worker reuse rule had
  made the charge, and so a `TooManyLiveBytes` refusal, depend on the worker count. A batch that
  took the lane is now charged more over `u64`-backed fields such as `Zp2147483647`, whose field
  entries are twice a lane entry's width.
- `interpolate` no longer builds an inverse domain over a power-sequence domain (#1465). It runs
  the forward transform and reads the outputs in reverse, so the per-call batch inversion and
  `n`-element table are gone, and `FFTDomain::inverse` of such a domain is a reversed copy.
  Domains from `FFTDomain::new` keep the batch-inversion route; build with `from_generator` to get
  the faster one. Results are unchanged.

- The `zeebra` command line serves any prime up to `2^31 - 1` at 1 to 14 variables, not only the
  harness's built-in pairs (#1315). A characteristic below `2^31` that is not prime now exits
  with status 1 instead of 2.

- `PrimeFieldElement256::try_root_of_unity` serves every order dividing `q - 1`, not only powers
  of two (#1393). It used to return `NoKnownGenerator` for the others; it now finds the root
  without a generator, so `Bn254Fq` and `Secp256k1Fq` gain FFT domains of odd size.

- `linalg::lane::Lane::modulus` and `Lane::canonical` return `u64`, not `u32`, so one type serves
  the 64-bit lane too (#1408).
- `SigF4Options::column_scan` and `SigF4Statistics::scan_batches` (#1407): the signature engine's
  field reducer finds a row's nonzero columns by scanning its cells, on batches that spend enough
  products per column. On by default; the basis is unchanged. Adding a field to these structs
  breaks code that builds them without `..Default::default()`.

### Fixed

- An F4 checkpoint over `RuntimePrimeField` is refused under another modulus (#1532). It used to be
  accepted. `CHECKPOINT_FORMAT_VERSION` is 2, so existing F4
  checkpoint files are refused.

## [0.3.0] - 2026-12-01

### Added

- `DenseMultilinearExtension` (#1370): a multilinear polynomial as its `2^n` hypercube values,
  with evaluation, in-place variable fixing and conversion to and from `MultivariatePolynomial`.
  `eq_table` and `eq_evaluate` for the `eq` polynomial; `sumcheck_round`, `sumcheck_fold` and
  `hypercube_product_sum` for the prover's algebra over a product of multilinear polynomials.
- `FiniteField::square` (#1365): `self * self` by default. `PrimeFieldElement256` overrides it
  with a dedicated Montgomery squaring, and `pow_limbs` squares through it.
- `grobner::ProbabilisticBasis` and `ProbabilisticGuarantee` (#1326): one result type and one
  guarantee record for every probabilistic route, with `wrong_output_bound()` and `is_exact()`.
- `grobner::randomized_output_check`: a randomized check of a basis against its generators that
  also rejects a Gröbner basis of a smaller ideal. `MonteCarloZeros::output_check` runs it after
  `f4_monte_carlo`, which recomputes exactly on a rejection.
- `MonteCarloZeros::from_entropy`, and `seed_source` in the guarantee.
- `SolveOptions::monte_carlo` (#1327): the one-point solvers can compute their basis with
  `f4_monte_carlo`. A returned point is verified by substitution and anything else is recomputed
  exactly, so the answer does not rest on the screening bound. Off by default.
  `SolveStatistics` gains `randomized_seed` and `randomized_point`.

### Changed

- Breaking: `f4_monte_carlo` returns `ProbabilisticBasis`; `MonteCarloBasis` and
  `MonteCarloGuarantee` are removed. `MonteCarloZeros::zero_tests` and `max_blocks` are replaced
  by `policy`. The default, `ZeroTestPolicy::FailureIndexed`, holds a whole-call bound of `2^-32`
  for every input with no cap on blocks; `ZeroTestPolicy::Fixed` keeps a fixed strength and states
  no bound. See `docs/guide/grobner-bases.md`, *Probabilistic bases*.
- `f4_monte_carlo` screens fewer rows (#1322): the first pair row at each uncovered lead is taken
  as a pivot unreduced, which was most of a batch's rank. Breaking: `MonteCarloZeros::block_rows`
  is replaced by `blocks: BlockPolicy`, whose default is 64 rows doubling after a block with no
  pivot. Counts and development timings are in `docs/research/m36-screening-census.md`.
- The signature route's final interreduction answers to the run's limits (#1291), where it took
  conventional F4's defaults whatever the caller set. Raising `F4Options::max_live_bytes` on
  `f4_signature`, or `SigF4Options::max_live_bytes`, now raises that stage's matrix budget too.
  Through `f4_signature` at default options the entry budget is unchanged; the stage's row and
  column limits become the signature engine's.
- F4's recommended and default live budget is 187.5 million entries and 3 GB, up from 32 million
  and 512 MB (#1186), and `SigF4Options::max_live_bytes` follows it. The constants are fixed: they
  do not scale with the machine's memory or the worker count. Systems that stopped on the earlier
  budget alone now complete; one that is still refused may run longer and hold more memory before
  it is. The budget bounds matrix payload, not process RSS: the rows it newly admits peak at up to
  8.7 GiB resident. `baseline()` is unchanged, and
  `F4Options::recommended().with_live_budget::<F>(512_000_000)` restores the earlier budget. The
  matrix row and column limits are unchanged. See `docs/research/f4-live-budget.md`.

## [0.2.0] - 2026-11-29

### Added

- `grobner::f4_checkpointed` and `CheckpointSchedule` (#1228, stage 3): conventional F4 that
  keeps its checkpoint in a file. It rewrites the file atomically every five minutes by default,
  or every `every_batches` batches, and writes it at a limit stop. If the file exists when the
  call starts, the run resumes from it, so a killed process restarts with the same call. A
  finished run removes the file. Breaking: an exhaustive `match` on `ResumableError` needs the new
  `Write` variant, the stop `f4_checkpointed` makes when it cannot write.
- A `zeebra` command-line solver (#1313), now the binary `cargo install zeebra` installs. It reads
  msolve's input format, writes msolve's `-g 2` output layout, and serves the grevlex basis, the
  lex basis by FGLM, the univariate eliminant and the points over `GF(p)`, with distinct exit
  statuses for bad input, unsupported input and a limit stop. See `docs/guide/cli.md`.
- `ZeebraSolver::serving_solution_tasks` and `ZeebraSolver::built_in_instantiations`: the adapter
  can serve the two solution tasks on request (the competitive board still refuses them), and
  lists the prime fields and variable counts it compiles.
- `grobner::fglm::module_census` and `ModuleCensus` (#1191), research tooling: from the leading
  and standard monomials alone, the order and column degrees of the polynomial matrix that
  multiplication by the last variable compresses to, and whether the staircase is stable in the
  sense of Berthomieu, Neiger and Safey El Din. No conversion path calls it; findings in
  `docs/research/polymatrix-change-of-order.md`.
- Behind `research-reuse`, `SigF4Options::tail_store_census` and `sigf4::tail_store` (#1198),
  research tooling: per batch, the columns no basis lead divides, the cells of a dense row store
  over them, and the stored tails each new lead invalidates, in `SigF4Statistics::tail_store`. It
  reduces nothing. Findings in `docs/research/irreducible-tail-store.md`. Breaking for
  `research-reuse`: an exhaustive `SigF4Options` or `SigF4Statistics` literal needs the new field.
- `grobner::weight_detector` (#1192), opt-in research tooling: `detect_free_basis` searches for
  positive weights under which the input generators' leading monomials are pairwise coprime, so the
  input already is a Gröbner basis under `MonomialOrder::weighted`. Every hit is re-checked against
  the polynomials. `weighted_homogeneous_weights` returns the least positive grading making every
  generator weighted-homogeneous. No solving path calls either; findings in
  `docs/research/weight-vector-detector.md`.
- `util::build_profile()`: the concrete cargo profile the artifact was built with
  (`profile=…; opt-level=…; lto=…; codegen-units=…; debug-assertions=…; rustflags=…`), resolved by
  a new `build.rs` from `Cargo.toml` and the `CARGO_PROFILE_*` overrides. The comparison harnesses
  write it into `Environment::build` instead of a hand-typed "release; fat LTO" (#1172).
- `fglm_to_lex_with_control` and `FglmControl`: a cooperative wall deadline and `AtomicBool`
  cancellation for one FGLM conversion (#1167). One control spans enumeration, operator
  construction (batch workers poll and are joined), every Wiedemann attempt and the classical
  fallback, which gets no fresh allowance. A stop is the new `FglmError::DeadlineExceeded` or
  `FglmError::Cancelled`, naming an `FglmStage`, and `FglmStatistics::stopped_at` records it with
  partial statistics; an unlimited control changes neither basis nor statistics. The planner does
  not use it. Breaking: an exhaustive `FglmError` match or `FglmStatistics` literal needs the new
  variants or field.

- Behind `research-sigf4`, `SigF4Options::lead_ideal_stop` (on by default, graded-lex only): once
  a signature degree adds no new minimal lead, the engine finishes with conventional F4 over its
  elements at minimal leads and the inputs, which returns the same basis (#1140).
  `SigF4Statistics::lead_ideal_stop`, `lead_ideal_complete` and `lead_ideal_handoff` report it.
  Breaking: an exhaustive `SigF4Options` or `SigF4Statistics` literal needs the new fields.

- `linalg::lane`: a dense small-prime "lane" kernel for primes up to 46337, using `u32` delayed
  reduction (#945). `FiniteField::small_prime_lane()` returns `None` by default; it is implemented
  for `PrimeFieldElement32`. Behind `research-sigf4`, `SigF4Options::small_prime_lane` runs the
  signature engine's reductions in it. The option is **off by default**, and nothing selects it
  automatically. It gives the same basis and about 3× on dense MQ at 16 workers, but up to 7% slower
  on 6–16 ms sparse solves, which fail #945's gate. Retained opt-in by owner decision; automatic
  dispatch is #1123. Breaking: an exhaustive `SigF4Options` literal needs the new field.

- `PackedGf2Statistics::xor_words` and `linalg::gf2::PackedStatistics::xor_words`: the `u64`
  words the packed `GF(2)` kernels' `xor`s write, and `PackedGf2Statistics::residual`, the
  residual-width sweep's counters (#1077). Breaking: an exhaustive literal of either statistics
  struct needs the new field.

- `F4Options::graded_engine` and `GradedEngine`: with `GradedEngine::Adaptive`, `f4_with_options`,
  `f4_reported` and the solvers built on them run graded orders (grevlex, graded-lex) through
  `f4_signature`'s pre-solve dispatch, with the same reduced basis; `F4Statistics::graded_route`
  records the decision. Off by default at every preset, so nothing changes unless a caller opts in;
  Lex, `Weighted` and `Block`, `f4` and the observer entry points keep conventional F4. Breaking:
  an exhaustive `F4Options` or `F4Statistics` literal needs the new field (#941). Graded-lex
  always runs conventional F4 (`ShippingReason::Order`, #961), and the signature route charges
  the live-byte budget at every worker count (#962).

- `F4Options::max_certify_time`, a wall budget for the `certify` check separate from
  `max_wall_time`, checked between reductions. Running out is the new
  `F4Error::CertificationTimeBudgetExceeded { progress }` (`StopKind::Time`), never
  `CertificationFailed`; `progress` is a `CertificationStopped` saying which check was running and how
  far it got. `certify_f4_output_within` is the direct entry point (#899). Breaking: an exhaustive
  match on `F4Error` or an exhaustive `F4Options` literal needs the new variant or field;
  `CertificationReport` is unchanged.

- `certify_f4_output_with_workers` and `ParallelForward::max_workers`. F4's `certify` option now
  reduces against divisors prepared once and spreads the reductions over the call's workers, with
  the serial report at every worker count; Eco-12 and MQ11 certify inside the 600 s budget (#887).

- `berlekamp_massey`, the minimal recurrence of a sequence, and half-GCD routes for `xgcd` and
  `partial_bezout` above measured per-width crossovers; Wiedemann reconstruction uses both (#815).

- `MultiplicationOperator::column_entries`, a sparse view of one operator column, and the
  `sparse_matvec_throughput` example measuring CPU sparse matvec throughput per field, storage
  format, block width and thread count (#87).

- Checked bounded R1CS v1 import with original-wire/row identity, independent sparse-row assignment
  evaluation and caller-sized polynomial expansion (#725).

- Checked two-block product orders for direct F4 partial elimination, canonical order identities,
  and a runnable suffix-basis extraction example (#680).

- A pinned standalone sdiehl/groebner F4 comparand with full independent reduced-basis checking,
  explicit Rayon worker counts, wide-prime controls and recorded build identities (#678).
- Completed driver runs report child kernel RSS snapshots, and competitive history regeneration
  preserves the original RSS measurement provenance.
- Optional sampled child RSS enforcement in the subprocess supervisor, with memory stops
  distinguished from wall limits and solver failures.

- Opt-in large F4 matrix captures with pinned fingerprints, explicit budgets and prefix selection
  that stops before eliminating the selected matrix (#640). The large entry uses an explicit
  64-million-entry / 1.024 GB allowance without changing ordinary defaults. Observers can request this stop with
  `BatchObserver::should_stop`; F4 reports `F4Error::StoppedByObserver` rather than a partial basis.

- Certified scalar Wiedemann order conversion with explicit strategy selection, bounded projection
  retries, classical fallback, workspace budgets and route statistics; a reproducible comparison
  example with optional exact msolve eliminant checks.

### Changed

- `zeebra-differential` is behind the new non-default `differential-tool` feature, so
  `cargo install zeebra` no longer installs it. Run it with
  `cargo run --release --features differential-tool --bin zeebra-differential -- …`.
- Scalar Wiedemann conversion can stop its sequence before `2D` terms (#1274): at doubling
  checkpoints, a prefix recurrence shorter than `D` that has settled is tested for closure, and a
  closed one ends the attempt with the #1264 verdict. The checkpoints are budgeted to a fiftieth
  of the sequence's product work, so the shape rows stay within 2% (1.16–1.27x unbudgeted).
  Cyclic-7 falls from 2,050 to 714 products and its conversion to 0.66 of its time; every basis is
  unchanged. `FglmStatistics::wiedemann_prefix_recurrences` counts the prefix runs, which breaks
  an exhaustive `FglmStatistics` literal. Findings in `docs/research/wiedemann-early-stop.md`.
- `f4_signature` and `GradedEngine::Adaptive` route the `WorkerCrossover` band by term count
  (#1141): a ten-variable quadratic with a solution at infinity goes to conventional F4 from
  `SIGNATURE_CROSSOVER_WIDE_WORKERS` (16) workers, or from four with fewer than
  `SIGNATURE_CROSSOVER_TERMS` (114) terms; in-band inputs with more terms keep the signature
  engine at 4–15 workers, where they used to cross. The basis is unchanged. The rule was
  preregistered and missed its declared bar on held-out rows (53 of 60 cells against 54; 35
  without it), so it is an improvement over the previous band, not a confirmed fit
  (`docs/research/m32-adaptive-dispatch.md`).
- Scalar Wiedemann conversion stops after one projection when the last variable provably does not
  generate the quotient algebra (#1264): a recurrence shorter than `D` that annihilates 1 under the
  last operator is checked in `deg p` products and ends the attempts, where three projections were
  spent before. Products fall to 0.37–0.42 on Cyclic-6/7 and the non-shape chain controls, and
  every basis is unchanged. `FglmStatistics::wiedemann_products` counts the operator products the
  attempts applied. This breaks an exhaustive `FglmStatistics` literal, which needs the new field.
  Findings in `docs/research/certified-noncyclic-projection.md`.
- The univariate `Mul` (`&a * &b`) and Newton division's products take the transform above
  `fft_multiplication_crossover` on a field whose `FiniteField::transform_root_of_unity` serves
  the domain (#1225), so `pow_mod`, `compose_mod`, the subproduct trees and half-GCD get it too.
  The root is deterministic: no rng, no `KnownOrder` bound, and the same product as Karatsuba.
  Word primes without the two-adicity (Mersenne-31, `2^64 - 59`) take the multi-modular product
  (#1226) above its crossover. Unbalanced products are blocked. Binary and extension fields keep
  Karatsuba.
  Pinned bench-host figures are still to be taken; the laptop development figures are in
  `docs/research/fast-univariate.md` §4.1.3.
- The packed `GF(2)` route (`Gf2Elimination::Auto`, the default, and `Packed`) sweeps its pair
  rows against the reducer block on the residual columns only, the columns no reducer leads,
  instead of at the full width (#1092). Same eligibility, budgets, batch choice and basis. The
  bench host measured `Auto` 1.03x, 1.06x and 1.19x faster in total on #1077's development,
  held-out n = 15 and n = 16/17 square MQ sets, with peak RSS 0.89x–1.07x
  (`docs/research/gf2-residual-packing.md` §5). The full-width sweep stays reachable for
  measurement as the new `Gf2Elimination::FullWidth` and `AutoFullWidth`. The
  `research-gf2-residual` feature and its `Residual`/`AutoResidual` variants are removed. Breaking:
  an exhaustive match on `Gf2Elimination` needs the new variants.

- The signature engine (`research-sigf4`) refuses `GradedLexicographic` with
  `SigF4Error::Unsupported` unless the new `SigF4Options::allow_graded_lex` is set, so forcing it
  through `sig_f4`/`sig_f4_reported` no longer reaches #961's memory exhaustion. The dispatcher
  already sent graded-lex to conventional F4 and is unchanged. Breaking for `research-sigf4`: an
  exhaustive `SigF4Options` literal needs the new field (#1049).

- `MonomialOrder` adds a `Block` variant; exhaustive downstream matches need a corresponding arm.
  F4 rejects fixed-arity order/ring mismatches with `F4Error::InvalidOptions` before comparison.

- External measurement APIs add RSS snapshot/provenance fields and a recorded-stop outcome;
  exhaustive outcome/RSS matches and external record struct literals must accommodate them.
- F4's recommended/default live allowance is 32 million entries and 512 MB, sized from measured
  reduced-row peaks (#659, #490). `baseline()` retains 20 million entries and 320 MB; explicit
  caller budgets remain enforced. The allowance bounds matrix payload, not process RSS.
- `f4_signature` and `GradedEngine::Adaptive` send graded-lex to conventional F4, reported as the
  new `ShippingReason::Order`: the signature engine passed 8 GiB there on katsura-9, katsura-11
  and MQ11 (#961). Grevlex routing is unchanged. Breaking only for an exhaustive in-crate match;
  `ShippingReason` is `#[non_exhaustive]`.
- The signature engine's serial cascade, which `f4_signature` runs at one worker, now charges
  `max_live_bytes` (and a tightened `max_live_nonzeros`, through the dispatch) and refuses with
  `TooManyLiveBytes`, from which the dispatch falls back to conventional F4 (#962).
  `SigF4Statistics::claim_peak_live_bytes` now reports either cascade's peak.

### Fixed

- Every worker team (F4's parallel symbolic preprocessing, forward elimination, candidate finishing
  and certification; the signature engine; FGLM batches; resultant sampling) now joins each worker
  thread before its call returns. Before, a team joined only implicitly by `std::thread::scope` let
  its threads finish exiting beside the next team, so more than `workers` threads could run at once
  (#1002).

## [0.1.0] - 2026-11-10

The first release on crates.io. Before it, the crate was used only as a git dependency, and the
breaking changes below matter only to anyone who built against a git revision.

### Added

- Finite fields (prime, 256-bit prime, binary and odd-characteristic extension fields), big
  integers, number theory, univariate and sparse multivariate polynomials, NTT/FFT, dense and
  sparse linear algebra, Reed–Solomon codes, Gröbner bases (Buchberger, F4, FGLM) and
  zero-dimensional polynomial system solving.
- `external-runners` feature (default, no dependencies): drive msolve, Groebner.jl, Sagebrush
  and Singular as subprocesses.
- `proptest` feature: `Arbitrary` impls for the public types.
- Minimum supported Rust version 1.91, checked in CI.

### Changed

- **Breaking:** the `proptest` `Arbitrary` impls are behind the optional `proptest` feature, so a
  default build no longer compiles proptest (#676).

### Removed

- **Breaking:** `grobner::research` — the cryptanalysis research moved out of the crate into a
  separate repository (#671).

[0.10.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.10.0
[0.9.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.9.0
[0.8.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.8.0
[0.7.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.7.0
[0.6.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.6.0
[0.5.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.5.0
[0.4.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.4.0
[0.3.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.3.0
[0.2.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.2.0
[0.1.0]: https://github.com/mfaulk/zeebra/releases/tag/v0.1.0
