//! The live matrix harness: one fresh-process solve of one `corpus-instance-v1` record by one
//! portfolio arm. The name is historical (#1012 Gate H, `research/m34-gate-h/`); the file is not an
//! M34 relic. Merge-gate A/B reads, milestone baselines and the campaign tools all build it
//! (`docs/guide/development.md`), and committed record commands name it, so it keeps the name.
//!
//! cargo run --release --features research-sigf4 --example m34_matrix -- --catalog FILE --id ID
//!     [--engine f4|cap16|adaptive|sig|sig-mc|fallback|mc|handover] [--workers N] [--wall-s S]
//!     [--require-pinned]
//!     [--stages] [--seed N] [--sketches N] [--sketch-min-reuse N] [--sketch-sample N]
//!     [--lane31|--no-lane31] [--lane64|--no-lane64] [--lane-min-reuse N] [--lane16]
//!     [--lane-min-entries N] [--lane16-min-reuse N] [--hilbert off|observe|certified-zeros+N] [--research-envelope]
//!     [--no-column-scan] [--syzygy-levels] [--narrow-columns]
//!     [--carry restart@D|continue@D|restart@fall|continue@fall] [--task gb|lex|point]
//!     [--reference-pairs] [--live-budget-mb N] [--matrix-side N] [--memory-ceiling SIZE]
//!     [--conversion-dimension N] [--conversion-mb N] [--wiedemann-workers N]
//!     [--dependence-workers N]
//!     [--border-ceiling SIZE] [--conversion adaptive|classical|wiedemann]
//!     [--lane-census batches|arms|runs] [--column-basis] [--id-terms|--no-id-terms]
//!     [--shared-coefficients|--no-shared-coefficients] [--packed-keys]
//!     [--table-prefetch off|rolling:D|batched] [--row-reuse] [--adjacent-flat]
//!     [--band-census serial|block-first] [--band-trace FILE] [--band-trace-every N]
//!     [--band-trace-window N] [--band-trace-products N] [--symbolic-census]
//!     [--band-cascade|--no-band-cascade] [--keep-cascade|--no-keep-cascade]
//!
//! `--column-basis` (#1342) takes the basis as a `ColumnBasis` through `f4_columns_reported`
//! (`f4`, `cap16`, `adaptive`) or `sig_f4_columns_reported` (`sig`), and digests it from its rows:
//! `basis_sha256` is the default route's. Only the `gb` task. `--id-terms` (#1240) sets
//! `crate::grobner::sigf4::SignatureTuning::id_terms` and `SigF4Options::id_terms`, so it reaches `adaptive`'s
//! signature route and the `sig` arm; `--no-id-terms` clears both, and with neither flag each
//! keeps its library default. `--shared-coefficients` and `--no-shared-coefficients` (#1415) do
//! the same for `crate::grobner::sigf4::SignatureTuning::shared_coefficients` and
//! `SigF4Options::shared_coefficients`. `--packed-keys` (#1569, the `sig` arm only) sets
//! `SigF4Options::packed_keys`, the symbolic stage's packed monomial keys; the basis is unchanged.
//! `--require-pinned` (#1729) fails the launch unless the process's affinity mask holds exactly
//! `--workers` CPUs; the mask is recorded as `affinity` either way (null off Linux).
//! `--table-prefetch` (#1410, the `sig` arm only) sets `SigF4Options::table_prefetch`: `rolling:D`
//! hints the monomial table D terms ahead, `batched` sixteen at a time; the basis is unchanged.
//! `--row-reuse` (#1608; the `sig` arm) sets `SigF4Options::row_reuse` to its default budget and
//! adds a `row_reuse` object of the buffer's counts to the reply; the basis is unchanged.
//! `--adjacent-flat` (#1608; the `sig` arm, one worker, `--features research-adjacent`) sets
//! `SignatureResearch::adjacent` to #1075's flat row buffer at its default budget and adds `adjacent`,
//! the buffer's totals; the basis is unchanged.
//!
//! `--lane-census` (#1414; needs `--features research-lane-census`) adds `lane_census`: what the
//! serial signature cascade converted into and out of lane form, the batches the reuse rule kept
//! on field rows, and the lane kernel's work by arm (`sigf4::lane_census`), with `call_ticks`, the
//! engine call on the same clock. `arms` also stamps every pivot consultation, which costs time,
//! so read conversion shares from `batches`. `runs` (#1438) adds the sparse arm's and the
//! field-row pivots' products by consecutive-column run length, a count only. One worker only; never a timing record.
//!
//! `--band-census` (#1606; needs `--features research-band-census`, the `sig` arm, one worker)
//! adds `band_census` (`sigf4::band_census`): the elimination's products by pivot source and arm,
//! and the reducer reads four adjacent rows share. `serial` counts the engine's own pass;
//! `block-first` makes it reduce every target against the reducer block first, as more than one
//! worker does, and bands that pass. `--band-trace FILE` writes the banded pass's sparse-arm reads
//! (`BandTrace::to_bytes`), the first `--band-trace-window` (default 1) of every
//! `--band-trace-every` (default 1) reads up to `--band-trace-products`. A count, never a timing
//! record.
//!
//! `--symbolic-census` (#1636; needs `--features research-symbolic-census`, the `sig` arm) adds
//! `symbolic_census` (`sigf4::symbolic_census`): for every batch, the symbolic stage's searches,
//! rows, terms and table inserts by the round of its closure they fall in. `round_fields` names
//! the integers of a round. Not with `--row-reuse` or `--adjacent-flat`. A count, never a timing
//! record.
//!
//! `--features research-stage-census` (#1638) adds `stage_census` to a `sig` attempt under
//! `--stages`: final interreduction by part, with its closure's rounds and each seed's products,
//! and one line a batch of bookkeeping (`sigf4::stage_census`), whose `round_fields` names the
//! integers. The build replays every round's syzygy-store calls, so its call time is not a timing.
//!
//! `--team-idle` (#1798; needs `--features research-team-idle` and the `sig` or `adaptive` arm) adds
//! `team_idle` (`sigf4::team_idle`): the grevlex call's thread-seconds by stage. Each stage
//! carries its wall on the calling thread, the seat-seconds of the threads spawned beside it, the
//! seconds in each wait, and from those `busy_ns`, `idle_ns` (the two sum to the wall times the
//! workers) and `one_thread_ns`, the wall for which the other seats had nothing to do. Only the
//! signature engine is marked: under `adaptive` whatever conventional F4 runs is in `other`. The
//! marks take a clock read a wait and a lock a stage change, so the reply is not a timing record.
//!
//! `--cascade-census N` (#1654; needs `--features research-cascade-census`, the `sig` arm, more
//! than one worker) adds `cascade_census` (`sigf4::cascade_census`): the parallel cascade's pivot
//! applications by pass, source and arm, in the batches the engine kept and in those it abandoned,
//! and the reads four claims share, grouped by worker and by adjacent targets. `N` is the adjacent
//! targets a claim takes: 1 is the cascade as shipped. A count, never a timing record.
//!
//! `--features research-abandon-census` (#1637) adds `abandoned_batches` to a `sig` attempt under
//! `--stages`: every batch the parallel cascade finished and the engine abandoned at a promotion
//! (`sigf4::abandon_census`), with the cascade's products, which no counter holds, by what the
//! serial pass made of each target. A count, never a timing record.
//!
//! `--engine mc` (#1321) is the probabilistic route, `f4_monte_carlo` at its default bound. Its
//! reply adds `failure_bound` (a decimal string: the record format has no floats), `seed`,
//! `seed_source`, `failed_blocks` and `screening`: the always-on screening counts (`blocks`,
//! `discarded_blocks`, `rows_ruled_zero`, `strongest_test`, `products`; #1334, #1417). The seed is
//! the operating system's unless `--seed` fixes it.
//!
//! `--task` (#1189) picks what the attempt computes. `gb`, the default, is the reduced grevlex
//! basis. `lex` converts the engine's grevlex basis to the reduced lex basis by FGLM, inside what
//! remains of the wall budget, and `basis_sha256` is then the lex basis' digest with order "lex".
//! With `--stages`, both `lex` and `point` add an `fglm` object with the conversion route,
//! fallback or cooperative stop, quotient dimension, operator counts and stage timings.
//! `--engine sig-mc` (#1184) is the signature engine's Monte Carlo zero test, `sig_f4_monte_carlo`:
//! `sig`'s options with the serial cascade and `SketchZeros` at its defaults, the seed as for
//! `mc`. It is one worker only (#1496): above one, the call fails. `--sketches N` fixes the sketch vectors a
//! test reads in place of the field's own (2 at a 31-bit prime, 1 at a 64-bit one), and
//! `--sketch-min-reuse N` sets the batch gate (`0` sketches every batch). Its reply adds
//! `failure_bound`, `seed`, `seed_source` and `sketch`: `batches`, `tests`, `rows_ruled_zero`,
//! `failures`, `products`, `sampled`, `sampled_products`, `refreshes`, `peak_bytes`, `capped`.
//! `--sketch-sample N` (#1496) sets `SketchZeros`'s `sample`.
//!
//! `point` adds the library's one-point search over that lex basis (`solve_from_lex_basis`, seeded
//! RNG) and reports `point` (found / none / inconsistent) and `coordinates`. `call_ns` charges every
//! stage; `grevlex_ns`, `fglm_ns` and `search_ns` split it. `call_cpu_ns` (#1609) is the process's
//! CPU time over the span `call_ns` clocks, every thread's, in 10 ms ticks.
//!
//! `--features m34-narrow-shapes` (#1574) builds only the shapes of M38's kernel rows
//! (`kernel_shapes!`), for development reads; a record of any other shape the full harness has
//! fails the attempt with a panic naming the feature. Every reply carries `shape_set`.
//!
//! Coefficients and the characteristic are read as decimal of any width, so BN254's and
//! BLS12-381's scalar fields are instantiated too (#1189). grobx needs p < 2^64, so those rows are
//! capability rows: Zeebra completes or does not, and grobx cannot run.
//!
//! `--reference-pairs` (#1185) runs the `sig` arm's pre-#1185 pair loop
//! (`SignatureResearch::reference_pairs`), the control arm of #1185's read. It changes the time,
//! not the basis or the per-criterion rejection counts.
//!
//! `--lane16` (#945, #1123) sets `F4Lanes::small_prime_lane` and `SigF4Options::small_prime_lane`, the
//! `u32` lane for primes at most 46,337, which Adaptive reaches through its signature route.
//! `--lane-min-entries N` keeps either lane off any batch with fewer than `N` entries (#1123's rule).
//! `--lane16-min-reuse N` (#1843) sets `crate::grobner::sigf4::SignatureTuning::small_prime_lane_min_reuse`
//! on `adaptive`'s signature engine and the `sig` arm: the small lane's reuse rule, read as
//! `--lane-min-reuse` is; without the flag, the library default (0, every batch).
//!
//! `--lane31` (#1183) sets `F4Lanes::prime31_lane`, `crate::grobner::sigf4::SignatureTuning::prime31_lane` and
//! `SigF4Options::prime31_lane`: the 31-bit lane on F4's serial forward pass and in the signature
//! engine's reduction, for primes between 46,337 and 2^31. `--no-lane31` clears all three, and
//! with neither flag each keeps its library default (#1273: on in the signature engine, off on
//! F4's pass). `--lane-min-reuse N` sets `SigF4Options::prime31_lane_min_reuse` on the `sig` arm;
//! 0 forces the lane on every batch. `sig` reports `lane_batches` beside `batches`.
//! `--lane64` (#1408) sets `crate::grobner::sigf4::SignatureTuning::prime64_lane` and `SigF4Options::prime64_lane`:
//! the 64-bit lane (`u128` cells) in the signature engine's reduction, for the 64-bit primes from
//! 2^32 up. `--no-lane64` clears both; with neither flag each keeps its library default (off).
//! `--lane-min-reuse N` sets `SigF4Options::prime64_lane_min_reuse` too: a field has one lane.
//! `--no-column-scan` (#1407) clears `SigF4Options::column_scan` on the `sig` arm, which reports
//! `scan_batches` too. `--no-lead-index` (#1434) clears `SigF4Options::lead_index` on the `sig`
//! arm: the reducer search scans, so one binary reads the index against the scan.
//! `--syzygy-levels` (#1570) sets `SigF4Options::syzygy_levels` on the `sig` arm: the syzygy
//! store answers from its exponent-level index, so one binary reads it against the mask scan.
//! `--narrow-columns` (#1542) sets `SigF4Options::narrow_columns` on the `sig` arm: shared reducer
//! rows hold two-byte columns in a batch of at most 2^16 columns (not the `m34-narrow-shapes`
//! build feature).
//! `--band` (#1607) sets `SigF4Options::band` on the `sig` arm and `crate::grobner::sigf4::SignatureTuning::band` on
//! `adaptive`'s signature engine: targets four to a sweep in the 31-bit lane, the basis and the
//! counters unchanged. `--no-band` clears both; with neither the library default (on, #1610)
//! stands. `--band-min-sparse P` (the `sig` arm) sets
//! `SigF4Options::band_min_sparse_percent`. `sig` and the F4 arms report `band_rows`.
//! `--keep-cascade` (#1649) sets `SigF4Options::keep_cascade` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::keep_cascade` on `adaptive`'s signature engine: above one worker a
//! batch in which a reducer row is promoted keeps the parallel cascade's rows when no promoted
//! row ends as an element. `--no-keep-cascade` clears both; with neither the library default
//! (on) stands. `sig --stages` reports `claim_promotion_kept`, `claim_discarded_products` and
//! `claim_promoted_ns`.
//!
//! `--band-cascade` (#1641) sets `SigF4Options::band_cascade` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::band_cascade` on `adaptive`'s signature engine: above one worker the
//! parallel cascade claims four adjacent targets and sweeps them together. `--no-band-cascade`
//! clears both; with neither the library default (off) stands. It needs the band, so `--no-band`
//! turns it off too.
//! `--parallel-symbolic` (#1652) sets `SigF4Options::parallel_symbolic` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::parallel_symbolic` on `adaptive`'s signature engine: above one worker,
//! symbolic preprocessing's rounds on the team, the basis and the counters unchanged.
//! `--no-parallel-symbolic` clears both; with neither the library default (on, #1652) stands.
//! `--team-by-work ENTRIES`, `--narrow-by-terms`, `--sparse-high-degree` and
//! `--resident-live-share` (#1805) set the dispatcher's row-sized rules of the same names on
//! `crate::grobner::sigf4::SignatureTuning`, each off by default; the first and the last also
//! reach the `sig` arm, which reports `matrix_entries`.
//! `sig` reports `symbolic_pieces`, the pieces the team read.
//! `--interreduction-lane` (#1571, #1840) sets `SigF4Options::interreduction_lane` on the `sig`
//! arm and `crate::grobner::sigf4::SignatureTuning::interreduction_lane` on `adaptive`'s signature
//! engine: the final interreduction sweeps in the small lane up to 46,337 and the 31-bit lane
//! above it.
//! `--pairs-team` (#1806) sets `SignatureTuning::pairs_team` on the `sig` arm and on `adaptive`'s
//! signature engine: each new element's pair loop reads the syzygy store on the call's workers.
//! Off without it; the reply's `pairs_team_blocks` counts the blocks that ran on a team.
//!
//! `--interreduction-team` (#1655) sets `SigF4Options::interreduction_team` on the `sig` arm and
//! `crate::grobner::sigf4::SignatureTuning::interreduction_team` on `adaptive`'s signature engine: the final
//! interreduction sweeps its minimal elements on the call's workers. `--no-interreduction-team`
//! clears both; with neither the library default (on) stands.
//! Elsewhere the flags change nothing. BabyBear and KoalaBear records are instantiated with the
//! library's `BabyBear` and `KoalaBear` (`u32`-backed); 2^31 - 1 stays `Zp2147483647`.
//!
//! `--stages` (#1162) sets `F4Diagnostics::measure_stages` and adds the stage clocks (`stages`) and
//! always-on counters (`counters`) of the engine that ran, `adaptive`'s signature route in
//! conventional F4's terms (#1680); the point task adds `point_stages` (#1803); `sig` adds its always-on
//! `SigF4Statistics` as `counters`. The stage clocks cost 4–12% (`F4Diagnostics::measure_stages`), so a
//! staged attempt attributes time and is never a timing record.
//!
//! `--hilbert` (#1080) sets `F4Pairs::hilbert` on the conventional arms. An active mode adds
//! `hilbert`: the count route's outcome, the degrees it certified, the pairs it dropped as certified
//! zeros and the pairs its sub-batch cap withheld (over-splitting). These are always-on counters,
//! so a `--hilbert` attempt is still a timing record.
//!
//! `--research-envelope` (#1076's limit check, M35 plan §7.3) lifts the forced signature engine's
//! size limits for the `sig` arm: 20 M matrix rows and columns and a 48 GiB live-byte budget, inside
//! the plan's 64 GiB research envelope. A result under it is labelled and never credited as a
//! default-limit completion (plan §8.3).
//!
//! `--live-budget-mb N` (#1186) sets the live budget to `N` MB (10^6 bytes) on every arm:
//! `F4Limits::max_live_bytes` with the entry cap lifted, so the byte budget binds at every field
//! width, and `SigF4Options::max_live_bytes` on `sig`. It is how a candidate shipping default is
//! read before it ships; a result under it is labelled like one under `--research-envelope`. Every
//! attempt reports `peak_live_entries`, `max_matrix_rows` and `max_matrix_columns` (conventional
//! arms; zero when the dispatcher's signature route answered) or `peak_live_bytes` (`sig`).
//! `--matrix-side N` sets `F4Limits::max_matrix_rows` and `max_matrix_columns` on the conventional
//! arms, which Adaptive's signature attempt reads scaled as the dispatcher scales any caller's, and
//! `SigF4Options`' on `sig` (#1442). Either flag replaces `--research-envelope`'s figure for it.
//!
//! `--memory-ceiling SIZE` (#1730) states the resident size the process may reach, in bytes or
//! with a binary suffix (`64G`), and derives every arm's limits from it through
//! `ResourcePolicy`: the live budget, the matrix caps of each engine, and the conversion's
//! dimension, operator and span limits. A more specific flag above or below replaces its own
//! figure.
//!
//! `--conversion-dimension N` and `--conversion-mb N` (#1442, for #1452) set the limits `--task lex`
//! and `point` convert under: `FglmOptions::max_quotient_dimension`, which caps the classical walk,
//! and `N` MB (10^6 bytes) each for the operators and the span, with the entry caps lifted. The
//! border batch's closure takes the same bytes at 16 an entry, in place of its fixed counts.
//! `--wiedemann-workers N` (#1779, M42 package S) sets `FglmOptions::wiedemann_workers`, the
//! team the Wiedemann route's products are shared across; the library's default (16) without it.
//! `--dependence-workers N` sets `FglmOptions::dependence_workers`, the same for the classical
//! walk's dependence stage; default 1, off.
//! `--border-ceiling SIZE` (#1778, opt-in) then replaces the border batch's limits with those
//! `ResourcePolicy::border_batch` derives from `SIZE`: a quarter of it for the closures live at
//! once, each closure's caps, and closures built as `ClosureRows::Multipliers`.
//! `--conversion classical|adaptive|wiedemann` (#1233, M42 package W) sets
//! `FglmOptions::conversion_strategy`, which forces a conversion route; `--dense-operator-rule
//! quarter|operations` sets `FglmOptions::dense_operator_rule`, the test `adaptive` declines a
//! dense last operator by. Without them the library default stands. `--stages` reports
//! `span_row_operations`, `normal_form_calls` and `operator_cells`, the counts that rule is
//! derived from.
//! `--conversion` is refused on the `gb` task; the forced-route arms (#1803,
//! `tools/campaign_manifest.py arms`) read the dispatcher against its alternatives with it.
//!
//! `--carry` (#1076, M35 plan §7.3 arms 4 and 5) sets `SignatureResearch::carry` on the `sig` arm: once
//! signature degree `D` is finished, the run stops and conventional F4 finishes it on the same
//! workers, from the original inputs (`restart`) or from the elements at minimal leads plus the
//! inputs (`continue`). `@fall` instead hands off after the first finished degree at which the
//! minimal-lead count falls below its running maximum. The handoff is reported as `carry`, and
//! `call_ns` charges both legs.
//!
//! `fallback` (#1134, research only) is `adaptive` followed by one rule. When the dispatcher's
//! conventional route stops with a size refusal (`TooManyRows`, `TooManyColumns`,
//! `TooManyNonzeros`, `TooManyLiveBytes`), the forced signature engine (`sig`'s options) runs with
//! the wall budget that remains. The discarded attempt is charged to `call_ns` and reported as
//! `fallback_from`.
//!
//! The engines set exactly the options `examples/m33_qualify.rs` gives the #1011 arms on Z0, so a
//! cell here is the arm #1011 qualified. A typed refusal or budget stop is a normal exit with
//! `status` "refused" or "stopped" and the error's `Debug` text, the shape `tools/bench-job`'s
//! selection-outcome classifier reads. `basis_sha256` is the corpus's `reduced-basis-v1` digest
//! (`tools/m34_public_corpus.py basis_digest`), so it compares directly with the panel's
//! `references.json`.

use rand::{rngs::StdRng, SeedableRng};
use std::time::{Duration, Instant};
#[cfg(feature = "research-sigf4")]
use zeebra::grobner::{F4Error, ShippingReason, SignatureRoute};
use zeebra::{
    fields::{
        BabyBear, Bls12_381Fr, Bn254Fr, KnownOrder, KoalaBear, PrimeFieldElement32,
        PrimeFieldElement64, Zp18446744073709551557, Zp2, Zp2147483647, Zp31, Zp32003,
    },
    grobner::{
        f4_columns_reported, f4_monte_carlo, f4_reported, fglm_to_lex_with_control,
        solve_from_lex_basis, ColumnBasis, ConversionStrategy, DenseOperatorRule, F4Diagnostics,
        F4Lanes, F4Limits, F4Options, F4Pairs, F4Parallel, F4Reduction, F4Statistics,
        F4Verification, FglmControl, FglmOptions, GradedEngine, HilbertSelection, MonteCarloZeros,
        ParallelForward, ParallelSymbolic, SolveOptions, SolveOutcome, SolveStages,
    },
    util::{peak_resident_bytes, Json, Sha256},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const ENGINES: [&str; 8] = [
    "f4", "cap16", "adaptive", "sig", "sig-mc", "fallback", "mc", "handover",
];

#[derive(Debug, PartialEq)]
struct Args {
    catalog: String,
    id: String,
    engine: String,
    workers: usize,
    /// `--require-pinned` (#1729): the affinity mask must hold exactly `workers` CPUs.
    require_pinned: bool,
    wall: Duration,
    stages: bool,
    /// `--lane31` or `--no-lane31`; `None` keeps the library defaults.
    lane31: Option<bool>,
    /// `--lane64` or `--no-lane64`; `None` keeps the library defaults.
    lane64: Option<bool>,
    lane_min_reuse: Option<u32>,
    no_column_scan: bool,
    no_lead_index: bool,
    syzygy_levels: bool,
    narrow_columns: bool,
    interreduction_lane: bool,
    /// `--interreduction-team` or `--no-interreduction-team`: `SigF4Options::interreduction_team`
    /// and `crate::grobner::sigf4::SignatureTuning::interreduction_team`; `None` keeps the library default.
    interreduction_team: Option<bool>,
    /// `--pairs-team` (#1806): `SignatureTuning::pairs_team` on both arms.
    pairs_team: bool,
    /// `--band` or `--no-band`: `SigF4Options::band` and `crate::grobner::sigf4::SignatureTuning::band`; `None` keeps
    /// the library defaults.
    band: Option<bool>,
    /// `--band-cascade` or `--no-band-cascade`: `SigF4Options::band_cascade` and
    /// `crate::grobner::sigf4::SignatureTuning::band_cascade`; `None` keeps the library default.
    band_cascade: Option<bool>,
    /// `--keep-cascade` or `--no-keep-cascade`: `SigF4Options::keep_cascade` and
    /// `crate::grobner::sigf4::SignatureTuning::keep_cascade`; `None` keeps the library default.
    keep_cascade: Option<bool>,
    /// `--band-min-sparse`: `SigF4Options::band_min_sparse_percent` on the `sig` arm.
    band_min_sparse: Option<u32>,
    /// `--parallel-symbolic` or `--no-parallel-symbolic`: `SigF4Options::parallel_symbolic` and
    /// its `F4Reduction` mirror; `None` keeps the library defaults.
    parallel_symbolic: Option<bool>,
    /// `--team-by-work ENTRIES`, `--sparse-high-degree`, `--resident-live-share`: #1805's rules.
    team_by_work: Option<u64>,
    narrow_by_terms: bool,
    sparse_high_degree: bool,
    resident_live_share: bool,
    /// `--variable-count-rules`: clear the three row-sized rules the library turns on.
    variable_count_rules: bool,
    reference_pairs: bool,
    lane16: bool,
    lane_min_entries: usize,
    /// `--lane16-min-reuse`; `None` keeps the library default.
    lane16_min_reuse: Option<u32>,
    hilbert: HilbertSelection,
    research_envelope: bool,
    /// `--live-budget-mb`, in bytes; `None` keeps the library default.
    live_budget: Option<usize>,
    /// `--matrix-side`; `None` keeps the library default.
    matrix_side: Option<usize>,
    /// `--memory-ceiling`, in bytes; `None` keeps the library's constants.
    memory_ceiling: Option<usize>,
    /// `--conversion-dimension`; `None` keeps the library default.
    conversion_dimension: Option<usize>,
    /// `--conversion-mb`, in bytes; `None` keeps the library default.
    conversion_bytes: Option<usize>,
    /// `--wiedemann-workers`; 1 keeps the scalar sequence on the calling thread.
    wiedemann_workers: usize,
    /// `--dependence-workers`; 1 keeps the dependence stage on the calling thread.
    dependence_workers: usize,
    /// `--border-ceiling`, in bytes; `None` keeps the border batch as the flags above leave it.
    border_ceiling: Option<usize>,
    /// `--conversion`; `None` keeps the library default.
    conversion: Option<ConversionStrategy>,
    /// `--dense-operator-rule`; `None` keeps the library default.
    dense_operator_rule: Option<DenseOperatorRule>,
    /// `--carry`: continue (true) or restart, and the boundary degree (`None` for `@fall`).
    carry: Option<(bool, Option<u64>)>,
    task: Task,
    /// `--seed`: the probabilistic route's seed, or `None` for the operating system's.
    seed: Option<u64>,
    /// `--sketches` and `--sketch-min-reuse`: the `sig-mc` arm's test strength and batch gate, or
    /// `None` for `SketchZeros`'s own.
    sketches: Option<u32>,
    sketch_min_reuse: Option<u32>,
    sketch_sample: Option<u32>,
    /// `--lane-census`: how finely the lane is counted.
    lane_census: Option<CensusDetail>,
    /// `--band-census`: whether the block pass is run first.
    band_census: Option<BandPass>,
    /// `--cascade-census`: the adjacent targets a claim of the parallel cascade takes.
    cascade_census: Option<usize>,
    /// `--team-idle`: the call's thread-seconds by stage.
    team_idle: bool,
    /// `--band-trace` and its sampling: the file, then every, window and the product cap.
    band_trace: Option<String>,
    band_sampling: (u64, u64, u64),
    /// `--symbolic-census`: the symbolic stage's work by round.
    symbolic_census: bool,
    column_basis: bool,
    /// `--id-terms` or `--no-id-terms`; `None` keeps the library defaults.
    id_terms: Option<bool>,
    /// `--shared-coefficients` or `--no-shared-coefficients`; `None` keeps the library defaults.
    shared_coefficients: Option<bool>,
    /// `--packed-keys`: `SigF4Options::packed_keys` on the `sig` arm.
    packed_keys: bool,
    /// `--row-reuse`: `SigF4Options::row_reuse` at its default budget on the `sig` arm.
    row_reuse: bool,
    /// `--adjacent-flat`: `AdjacentMode::Flat` on the `sig` arm.
    adjacent_flat: bool,
    /// `--table-prefetch`: `SigF4Options::table_prefetch` on the `sig` arm, as written.
    table_prefetch: String,
}

/// The basis in the form its entry point returned.
enum Basis<const N: usize, F: FiniteField> {
    Polynomials(Vec<MultivariatePolynomial<N, F>>),
    Columns(ColumnBasis<N, F>),
}

/// `--lane-census`'s detail, mirroring `sigf4::lane_census::Detail`, which only its feature builds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum CensusDetail {
    Batches,
    Arms,
    Runs,
}

/// #1798's `team_idle`: one object a stage, in nanoseconds of wall or of thread time.
#[cfg(feature = "research-team-idle")]
fn team_idle_json(report: &zeebra::grobner::sigf4::team_idle::Report) -> Json {
    use zeebra::grobner::sigf4::team_idle::Wait;
    let workers = report.workers;
    let stages = report.stages.iter().map(|s| {
        let mut fields = vec![
            ("stage".to_string(), Json::string(s.stage.name())),
            ("wall_ns".to_string(), Json::nanos(s.wall)),
            ("seated_ns".to_string(), Json::nanos(s.seated)),
        ];
        for wait in Wait::ALL {
            fields.push((
                format!("{}_wait_ns", wait.name()),
                Json::nanos(s.wait(wait)),
            ));
        }
        fields.push(("busy_ns".to_string(), Json::int(s.busy_ns())));
        fields.push(("idle_ns".to_string(), Json::int(s.idle_ns(workers))));
        let alone = s.one_thread(workers);
        fields.push(("one_thread_ns".to_string(), Json::nanos(alone)));
        Json::object(fields)
    });
    Json::object([
        ("workers", Json::size(workers)),
        ("wall_ns", Json::nanos(report.wall)),
        ("busy_ns", Json::int(report.busy_ns())),
        ("idle_ns", Json::int(report.idle_ns())),
        ("spinning_ns", Json::nanos(report.spinning())),
        ("stages", Json::Array(stages.collect())),
    ])
}

/// #1638's `stage_census`: interreduction as an object, bookkeeping as one array of integers a
/// batch, named by `round_fields`. Durations are nanoseconds.
#[cfg(feature = "research-stage-census")]
fn stage_census_json(census: &zeebra::grobner::sigf4::stage_census::StageCensus) -> Json {
    const FIELDS: [&str; 25] = [
        "pending",
        "signatures",
        "rewriter_calls",
        "targets",
        "elements",
        "pairs",
        "queries",
        "covered_before",
        "covered_in_round",
        "pushed",
        "pushed_covered_later",
        "inserts",
        "inserts_covered_before",
        "inserts_kept",
        "store_serial_ns",
        "store_inserts_ns",
        "store_queries_before_ns",
        "store_recheck_ns",
        "store_insert_checks_ns",
        "store_inserts_passing_ns",
        "select_sort_ns",
        "select_criteria_ns",
        "rank_ns",
        "pair_loop_ns",
        "insert_rest_ns",
    ];
    let ns = |d: std::time::Duration| d.as_nanos() as u64;
    let rounds = census.rounds.iter().map(|r| {
        let fields = [
            r.pending as u64,
            r.signatures as u64,
            r.rewriter_calls,
            r.targets as u64,
            r.elements as u64,
            r.pairs,
            r.store.queries as u64,
            r.store.covered_before as u64,
            r.store.covered_in_round as u64,
            r.store.pushed as u64,
            r.store.pushed_covered_later as u64,
            r.store.inserts as u64,
            r.store.inserts_covered_before as u64,
            r.store.inserts_kept as u64,
            ns(r.clocks.serial),
            ns(r.clocks.inserts),
            ns(r.clocks.queries_before),
            ns(r.clocks.recheck),
            ns(r.clocks.insert_checks),
            ns(r.clocks.inserts_passing),
            ns(r.select_sort),
            ns(r.select_criteria),
            ns(r.rank),
            ns(r.pair_loop),
            ns(r.insert_rest),
        ];
        Json::Array(fields.into_iter().map(Json::int).collect())
    });
    let interreduction = census.interreduction.as_ref().map_or(Json::Null, |i| {
        let rounds = i.rounds.iter().map(|r| {
            let fields = [r.searched, r.reducers, r.terms];
            Json::Array(fields.into_iter().map(Json::size).collect())
        });
        let products = i.seed_products.iter().map(|&p| Json::int(p));
        Json::object([
            ("seeds", Json::size(i.seeds)),
            ("seed_terms", Json::size(i.seed_terms)),
            ("columns", Json::size(i.columns)),
            ("rounds", Json::Array(rounds.collect())),
            ("seed_products", Json::Array(products.collect())),
            ("closure_ns", Json::nanos(i.closure)),
            ("order_ns", Json::nanos(i.order)),
            ("lane_ns", Json::nanos(i.lane)),
            ("sweep_ns", Json::nanos(i.sweep)),
            ("build_ns", Json::nanos(i.build)),
        ])
    });
    // The store's calls by signature index, over the run: calls, then nanoseconds.
    let indices = census.rounds.iter().map(|r| r.by_index.len()).max();
    let by_index = (0..indices.unwrap_or(0)).map(|index| {
        let own = census.rounds.iter().filter_map(|r| r.by_index.get(index));
        let (calls, serial) = own.fold((0, 0), |(calls, serial), i| {
            (calls + i.calls, serial + ns(i.serial))
        });
        Json::Array(vec![Json::int(calls), Json::int(serial)])
    });
    Json::object([
        ("interreduction", interreduction),
        ("store_by_index", Json::Array(by_index.collect())),
        (
            "round_fields",
            Json::Array(FIELDS.into_iter().map(Json::string).collect()),
        ),
        ("rounds", Json::Array(rounds.collect())),
    ])
}

/// #1637's `abandoned_batches`: one object a batch, each class as its targets and its products.
#[cfg(feature = "research-abandon-census")]
fn abandoned_json(batches: &[zeebra::grobner::sigf4::abandon_census::AbandonedBatch]) -> Json {
    let batches = batches.iter().map(|b| {
        let mut fields = vec![
            ("batch".to_string(), Json::size(b.batch)),
            ("targets".to_string(), Json::size(b.targets)),
            ("reducers".to_string(), Json::size(b.reducers)),
            ("columns".to_string(), Json::size(b.columns)),
            ("promotions".to_string(), Json::size(b.promotions)),
        ];
        let classes = [
            ("settled", b.settled),
            ("below", b.below),
            ("equal", b.equal),
            ("changed", b.changed),
        ];
        for (name, class) in classes {
            fields.push((format!("{name}_targets"), Json::size(class.targets)));
            fields.push((format!("{name}_products"), Json::int(class.products)));
        }
        fields.push(("settled_changed".to_string(), Json::size(b.settled_changed)));
        fields.push(("below_changed".to_string(), Json::size(b.below_changed)));
        fields.push((
            "changed_redone_products".to_string(),
            Json::int(b.changed_redone_products),
        ));
        fields.push((
            "promoted_elements".to_string(),
            Json::size(b.promoted_elements),
        ));
        fields.push((
            "promoted_singular".to_string(),
            Json::size(b.promoted_singular),
        ));
        fields.push((
            "cascade_products".to_string(),
            Json::int(b.cascade_products()),
        ));
        fields.push(("redone_products".to_string(), Json::int(b.redone_products)));
        fields.push((
            "promoted_products".to_string(),
            Json::int(b.promoted_products),
        ));
        Json::object(fields)
    });
    Json::Array(batches.collect())
}

/// `--symbolic-census`'s reply: `round_fields` names a round's integers, and each batch holds its
/// sorted columns, its renumbered handles and its rounds in order.
#[cfg(feature = "research-symbolic-census")]
fn symbolic_census_json(census: &zeebra::grobner::sigf4::symbolic_census::SymbolicCensus) -> Json {
    const FIELDS: [&str; 9] = [
        "searches",
        "cached",
        "indexed",
        "examined",
        "rows",
        "terms",
        "longest_row",
        "inserts",
        "sightings",
    ];
    let batches = census.batches.iter().map(|batch| {
        let rounds = batch.rounds.iter().map(|r| {
            let fields = [
                r.searches,
                r.cached,
                r.indexed,
                r.examined,
                r.rows,
                r.terms,
                r.longest_row,
                r.inserts,
                r.sightings,
            ];
            Json::Array(fields.into_iter().map(Json::int).collect())
        });
        Json::object([
            ("columns", Json::int(batch.columns)),
            ("handles", Json::int(batch.handles)),
            ("rounds", Json::Array(rounds.collect())),
        ])
    });
    Json::object([
        (
            "round_fields",
            Json::Array(FIELDS.into_iter().map(Json::string).collect()),
        ),
        ("batches", Json::Array(batches.collect())),
    ])
}

/// `--band-census`'s pass, mirroring `sigf4::band_census::Pass`, which only its feature builds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum BandPass {
    Serial,
    BlockFirst,
}

/// `--task` (#1189): what the attempt computes. Every task starts from the engine's grevlex basis.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Task {
    /// `gb`: the reduced grevlex basis.
    GrevlexBasis,
    /// `lex`: the reduced lex basis, by FGLM from the grevlex basis.
    LexBasis,
    /// `point`: one point, by the library's search over that lex basis.
    OnePoint,
}

impl Task {
    fn name(self) -> &'static str {
        match self {
            Task::GrevlexBasis => "gb",
            Task::LexBasis => "lex",
            Task::OnePoint => "point",
        }
    }
}

fn parse_args(raw: &[String]) -> Result<Args, String> {
    let mut a = Args {
        catalog: String::new(),
        id: String::new(),
        engine: "f4".into(),
        workers: 1,
        require_pinned: false,
        wall: Duration::from_secs(300),
        stages: false,
        lane31: None,
        lane64: None,
        lane_min_reuse: None,
        no_column_scan: false,
        no_lead_index: false,
        syzygy_levels: false,
        narrow_columns: false,
        interreduction_lane: false,
        interreduction_team: None,
        pairs_team: false,
        band: None,
        band_cascade: None,
        keep_cascade: None,
        band_min_sparse: None,
        parallel_symbolic: None,
        team_by_work: None,
        narrow_by_terms: false,
        sparse_high_degree: false,
        resident_live_share: false,
        variable_count_rules: false,
        reference_pairs: false,
        lane16: false,
        lane_min_entries: 0,
        lane16_min_reuse: None,
        hilbert: HilbertSelection::Off,
        research_envelope: false,
        live_budget: None,
        matrix_side: None,
        memory_ceiling: None,
        conversion_dimension: None,
        conversion_bytes: None,
        wiedemann_workers: FglmOptions::default().wiedemann_workers,
        dependence_workers: 1,
        border_ceiling: None,
        conversion: None,
        dense_operator_rule: None,
        carry: None,
        task: Task::GrevlexBasis,
        seed: None,
        sketches: None,
        sketch_min_reuse: None,
        sketch_sample: None,

        lane_census: None,
        band_census: None,
        cascade_census: None,
        team_idle: false,
        band_trace: None,
        band_sampling: (1, 1, u64::MAX),
        symbolic_census: false,
        column_basis: false,
        id_terms: None,
        shared_coefficients: None,
        packed_keys: false,
        row_reuse: false,
        adjacent_flat: false,
        table_prefetch: "off".to_string(),
    };
    let mut it = raw.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or(format!("{arg} needs a value"));
        match arg.as_str() {
            "--catalog" => a.catalog = value()?,
            "--id" => a.id = value()?,
            "--engine" => a.engine = value()?,
            "--workers" => a.workers = value()?.parse().map_err(|_| "--workers")?,
            "--wall-s" => a.wall = Duration::from_secs(value()?.parse().map_err(|_| "--wall-s")?),
            "--require-pinned" => a.require_pinned = true,
            "--stages" => a.stages = true,
            "--seed" => a.seed = Some(value()?.parse().map_err(|_| "--seed")?),
            "--sketches" => a.sketches = Some(value()?.parse().map_err(|_| "--sketches")?),
            "--sketch-min-reuse" => {
                a.sketch_min_reuse = Some(value()?.parse().map_err(|_| "--sketch-min-reuse")?)
            }
            "--sketch-sample" => {
                a.sketch_sample = Some(value()?.parse().map_err(|_| "--sketch-sample")?)
            }
            "--lane31" => a.lane31 = Some(true),
            "--no-lane31" => a.lane31 = Some(false),
            "--lane64" => a.lane64 = Some(true),
            "--no-lane64" => a.lane64 = Some(false),
            "--lane-min-reuse" => {
                a.lane_min_reuse = Some(value()?.parse().map_err(|_| "--lane-min-reuse")?)
            }
            "--no-column-scan" => a.no_column_scan = true,
            "--no-lead-index" => a.no_lead_index = true,
            "--syzygy-levels" => a.syzygy_levels = true,
            "--narrow-columns" => a.narrow_columns = true,
            "--interreduction-lane" => a.interreduction_lane = true,
            "--interreduction-team" => a.interreduction_team = Some(true),
            "--no-interreduction-team" => a.interreduction_team = Some(false),
            "--pairs-team" => a.pairs_team = true,
            "--band" => a.band = Some(true),
            "--no-band" => a.band = Some(false),
            "--band-cascade" => a.band_cascade = Some(true),
            "--no-band-cascade" => a.band_cascade = Some(false),
            "--keep-cascade" => a.keep_cascade = Some(true),
            "--no-keep-cascade" => a.keep_cascade = Some(false),
            "--parallel-symbolic" => a.parallel_symbolic = Some(true),
            "--no-parallel-symbolic" => a.parallel_symbolic = Some(false),
            "--team-by-work" => {
                a.team_by_work = Some(value()?.parse().map_err(|_| "--team-by-work")?)
            }
            "--variable-count-rules" => a.variable_count_rules = true,
            "--narrow-by-terms" => a.narrow_by_terms = true,
            "--sparse-high-degree" => a.sparse_high_degree = true,
            "--resident-live-share" => a.resident_live_share = true,
            "--band-min-sparse" => {
                a.band_min_sparse = Some(value()?.parse().map_err(|_| "--band-min-sparse")?)
            }
            "--reference-pairs" => a.reference_pairs = true,
            "--lane16" => a.lane16 = true,
            "--lane-min-entries" => {
                a.lane_min_entries = value()?.parse().map_err(|_| "--lane-min-entries")?
            }
            "--lane16-min-reuse" => {
                a.lane16_min_reuse = Some(value()?.parse().map_err(|_| "--lane16-min-reuse")?)
            }
            "--hilbert" => a.hilbert = hilbert_selection(&value()?)?,
            "--research-envelope" => a.research_envelope = true,
            "--matrix-side" => a.matrix_side = Some(value()?.parse().map_err(|_| "--matrix-side")?),
            "--live-budget-mb" => {
                let mb: usize = value()?.parse().map_err(|_| "--live-budget-mb")?;
                a.live_budget = Some(mb.saturating_mul(1_000_000));
            }
            "--memory-ceiling" => {
                a.memory_ceiling =
                    Some(zeebra::grobner::parse_memory_size(&value()?).ok_or("--memory-ceiling")?)
            }
            "--conversion-dimension" => {
                a.conversion_dimension =
                    Some(value()?.parse().map_err(|_| "--conversion-dimension")?)
            }
            "--dependence-workers" => {
                a.dependence_workers = value()?.parse().map_err(|_| "--dependence-workers")?
            }
            "--wiedemann-workers" => {
                a.wiedemann_workers = value()?.parse().map_err(|_| "--wiedemann-workers")?
            }
            "--conversion" => {
                a.conversion = Some(match value()?.as_str() {
                    "classical" => ConversionStrategy::Classical,
                    "adaptive" => ConversionStrategy::Adaptive,
                    "wiedemann" => ConversionStrategy::Wiedemann,
                    _ => return Err("--conversion".into()),
                })
            }
            "--dense-operator-rule" => {
                a.dense_operator_rule = Some(match value()?.as_str() {
                    "quarter" => DenseOperatorRule::QuarterDense,
                    "operations" => DenseOperatorRule::OperationCount,
                    _ => return Err("--dense-operator-rule".into()),
                })
            }
            "--conversion-mb" => {
                let mb: usize = value()?.parse().map_err(|_| "--conversion-mb")?;
                a.conversion_bytes = Some(mb.saturating_mul(1_000_000));
            }
            "--border-ceiling" => {
                a.border_ceiling =
                    Some(zeebra::grobner::parse_memory_size(&value()?).ok_or("--border-ceiling")?)
            }
            "--carry" => a.carry = Some(carry(&value()?)?),
            "--column-basis" => a.column_basis = true,
            "--id-terms" => a.id_terms = Some(true),
            "--no-id-terms" => a.id_terms = Some(false),
            "--shared-coefficients" => a.shared_coefficients = Some(true),
            "--no-shared-coefficients" => a.shared_coefficients = Some(false),
            "--packed-keys" => a.packed_keys = true,
            "--row-reuse" => a.row_reuse = true,
            "--adjacent-flat" => a.adjacent_flat = true,
            "--table-prefetch" => {
                let v = value()?;
                #[cfg(feature = "research-sigf4")]
                table_prefetch(&v)?;
                a.table_prefetch = v;
            }
            "--lane-census" => {
                a.lane_census = Some(match value()?.as_str() {
                    "batches" => CensusDetail::Batches,
                    "arms" => CensusDetail::Arms,
                    "runs" => CensusDetail::Runs,
                    d => {
                        return Err(format!(
                            "--lane-census takes batches, arms or runs, not {d}"
                        ))
                    }
                })
            }
            "--band-census" => {
                a.band_census = Some(match value()?.as_str() {
                    "serial" => BandPass::Serial,
                    "block-first" => BandPass::BlockFirst,
                    d => {
                        return Err(format!(
                            "--band-census takes serial or block-first, not {d}"
                        ))
                    }
                })
            }
            "--band-trace" => a.band_trace = Some(value()?),
            "--symbolic-census" => a.symbolic_census = true,
            "--team-idle" => a.team_idle = true,
            "--cascade-census" => {
                a.cascade_census = Some(
                    value()?
                        .parse()
                        .ok()
                        .filter(|&width| width > 0)
                        .ok_or("--cascade-census takes the targets a claim takes, 1 or more")?,
                )
            }
            "--band-trace-every" => {
                a.band_sampling.0 = value()?.parse().map_err(|_| "--band-trace-every")?
            }
            "--band-trace-window" => {
                a.band_sampling.1 = value()?.parse().map_err(|_| "--band-trace-window")?
            }
            "--band-trace-products" => {
                a.band_sampling.2 = value()?.parse().map_err(|_| "--band-trace-products")?
            }
            "--task" => {
                a.task = match value()?.as_str() {
                    "gb" => Task::GrevlexBasis,
                    "lex" => Task::LexBasis,
                    "point" => Task::OnePoint,
                    t => return Err(format!("unknown task {t}")),
                }
            }
            other => return Err(format!("unknown argument {other}")),
        }
    }
    if a.catalog.is_empty() || a.id.is_empty() {
        return Err("--catalog and --id are required".into());
    }
    if !ENGINES.contains(&a.engine.as_str()) {
        return Err(format!("unknown engine {}", a.engine));
    }
    if a.workers == 0 {
        return Err("--workers must be positive".into());
    }
    if a.conversion.is_some() && a.task == Task::GrevlexBasis {
        return Err("--conversion is for the lex and point tasks".into());
    }
    if a.row_reuse && a.engine != "sig" {
        return Err("--row-reuse is for the sig arm".into());
    }
    if a.adjacent_flat
        && !(a.engine == "sig" && a.workers == 1 && cfg!(feature = "research-adjacent"))
    {
        return Err(
            "--adjacent-flat is for the sig arm at one worker, under research-adjacent".into(),
        );
    }
    let columns = ["f4", "cap16", "adaptive", "sig"].contains(&a.engine.as_str());
    if a.column_basis && !(columns && a.task == Task::GrevlexBasis) {
        return Err("--column-basis is for f4, cap16, adaptive and sig on the gb task".into());
    }
    if a.lane_census.is_some() && (a.workers != 1 || !cfg!(feature = "research-lane-census")) {
        return Err(
            "--lane-census counts one worker's serial cascade, under research-lane-census".into(),
        );
    }
    if a.band_census.is_some()
        && (a.workers != 1 || a.engine != "sig" || !cfg!(feature = "research-band-census"))
    {
        return Err(
            "--band-census counts the sig arm at one worker, under research-band-census".into(),
        );
    }
    if a.cascade_census.is_some()
        && (a.workers < 2 || a.engine != "sig" || !cfg!(feature = "research-cascade-census"))
    {
        return Err(
            "--cascade-census counts the sig arm's parallel cascade, at more than one worker, \
             under research-cascade-census"
                .into(),
        );
    }
    if a.team_idle
        && (!["sig", "adaptive"].contains(&a.engine.as_str())
            || !cfg!(feature = "research-team-idle"))
    {
        return Err("--team-idle reads the sig and adaptive arms, under research-team-idle".into());
    }
    if a.band_trace.is_some() && a.band_census.is_none() {
        return Err("--band-trace needs --band-census".into());
    }
    if a.symbolic_census
        && (a.engine != "sig"
            || a.row_reuse
            || a.adjacent_flat
            || !cfg!(feature = "research-symbolic-census"))
    {
        return Err(
            "--symbolic-census counts the sig arm's default rows, under research-symbolic-census"
                .into(),
        );
    }
    Ok(a)
}

fn carry(spec: &str) -> Result<(bool, Option<u64>), String> {
    let bad = || format!("--carry takes restart@D, continue@D or MODE@fall, not {spec}");
    let (mode, degree) = spec.split_once('@').ok_or_else(bad)?;
    let degree = match degree {
        "fall" => None,
        d => Some(d.parse().map_err(|_| bad())?),
    };
    match mode {
        "restart" => Ok((false, degree)),
        "continue" => Ok((true, degree)),
        _ => Err(bad()),
    }
}

fn hilbert_selection(mode: &str) -> Result<HilbertSelection, String> {
    match mode {
        "off" => Ok(HilbertSelection::Off),
        "observe" => Ok(HilbertSelection::Observe),
        m => match m.strip_prefix("certified-zeros+").map(str::parse) {
            Some(Ok(slack)) => Ok(HilbertSelection::CertifiedZeros { slack }),
            _ => Err(format!("unknown Hilbert selection {mode}")),
        },
    }
}

#[derive(Debug)]
struct Record {
    id: String,
    digest: String,
    /// Decimal, so the 254- and 255-bit pairing scalar fields (#1189) are records too.
    characteristic: String,
    variables: Vec<String>,
    /// Coefficients as decimal residues, read into the field by [`from_decimal`].
    equations: Vec<Vec<(String, Vec<u32>)>>,
}

/// The element of `F` congruent to the non-negative decimal `digits`, of any width.
fn from_decimal<F: FiniteField>(digits: &str) -> Result<F, String> {
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("not a decimal residue: {digits:?}"));
    }
    // Horner in base 10^18, the largest power of ten below 2^64.
    let mut value = F::zero();
    for chunk in digits.as_bytes().chunks(18) {
        let text = std::str::from_utf8(chunk).expect("ASCII digits");
        let shift = (0..chunk.len()).fold(F::one(), |s, _| s * F::new(10));
        value = value * shift + F::new(text.parse().expect("at most 18 digits"));
    }
    Ok(value)
}

fn find_record(catalog: &str, id: &str) -> Result<Record, String> {
    let records = Json::parse(catalog).map_err(|e| format!("catalog is not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .ok_or(format!("no record {id}"))?;
    let text = |j: Option<&Json>, what: &str| {
        j.and_then(Json::as_str)
            .map(str::to_string)
            .ok_or(format!("{id}: missing {what}"))
    };
    if text(record.get("schema"), "schema")? != "corpus-instance-v1" {
        return Err(format!("{id}: not a corpus-instance-v1 record"));
    }
    if text(record.get("order"), "order")? != "grevlex" {
        return Err(format!("{id}: only grevlex records are supported"));
    }
    let field = record.get("field").ok_or(format!("{id}: missing field"))?;
    if field.get("extension_degree").and_then(Json::as_int) != Some(1) {
        return Err(format!("{id}: only prime fields are supported"));
    }
    let characteristic = text(field.get("characteristic"), "characteristic")?;
    if characteristic.is_empty() || !characteristic.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("{id}: characteristic is not a decimal integer"));
    }
    let variables = record
        .get("variables")
        .map_or(&[][..], Json::items)
        .iter()
        .map(|v| v.as_str().map(str::to_string).ok_or("non-string variable"))
        .collect::<Result<Vec<_>, _>>()?;
    let mut equations = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let mut terms = Vec::new();
        for term in equation.items() {
            let coefficient = match term.get("coefficient").map(Json::items) {
                Some([c]) => {
                    let c = text(Some(c), "coefficient")?;
                    if c.is_empty() || !c.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(format!("{id}: coefficient {c:?} is not a decimal residue"));
                    }
                    c
                }
                _ => return Err(format!("{id}: a prime-field coefficient is one integer")),
            };
            let exponents = term
                .get("exponents")
                .map_or(&[][..], Json::items)
                .iter()
                .map(|e| e.as_int().and_then(|e| u32::try_from(e).ok()))
                .collect::<Option<Vec<u32>>>()
                .ok_or(format!("{id}: bad exponent"))?;
            if exponents.len() != variables.len() {
                return Err(format!("{id}: exponent vector of the wrong length"));
            }
            terms.push((coefficient, exponents));
        }
        equations.push(terms);
    }
    Ok(Record {
        id: id.to_string(),
        digest: text(
            record.get("normalized_input_digest"),
            "normalized_input_digest",
        )?,
        characteristic,
        variables,
        equations,
    })
}

fn polynomials<const N: usize, F: FiniteField>(
    record: &Record,
) -> Vec<MultivariatePolynomial<N, F>> {
    record
        .equations
        .iter()
        .map(|terms| {
            let terms: Vec<(F, Monomial<N>)> = terms
                .iter()
                .map(|(c, e)| (from_decimal(c).expect("validated"), Monomial::new(e)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// JSON string as Python's `json.dumps(..., ensure_ascii=True)` writes it.
fn json_string(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// `reduced-basis-v1`: the compact, sorted-key JSON of `{basis, field, format, order, variables}`,
/// each element monic at its grevlex leading term with its terms sorted by exponent tuple, and the
/// elements sorted by their encoded bytes; exactly `tools/m34_public_corpus.py basis_digest`.
///
/// `order` is the basis' order as the digest names it, "grevlex" or (#1189) "lex". The scaling is
/// grevlex-monic under either, as `basis_digest` does; it only has to be canonical.
///
/// The elements' text is hashed as a stream rather than joined into one document (#1294), so the
/// harness holds one rendering of the basis beside it, not two.
fn reduced_basis_digest<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    record: &Record,
    order: &str,
) -> String {
    let elements = basis
        .iter()
        .filter(|p| !p.is_zero())
        .map(|p| p.terms().iter().collect());
    digest_of_elements(elements, record, order)
}

/// [`reduced_basis_digest`] read from a column basis' rows (#1342), with no polynomial built.
fn column_basis_digest<const N: usize, F: FiniteField>(
    basis: &ColumnBasis<N, F>,
    record: &Record,
    order: &str,
) -> String {
    let elements = (0..basis.len())
        .filter(|&i| !basis.row(i).is_empty())
        .map(|i| basis.terms(i).collect());
    digest_of_elements(elements, record, order)
}

/// Outside `digest_of_elements` so that the sort is compiled once per `N`, not per field (#1546).
fn sort_by_exponents<const N: usize>(terms: &mut [(&Monomial<N>, usize)]) {
    terms.sort_unstable_by(|a, b| a.0.exponents().cmp(b.0.exponents()));
}

/// The digest over nonzero elements, each given as its terms in any order.
fn digest_of_elements<'a, const N: usize, F: FiniteField + 'a>(
    elements: impl Iterator<Item = Vec<(&'a Monomial<N>, &'a F)>>,
    record: &Record,
    order: &str,
) -> String {
    use std::fmt::Write;
    let mut elements: Vec<String> = elements
        .map(|terms| {
            let lead = terms.iter().max_by(|a, b| ORDER.cmp(a.0, b.0)).unwrap();
            let scale = lead.1.inverse();
            let mut sorted: Vec<(&Monomial<N>, usize)> =
                terms.iter().enumerate().map(|(i, t)| (t.0, i)).collect();
            sort_by_exponents(&mut sorted);
            let mut out = String::from("[");
            for (i, &(m, term)) in sorted.iter().enumerate() {
                out.push_str(if i == 0 { "[[" } else { ",[[" });
                for (j, e) in m.exponents().iter().enumerate() {
                    let sep = if j == 0 { "" } else { "," };
                    write!(out, "{sep}{e}").unwrap();
                }
                write!(out, "],[\"{}\"]]", *terms[term].1 * scale).unwrap();
            }
            out.push(']');
            out.shrink_to_fit();
            out
        })
        .collect();
    elements.sort_unstable();
    let variables: Vec<String> = record.variables.iter().map(|v| json_string(v)).collect();
    let mut hash = Sha256::new();
    hash.update(b"{\"basis\":[");
    for (i, element) in elements.iter().enumerate() {
        if i > 0 {
            hash.update(b",");
        }
        hash.update(element.as_bytes());
    }
    hash.update(
        format!(
            "],\"field\":{{\"characteristic\":\"{}\",\"defining_polynomial\":[],\"extension_degree\":1}},\"format\":\"reduced-basis-v1\",\"order\":{},\"variables\":[{}]}}",
            record.characteristic,
            json_string(order),
            variables.join(",")
        )
        .as_bytes(),
    );
    hash.hex()
}

/// The options #1011's `m33_qualify` gives every engine: the wall budget and `workers` as both
/// teams' cap, then the one option an arm changes.
fn options(args: &Args) -> F4Options {
    let w = args.workers;
    // #1730: under `--memory-ceiling` the derived limits stand where the constants do.
    let default = match args.memory_ceiling {
        Some(bytes) => F4Options::conventional().with_memory_ceiling(bytes),
        None => F4Options::conventional(),
    };
    let shared = (F4Options::conventional()).configured(|options| {
        options.signature = zeebra::grobner::SignatureTuning {
            prime31_lane: args
                .lane31
                .unwrap_or(F4Options::conventional().signature.prime31_lane),
            prime64_lane: args
                .lane64
                .unwrap_or(F4Options::conventional().signature.prime64_lane),
            band: args
                .band
                .unwrap_or(F4Options::conventional().signature.band),
            band_cascade: args
                .band_cascade
                .unwrap_or(F4Options::conventional().signature.band_cascade),
            interreduction_team: args
                .interreduction_team
                .unwrap_or(F4Options::conventional().signature.interreduction_team),
            pairs_team: args.pairs_team,
            interreduction_lane: args.interreduction_lane,
            id_terms: args.id_terms.unwrap_or(default.signature.id_terms),
            shared_coefficients: args
                .shared_coefficients
                .unwrap_or(default.signature.shared_coefficients),
            keep_cascade: args.keep_cascade.unwrap_or(default.signature.keep_cascade),
            parallel_symbolic: args
                .parallel_symbolic
                .unwrap_or(default.signature.parallel_symbolic),
            team_by_work: args.team_by_work,
            narrow_by_terms: row_sized(
                args,
                args.narrow_by_terms,
                default.signature.narrow_by_terms,
            ),
            sparse_high_degree: row_sized(
                args,
                args.sparse_high_degree,
                default.signature.sparse_high_degree,
            ),
            resident_live_share: row_sized(
                args,
                args.resident_live_share,
                default.signature.resident_live_share,
            ),
            small_prime_lane_min_reuse: args
                .lane16_min_reuse
                .unwrap_or(default.signature.small_prime_lane_min_reuse),
            ..(F4Options::conventional()).signature
        };
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            max_matrix_rows: args.matrix_side.unwrap_or(default.limits.max_matrix_rows),
            max_matrix_columns: args
                .matrix_side
                .unwrap_or(default.limits.max_matrix_columns),
            max_live_bytes: args.live_budget.unwrap_or(default.limits.max_live_bytes),
            max_live_nonzeros: args
                .live_budget
                .map_or(default.limits.max_live_nonzeros, |_| usize::MAX),
            ..default.limits
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: args.stages,
            ..F4Diagnostics::default()
        };
        options.lanes = F4Lanes {
            prime31_lane: args.lane31 == Some(true),
            small_prime_lane: args.lane16,
            min_entries: args.lane_min_entries,
            ..F4Lanes::default()
        };
        options.reduction = F4Reduction {
            ..F4Reduction::conventional()
        };
        options.pairs = F4Pairs {
            hilbert: args.hilbert,
            ..F4Pairs::default()
        };
        options.parallel = F4Parallel {
            forward: if w == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto { max_workers: w }
            },
            symbolic: if w == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto { max_workers: w }
            },
        };
    });
    match args.engine.as_str() {
        "cap16" => shared.configured(|options| {
            options.pairs = F4Pairs {
                max_pairs_per_batch: Some(16),
                ..options.pairs
            };
        }),
        "adaptive" | "fallback" => shared.configured(|options| {
            options.reduction = F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..options.reduction
            };
        }),
        _ => shared,
    }
}

/// #1134's trigger: the conventional engine's size refusals. Time and batch budgets are the
/// caller's and never fall back.
#[cfg(feature = "research-sigf4")]
fn is_size_refusal(error: &F4Error) -> bool {
    matches!(
        error,
        F4Error::TooManyRows { .. }
            | F4Error::TooManyColumns { .. }
            | F4Error::TooManyNonzeros { .. }
            | F4Error::TooManyLiveBytes { .. }
    )
}

/// What [`fallback`] did: the discarded attempt's error and wall, when the rule fired, and the
/// route the answer came from.
#[cfg(feature = "research-sigf4")]
struct Fallback {
    first: Option<(String, Duration)>,
    route: Option<(String, usize)>,
}

/// `adaptive` under `options`, then on a size refusal from its conventional route the signature
/// engine with `sig(remaining wall)`. A refusal the dispatcher already fell back from
/// (`Shipping(Fallback)`) or one from the signature route is returned as it is: the signature
/// engine has run.
#[cfg(feature = "research-sigf4")]
fn fallback<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
    sig: impl Fn(Duration) -> zeebra::grobner::sigf4::SigF4Options,
) -> (Result<Vec<MultivariatePolynomial<N, F>>, String>, Fallback) {
    let clock = Instant::now();
    let (result, statistics) = f4_reported(system, ORDER, options);
    let dispatch = statistics.graded_route;
    let route = dispatch
        .as_ref()
        .map(|d| (format!("{:?}", d.route), d.workers));
    let conventional = matches!(
        dispatch.as_ref().map(|d| &d.route),
        Some(SignatureRoute::Shipping(reason)) if !matches!(reason, ShippingReason::Fallback(_))
    );
    match result {
        Err(error) if conventional && is_size_refusal(&error) => {
            let first = clock.elapsed();
            let remaining = options
                .limits
                .max_wall_time
                .map_or(Duration::MAX, |w| w.saturating_sub(first));
            let (result, _) =
                zeebra::grobner::sigf4::sig_f4_reported(system, ORDER, &sig(remaining));
            let workers = sig(remaining).workers;
            (
                result.map_err(|e| format!("{e:?}")),
                Fallback {
                    first: Some((format!("{error:?}"), first)),
                    route: Some(("Fallback".to_string(), workers)),
                },
            )
        }
        result => (
            result.map_err(|e| format!("{e:?}")),
            Fallback { first: None, route },
        ),
    }
}

/// `--table-prefetch`'s value: `off`, `rolling:D` with `D` at least 1, or `batched`.
#[cfg(feature = "research-sigf4")]
fn table_prefetch(v: &str) -> Result<zeebra::grobner::sigf4::TablePrefetch, String> {
    use zeebra::grobner::sigf4::TablePrefetch;
    match v.split_once(':') {
        None if v == "off" => Ok(TablePrefetch::Off),
        None if v == "batched" => Ok(TablePrefetch::Batched),
        Some(("rolling", d)) => match d.parse() {
            Ok(d) if d > 0 => Ok(TablePrefetch::Rolling(d)),
            _ => Err(format!(
                "--table-prefetch {v}: rolling needs a distance of at least 1"
            )),
        },
        _ => Err(format!("--table-prefetch {v}: off, rolling:D or batched")),
    }
}

#[cfg(feature = "research-sigf4")]
fn sig_options(args: &Args, wall: Duration) -> zeebra::grobner::sigf4::SigF4Options {
    let constants = zeebra::grobner::sigf4::SigF4Options::default();
    // #1730: under `--memory-ceiling` the derived limits stand where the constants do.
    let default = match args
        .memory_ceiling
        .map(zeebra::grobner::ResourcePolicy::from_memory_ceiling)
    {
        Some(policy) => (constants).configured(|options| {
            options.max_matrix_rows = policy.signature_matrix_rows();
            options.max_matrix_columns = policy.signature_matrix_columns();
            options.max_live_bytes = Some(policy.live_bytes());
            options.memory_ceiling = Some(policy.memory_ceiling());
        }),
        None => constants,
    };
    let shipping = (zeebra::grobner::sigf4::SigF4Options::default()).configured(|options| {
        options.tuning = zeebra::grobner::SignatureTuning {
            prime31_lane: args.lane31.unwrap_or(default.prime31_lane),
            prime31_lane_min_reuse: args
                .lane_min_reuse
                .unwrap_or(default.prime31_lane_min_reuse),
            prime64_lane: args.lane64.unwrap_or(default.prime64_lane),
            prime64_lane_min_reuse: args
                .lane_min_reuse
                .unwrap_or(default.prime64_lane_min_reuse),
            small_prime_lane_min_reuse: args
                .lane16_min_reuse
                .unwrap_or(default.small_prime_lane_min_reuse),
            column_scan: !args.no_column_scan,
            lead_index: !args.no_lead_index,
            syzygy_levels: args.syzygy_levels,
            narrow_columns: args.narrow_columns,
            interreduction_lane: args.interreduction_lane,
            interreduction_team: args
                .interreduction_team
                .unwrap_or(default.interreduction_team),
            pairs_team: args.pairs_team,
            band: args.band.unwrap_or(default.band),
            band_cascade: args.band_cascade.unwrap_or(default.band_cascade),
            keep_cascade: args.keep_cascade.unwrap_or(default.keep_cascade),
            parallel_symbolic: args.parallel_symbolic.unwrap_or(default.parallel_symbolic),
            resident_live_share: row_sized(
                args,
                args.resident_live_share,
                default.resident_live_share,
            ),
            team_by_work: args.team_by_work,
            band_min_sparse_percent: args
                .band_min_sparse
                .unwrap_or(default.band_min_sparse_percent),
            id_terms: args.id_terms.unwrap_or(default.id_terms),
            shared_coefficients: args
                .shared_coefficients
                .unwrap_or(default.shared_coefficients),
            packed_keys: args.packed_keys,
            row_reuse: args
                .row_reuse
                .then_some(zeebra::grobner::sigf4::row_reuse::DEFAULT_BUDGET),
            table_prefetch: table_prefetch(&args.table_prefetch).expect("checked when parsed"),
            ..(zeebra::grobner::sigf4::SigF4Options::default()).tuning
        };
        options.max_wall_time = Some(wall);
        options.memory_ceiling = default.memory_ceiling;
        options.workers = args.workers;
        options.parallel_cascade = args.workers > 1;
        options.small_prime_lane = args.lane16;
        options.lane_min_entries = args.lane_min_entries;
        options.research.carry = args.carry.map(|(proceed, degree)| {
            use zeebra::grobner::sigf4::carry::{Boundary, Carry, CarryMode};
            Carry {
                boundary: degree.map_or(Boundary::LeadFall, Boundary::Degree),
                mode: if proceed {
                    CarryMode::Continue
                } else {
                    CarryMode::Restart
                },
            }
        });
        options.research.reference_pairs = args.reference_pairs;
        #[cfg(feature = "research-adjacent")]
        {
            options.research.adjacent = if args.adjacent_flat {
                zeebra::grobner::sigf4::adjacent::AdjacentMode::Flat
            } else {
                zeebra::grobner::sigf4::adjacent::AdjacentMode::Off
            };
        }
        options.max_live_bytes = args.live_budget.map_or(default.max_live_bytes, Some);
        options.max_matrix_rows = args.matrix_side.unwrap_or(default.max_matrix_rows);
        options.max_matrix_columns = args.matrix_side.unwrap_or(default.max_matrix_columns);
    });
    if !args.research_envelope {
        return shipping;
    }
    (shipping).configured(|options| {
        options.max_matrix_rows = args.matrix_side.unwrap_or(RESEARCH_MATRIX_SIDE);
        options.max_matrix_columns = args.matrix_side.unwrap_or(RESEARCH_MATRIX_SIDE);
        options.max_live_bytes = Some(args.live_budget.unwrap_or(RESEARCH_LIVE_BYTES));
    })
}

/// The research envelope's signature-engine limits (`--research-envelope`).
#[cfg(feature = "research-sigf4")]
const RESEARCH_MATRIX_SIDE: usize = 20_000_000;
#[cfg(feature = "research-sigf4")]
const RESEARCH_LIVE_BYTES: usize = 48 << 30;

fn run<const N: usize, F: KnownOrder>(record: &Record, args: &Args) -> Vec<(&'static str, Json)> {
    let system = polynomials::<N, F>(record);
    #[cfg(feature = "research-lane-census")]
    let census_start = args.lane_census.map(|detail| {
        use zeebra::grobner::sigf4::lane_census::{start, ticks, Detail};
        start(match detail {
            CensusDetail::Batches => Detail::Batches,
            CensusDetail::Arms => Detail::Arms,
            CensusDetail::Runs => Detail::Runs,
        });
        ticks()
    });
    #[cfg(feature = "research-band-census")]
    if let Some(pass) = args.band_census {
        use zeebra::grobner::sigf4::band_census::{start, Pass, TraceSampling};
        let (every, window, max_products) = args.band_sampling;
        let sampling = args.band_trace.as_ref().map(|_| TraceSampling {
            every,
            window,
            max_products,
        });
        start(
            match pass {
                BandPass::Serial => Pass::Serial,
                BandPass::BlockFirst => Pass::BlockFirst,
            },
            sampling,
        );
    }
    #[cfg(feature = "research-symbolic-census")]
    if args.symbolic_census {
        zeebra::grobner::sigf4::symbolic_census::start();
    }
    #[cfg(feature = "research-cascade-census")]
    if let Some(width) = args.cascade_census {
        zeebra::grobner::sigf4::cascade_census::start(width);
    }
    let cpu_before = process_cpu();
    let clock = Instant::now();
    #[cfg_attr(not(feature = "research-sigf4"), allow(unused_mut))]
    let mut fallback_from = Json::Null;
    let mut staged: Vec<(&'static str, Json)> = Vec::new();
    #[cfg(feature = "research-team-idle")]
    if args.team_idle {
        zeebra::grobner::sigf4::team_idle::start(args.workers);
    }
    let (result, route) = match args.engine.as_str() {
        #[cfg(feature = "research-sigf4")]
        "sig" => {
            let options = sig_options(args, args.wall);
            let (result, statistics) = if args.column_basis {
                let (result, statistics) =
                    zeebra::grobner::sigf4::sig_f4_columns_reported(&system, ORDER, &options);
                (result.map(Basis::Columns), statistics)
            } else {
                let (result, statistics) =
                    zeebra::grobner::sigf4::sig_f4_reported(&system, ORDER, &options);
                (result.map(Basis::Polynomials), statistics)
            };
            if args.stages {
                staged.push(("counters", sig_counters(&statistics)));
                #[cfg(feature = "research-abandon-census")]
                staged.push(("abandoned_batches", abandoned_json(&statistics.abandoned)));
                #[cfg(feature = "research-stage-census")]
                staged.push(("stage_census", stage_census_json(&statistics.stage_census)));
            }
            staged.push(("batches", Json::size(statistics.batches)));
            staged.push((
                "peak_live_bytes",
                Json::size(statistics.claim_peak_live_bytes),
            ));
            staged.push(("max_matrix_rows", Json::size(statistics.max_matrix_rows)));
            staged.push((
                "max_matrix_columns",
                Json::size(statistics.max_matrix_columns),
            ));
            staged.push(("lane_batches", Json::size(statistics.lane_batches)));
            staged.push(("band_rows", Json::size(statistics.band_rows)));
            staged.push(("symbolic_pieces", Json::size(statistics.symbolic_pieces)));
            staged.push(("scan_batches", Json::size(statistics.scan_batches)));
            if args.row_reuse {
                let r = &statistics.row_reuse;
                staged.push((
                    "row_reuse",
                    Json::object([
                        ("rows", Json::int(r.rows)),
                        ("served_rows", Json::int(r.served_rows)),
                        ("terms", Json::int(r.terms)),
                        ("served_terms", Json::int(r.served_terms)),
                        ("unkept_rows", Json::int(r.unkept_rows)),
                        ("peak_bytes", Json::int(r.peak_bytes)),
                    ]),
                ));
            }
            #[cfg(feature = "research-adjacent")]
            if args.adjacent_flat {
                let b = &statistics.adjacent;
                let sum = |f: fn(&zeebra::grobner::sigf4::adjacent::AdjacentBatch) -> u64| {
                    Json::int(b.iter().map(f).sum::<u64>())
                };
                staged.push((
                    "adjacent",
                    Json::object([
                        ("rows", sum(|b| (b.targets + b.reducers) as u64)),
                        ("hit_rows", sum(|b| (b.target_hits + b.reducer_hits) as u64)),
                        ("terms", sum(|b| b.terms)),
                        ("saved_probes", sum(|b| b.saved_probes)),
                        ("unbuffered", sum(|b| b.unbuffered as u64)),
                        (
                            "peak_retained_bytes",
                            Json::int(b.iter().map(|b| b.retained_bytes).max().unwrap_or(0)),
                        ),
                    ]),
                ));
            }
            if let Some(report) = &statistics.carry {
                staged.push((
                    "carry",
                    Json::object([
                        ("degree", Json::size(report.degree as usize)),
                        ("seed", Json::size(report.seed)),
                        ("signature_elements", Json::size(report.signature_elements)),
                        ("prefix_ns", Json::nanos(report.prefix)),
                        ("conventional_ns", Json::nanos(report.conventional)),
                        (
                            "conventional_batches",
                            Json::size(report.conventional_batches),
                        ),
                    ]),
                ));
            }
            (
                result.map_err(|e| format!("{e:?}")),
                Some(("Forced".to_string(), args.workers)),
            )
        }
        #[cfg(feature = "research-sigf4")]
        "sig-mc" => {
            use zeebra::grobner::{sig_f4_monte_carlo, SketchZeros};
            let zeros = args
                .seed
                .map_or_else(SketchZeros::from_entropy, SketchZeros::new);
            let options = (sig_options(args, args.wall)).configured(|options| {
                options.parallel_cascade = false;
                options.sketch_zeros = Some(SketchZeros {
                    sketches: args.sketches,
                    min_reuse: args.sketch_min_reuse.unwrap_or(zeros.min_reuse),
                    sample: args.sketch_sample.unwrap_or(zeros.sample),
                    ..zeros
                });
            });
            match sig_f4_monte_carlo(&system, ORDER, &options) {
                Ok(run) => {
                    let (g, statistics) = (run.guarantee, &run.statistics);
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    let s = &statistics.sketch;
                    staged.push((
                        "sketch",
                        Json::object([
                            ("batches", Json::size(s.batches)),
                            ("tests", Json::size(s.tests)),
                            ("rows_ruled_zero", Json::size(s.rows_ruled_zero)),
                            ("failures", Json::int(s.failures)),
                            ("products", Json::int(s.products)),
                            ("sampled", Json::size(s.sampled)),
                            ("sampled_products", Json::int(s.sampled_products)),
                            ("refreshes", Json::size(s.refreshes)),
                            ("peak_bytes", Json::size(s.peak_bytes)),
                            ("capped", Json::Bool(s.capped)),
                        ]),
                    ));
                    if args.stages {
                        staged.push(("counters", sig_counters(statistics)));
                    }
                    staged.push(("batches", Json::size(statistics.batches)));
                    staged.push((
                        "peak_live_bytes",
                        Json::size(statistics.claim_peak_live_bytes),
                    ));
                    staged.push(("lane_batches", Json::size(statistics.lane_batches)));
                    staged.push(("scan_batches", Json::size(statistics.scan_batches)));
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("SignatureMonteCarlo".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        #[cfg(feature = "research-sigf4")]
        "fallback" => {
            let (result, report) =
                fallback(&system, &options(args), |wall| sig_options(args, wall));
            if let Some((error, wall)) = report.first {
                fallback_from = Json::object([
                    ("error", Json::string(error)),
                    ("call_ns", Json::nanos(wall)),
                ]);
            }
            (result.map(Basis::Polynomials), report.route)
        }
        #[cfg(feature = "research-sigf4")]
        "handover" => {
            use zeebra::grobner::sigf4::{
                carry::Boundary,
                handover::{f4_handover, HandoverOptions},
            };
            let options = HandoverOptions {
                boundary: args
                    .carry
                    .and_then(|(_, degree)| degree)
                    .map_or(Boundary::LeadFall, Boundary::Degree),
                monte_carlo: args
                    .seed
                    .map_or_else(MonteCarloZeros::from_entropy, MonteCarloZeros::new),
                signature: sig_options(args, args.wall),
            };
            match f4_handover(&system, ORDER, &options) {
                Ok(run) => {
                    let (g, s) = (run.guarantee, &run.statistics);
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    staged.push(("failed_blocks", Json::int(g.failures)));
                    let leg = s.conventional.as_ref();
                    let screen = leg.map(|l| l.monte_carlo);
                    staged.push((
                        "handover",
                        Json::object([
                            (
                                "degree",
                                s.degree.map_or(Json::Null, |d| Json::size(d as usize)),
                            ),
                            ("seed", Json::size(s.seed)),
                            ("prefix_ns", Json::nanos(s.prefix)),
                            ("leg_ns", Json::nanos(s.leg)),
                            (
                                "signature_products",
                                Json::int(s.signature.coefficient_products),
                            ),
                            ("signature_batches", Json::size(s.signature.batches)),
                            ("leg_batches", Json::size(leg.map_or(0, |l| l.batches))),
                            (
                                "screening_products",
                                Json::size(screen.map_or(0, |m| m.products)),
                            ),
                            (
                                "promoted_rows",
                                Json::size(screen.map_or(0, |m| m.promoted_rows)),
                            ),
                        ]),
                    ));
                    if let (true, Some(leg)) = (args.stages, leg) {
                        staged.push(("stages", f4_stages(leg)));
                        staged.push(("counters", f4_counters(leg)));
                    }
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("Handover".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        #[cfg(not(feature = "research-sigf4"))]
        "sig" | "sig-mc" | "fallback" | "handover" => (
            Err("Unsupported: built without research-sigf4".to_string()),
            None,
        ),
        "mc" => {
            let screened = (options(args)).configured(|options| {
                options.verification = F4Verification {
                    monte_carlo: Some(
                        args.seed
                            .map_or_else(MonteCarloZeros::from_entropy, MonteCarloZeros::new),
                    ),
                    ..options.verification
                };
            });
            match f4_monte_carlo(&system, ORDER, &screened) {
                Ok(run) => {
                    let g = run.guarantee;
                    staged.push((
                        "failure_bound",
                        Json::string(format!("{:e}", g.wrong_output_bound())),
                    ));
                    staged.push(("seed", Json::string(g.seed.to_string())));
                    staged.push(("seed_source", Json::string(format!("{:?}", g.seed_source))));
                    staged.push(("failed_blocks", Json::int(g.failures)));
                    // #1334: always-on, so a timed attempt still shows whether it screened.
                    let s = &run.statistics.monte_carlo;
                    staged.push((
                        "screening",
                        Json::object([
                            ("blocks", Json::size(s.blocks)),
                            ("discarded_blocks", Json::size(s.discarded_blocks)),
                            ("rows_ruled_zero", Json::size(s.rows_ruled_zero)),
                            ("strongest_test", Json::size(s.strongest_test as usize)),
                            ("products", Json::size(s.products)),
                        ]),
                    ));
                    if args.stages {
                        staged.push(("stages", f4_stages(&run.statistics)));
                        staged.push(("counters", f4_counters(&run.statistics)));
                    }
                    (
                        Ok(Basis::Polynomials(run.basis)),
                        Some(("MonteCarlo".to_string(), args.workers)),
                    )
                }
                Err(e) => (Err(format!("{e:?}")), None),
            }
        }
        _ => {
            let (result, statistics) = if args.column_basis {
                let (result, statistics) = f4_columns_reported(&system, ORDER, &options(args));
                (result.map(Basis::Columns), statistics)
            } else {
                let (result, statistics) = f4_reported(&system, ORDER, &options(args));
                (result.map(Basis::Polynomials), statistics)
            };
            staged.push((
                "peak_live_entries",
                Json::size(statistics.max_live_nonzeros),
            ));
            staged.push(("max_matrix_rows", Json::size(statistics.max_matrix_rows)));
            staged.push((
                "max_matrix_columns",
                Json::size(statistics.max_matrix_columns),
            ));
            staged.push(("band_rows", Json::size(statistics.signature_band_rows)));
            if args.stages {
                staged.push(("stages", f4_stages(&statistics)));
                staged.push(("counters", f4_counters(&statistics)));
            }
            if args.hilbert.is_active() {
                staged.push(("hilbert", hilbert_counts(&statistics)));
            }
            let route = statistics
                .graded_route
                .map(|d| (format!("{:?}", d.route), d.workers));
            (result.map_err(|e| format!("{e:?}")), route)
        }
    };
    let grevlex = clock.elapsed();
    #[cfg(feature = "research-team-idle")]
    if let Some(report) = zeebra::grobner::sigf4::team_idle::finish() {
        staged.push(("team_idle", team_idle_json(&report)));
    }
    #[cfg(feature = "research-lane-census")]
    if let Some(started) = census_start {
        use zeebra::grobner::sigf4::lane_census::{finish, ticks};
        let call = ("call_ticks".to_string(), ticks() - started);
        let counts = std::iter::once(call).chain(finish().fields());
        staged.push((
            "lane_census",
            Json::object(counts.map(|(name, n)| (name, Json::int(n)))),
        ));
    }
    #[cfg(feature = "research-band-census")]
    if args.band_census.is_some() {
        let (census, trace) = zeebra::grobner::sigf4::band_census::finish();
        let mut counts = census.fields();
        if let Some(path) = &args.band_trace {
            let p: u32 = record
                .characteristic
                .parse()
                .expect("a band trace is of a 31-bit prime");
            std::fs::write(path, trace.to_bytes(p)).expect("the band trace is written");
            counts.push(("trace_products".to_string(), trace.products()));
            counts.push(("trace_bands".to_string(), trace.bands.len() as u64));
            counts.push(("trace_pivots".to_string(), trace.pivots.len() as u64));
            counts.push(("trace_width".to_string(), u64::from(trace.width())));
        }
        staged.push((
            "band_census",
            Json::object(counts.into_iter().map(|(name, n)| (name, Json::int(n)))),
        ));
    }
    #[cfg(feature = "research-cascade-census")]
    if args.cascade_census.is_some() {
        let counts = zeebra::grobner::sigf4::cascade_census::finish().fields();
        staged.push((
            "cascade_census",
            Json::object(counts.into_iter().map(|(name, n)| (name, Json::int(n)))),
        ));
    }
    #[cfg(feature = "research-symbolic-census")]
    if args.symbolic_census {
        let census = zeebra::grobner::sigf4::symbolic_census::finish();
        staged.push(("symbolic_census", symbolic_census_json(&census)));
    }
    let (result, order) = match (args.task, result) {
        (Task::GrevlexBasis, result) => (result, "grevlex"),
        (task, Ok(basis)) => {
            staged.push(("grevlex_ns", Json::nanos(grevlex)));
            let basis = match basis {
                Basis::Polynomials(basis) => basis,
                Basis::Columns(basis) => basis.into_polynomials(),
            };
            (
                finish_task(task, &system, &basis, args, grevlex, &mut staged)
                    .map(Basis::Polynomials),
                "lex",
            )
        }
        (_, Err(e)) => (Err(e), "lex"),
    };
    let call = clock.elapsed();
    let call_cpu = process_cpu()
        .zip(cpu_before)
        .map(|(after, before)| after - before);
    // Read before the digest renders the basis (#1294): `peak_rss_bytes`, taken at exit, includes
    // that text, and this is the library's peak plus the parsed input.
    let call_peak = peak_resident_bytes();
    let status = match &result {
        Ok(_) => "complete",
        Err(e) if e.contains("Unsupported") => "refused",
        Err(_) => "stopped",
    };
    let mut fields = vec![
        ("status", Json::string(status)),
        ("task", Json::string(args.task.name())),
        (
            "error",
            result.as_ref().err().map_or(Json::Null, Json::string),
        ),
        (
            "route",
            route.as_ref().map_or(Json::Null, |r| Json::string(&r.0)),
        ),
        (
            "team",
            route.as_ref().map_or(Json::Null, |r| Json::size(r.1)),
        ),
        (
            "basis_sha256",
            result.as_ref().map_or(Json::Null, |b| {
                Json::string(match b {
                    Basis::Polynomials(b) => reduced_basis_digest(b, record, order),
                    Basis::Columns(b) => column_basis_digest(b, record, order),
                })
            }),
        ),
        (
            "basis_elements",
            result.as_ref().map_or(Json::Null, |b| {
                Json::size(match b {
                    Basis::Polynomials(b) => b.len(),
                    Basis::Columns(b) => b.len(),
                })
            }),
        ),
        ("call_ns", Json::nanos(call)),
        ("call_cpu_ns", call_cpu.map_or(Json::Null, Json::nanos)),
        (
            "call_peak_rss_bytes",
            call_peak.map_or(Json::Null, Json::int),
        ),
    ];
    if args.engine == "fallback" {
        fields.push(("fallback_from", fallback_from));
    }
    fields.extend(staged);
    fields
}

/// The process's user and system CPU time so far, every thread's and every joined thread's
/// (#1609). On Linux from `/proc/self/stat`, whose ticks are `USER_HZ`, fixed at 100 for user
/// space, so a difference resolves 10 ms. On macOS from `getrusage` (#1646), in microseconds.
/// `None` on any other target.
#[cfg(not(target_os = "macos"))]
fn process_cpu() -> Option<Duration> {
    let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
    // Fields 14 and 15 (utime, stime), counted after the parenthesised command name.
    let mut fields = stat[stat.rfind(')')? + 2..].split_whitespace().skip(11);
    let utime: u64 = fields.next()?.parse().ok()?;
    let stime: u64 = fields.next()?.parse().ok()?;
    Some(Duration::from_millis(10 * (utime + stime)))
}

#[cfg(target_os = "macos")]
fn process_cpu() -> Option<Duration> {
    /// Darwin's `struct timeval` on its 64-bit targets.
    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct Timeval {
        seconds: i64,
        micros: i32,
    }
    /// Darwin's `struct rusage`: the two times, then fourteen `long` counts this does not read.
    #[repr(C)]
    #[derive(Default)]
    struct Rusage {
        user: Timeval,
        system: Timeval,
        counts: [i64; 14],
    }
    extern "C" {
        fn getrusage(who: i32, usage: *mut Rusage) -> i32;
    }
    const RUSAGE_SELF: i32 = 0;
    let mut usage = Rusage::default();
    // SAFETY: `usage` is a live `struct rusage` of Darwin's layout, which the call fills.
    if unsafe { getrusage(RUSAGE_SELF, &mut usage) } != 0 {
        return None;
    }
    let time = |t: Timeval| {
        Duration::from_secs(t.seconds.max(0) as u64) + Duration::from_micros(t.micros.max(0) as u64)
    };
    Some(time(usage.user) + time(usage.system))
}

/// FGLM's options under `--conversion`, `--conversion-dimension`, `--conversion-mb` and
/// `--border-ceiling`.
fn fglm_options(args: &Args) -> FglmOptions {
    let mut options = FglmOptions {
        measure_stages: args.stages,
        wiedemann_workers: args.wiedemann_workers,
        dependence_workers: args.dependence_workers,
        ..FglmOptions::default()
    };
    if let Some(bytes) = args.memory_ceiling {
        options = options.with_memory_ceiling(bytes);
    }
    if let Some(strategy) = args.conversion {
        options.conversion_strategy = strategy;
    }
    if let Some(dimension) = args.conversion_dimension {
        options.max_quotient_dimension = dimension;
    }
    if let Some(rule) = args.dense_operator_rule {
        options.dense_operator_rule = rule;
    }
    if let Some(bytes) = args.conversion_bytes {
        options.max_operator_bytes = bytes;
        options.max_span_bytes = bytes;
        options.max_operator_entries = usize::MAX;
        options.max_span_entries = usize::MAX;
        // The border batch's own counts are fixed figures that stop Katsura-13 (#1452); under a
        // stated size its closure is bounded by those bytes, at F4's 16 bytes an entry.
        options.border_batch.max_nonzeros = bytes / 16;
        options.border_batch.max_reducer_rows = usize::MAX;
        options.border_batch.max_columns = usize::MAX;
    }
    if let Some(bytes) = args.border_ceiling {
        options.border_batch = zeebra::grobner::ResourcePolicy::from_memory_ceiling(bytes)
            .border_batch(options.border_batch);
    }
    options
}

/// The lex and point tasks after the engine's grevlex `basis` (#1189), inside what remains of the
/// wall budget: FGLM to the reduced lex basis, then for `point` the library's search over it. The
/// result is the lex basis; the point, its outcome and the stage clocks go to `staged`.
fn finish_task<const N: usize, F: KnownOrder>(
    task: Task,
    system: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    args: &Args,
    spent: Duration,
    staged: &mut Vec<(&'static str, Json)>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    let clock = Instant::now();
    let control = FglmControl::unlimited().with_time_limit(args.wall.saturating_sub(spent));
    let (lex, stats) = fglm_to_lex_with_control(basis, ORDER, &fglm_options(args), &control);
    staged.push(("fglm_ns", Json::nanos(clock.elapsed())));
    if args.stages {
        let timings = stats.timings;
        staged.push((
            "fglm",
            Json::object([
                (
                    "route",
                    lex.as_ref().map_or(Json::Null, |_| {
                        Json::string(format!("{:?}", stats.conversion_route))
                    }),
                ),
                (
                    "wiedemann_fallback",
                    stats
                        .wiedemann_fallback
                        .map_or(Json::Null, |reason| Json::string(format!("{reason:?}"))),
                ),
                (
                    "stopped_at",
                    stats
                        .stopped_at
                        .map_or(Json::Null, |stage| Json::string(format!("{stage:?}"))),
                ),
                ("quotient_dimension", Json::size(stats.quotient_dimension)),
                ("operators_built", Json::size(stats.operators_built)),
                ("operator_entries", Json::size(stats.operator_entries)),
                (
                    "operator_columns",
                    Json::size(stats.border.operator_columns),
                ),
                ("unit_columns", Json::size(stats.border.standard_columns)),
                ("operator_bytes", Json::size(stats.memory.operator_bytes)),
                ("operator_cells", Json::size(stats.memory.operator_cells)),
                (
                    "normal_form_calls",
                    Json::size(stats.border.normal_form_calls),
                ),
                ("span_row_operations", Json::size(stats.span_row_operations)),
                ("wiedemann_attempts", Json::size(stats.wiedemann_attempts)),
                ("wiedemann_products", Json::size(stats.wiedemann_products)),
                (
                    "operator_construction_ns",
                    Json::nanos(timings.operator_construction()),
                ),
                ("dependence_ns", Json::nanos(timings.dependence)),
                ("scalar_sequence_ns", Json::nanos(timings.scalar_sequence)),
                (
                    "scalar_reconstruction_ns",
                    Json::nanos(timings.scalar_reconstruction),
                ),
                (
                    "scalar_certificate_ns",
                    Json::nanos(timings.scalar_certificate),
                ),
            ]),
        ));
    }
    let lex = lex.map_err(|e| format!("{e:?}"))?;
    if task == Task::OnePoint {
        let clock = Instant::now();
        let mut rng = StdRng::seed_from_u64(1189);
        let search = SolveOptions {
            measure_stages: args.stages,
            ..SolveOptions::default()
        };
        let found = solve_from_lex_basis(&lex, system, &search, &mut rng);
        staged.push(("search_ns", Json::nanos(clock.elapsed())));
        let (outcome, statistics) = found.map_err(|e| format!("{e:?}"))?;
        if let Some(searched) = statistics.stages {
            // #1803: the point task's six stages; `spent` is the grevlex basis call.
            let s = SolveStages {
                basis: spent,
                ..searched
            }
            .with_conversion(&stats.timings);
            staged.push((
                "point_stages",
                Json::object([
                    ("basis_ns", Json::nanos(s.basis)),
                    ("operators_ns", Json::nanos(s.operators)),
                    ("sequence_ns", Json::nanos(s.sequence)),
                    ("dependence_ns", Json::nanos(s.dependence)),
                    ("extraction_ns", Json::nanos(s.extraction)),
                    ("check_ns", Json::nanos(s.check)),
                ]),
            ));
        }
        let (name, coordinates) = match outcome {
            SolveOutcome::Point(point) => (
                "found",
                Json::Array(point.iter().map(|c| Json::string(c.to_string())).collect()),
            ),
            SolveOutcome::NoBaseFieldPoint => ("none", Json::Null),
            SolveOutcome::Inconsistent => ("inconsistent", Json::Null),
        };
        staged.push(("point", Json::string(name)));
        staged.push(("coordinates", coordinates));
    }
    Ok(lex)
}

/// The stage clocks `F4Diagnostics::measure_stages` fills (`src/grobner/f4/statistics.rs`).
fn f4_stages(s: &F4Statistics) -> Json {
    let st = &s.stages;
    Json::object([
        ("symbolic_ns", Json::nanos(st.symbolic)),
        ("construction_ns", Json::nanos(st.construction)),
        ("elimination_ns", Json::nanos(st.elimination)),
        ("forward_ns", Json::nanos(st.forward)),
        ("fl_sweep_ns", Json::nanos(st.fl_sweep)),
        ("fl_echelon_ns", Json::nanos(st.fl_echelon)),
        ("backward_ns", Json::nanos(st.backward)),
        ("extraction_ns", Json::nanos(st.extraction)),
        ("interreduction_ns", Json::nanos(st.interreduction)),
        ("total_ns", Json::nanos(s.total)),
    ])
}

/// What the Hilbert selection did (#1080): always-on, so it costs a timed attempt nothing.
fn hilbert_counts(s: &F4Statistics) -> Json {
    let h = &s.hilbert;
    Json::object([
        ("count_route", Json::string(format!("{:?}", h.count_route))),
        ("degrees_certified", Json::size(h.degrees_certified)),
        ("pairs_certified_zero", Json::size(h.pairs_certified_zero)),
        ("pairs_withheld", Json::size(h.pairs_withheld)),
        (
            "predictions_unavailable",
            Json::size(h.predictions_unavailable),
        ),
        ("batches", Json::size(s.batches)),
        ("zero_rows", Json::size(s.zero_rows)),
    ])
}

/// A row-sized rule's setting (#1805): on when its flag asks or the library's default is on,
/// unless `--variable-count-rules` clears it.
fn row_sized(args: &Args, flag: bool, library: bool) -> bool {
    !args.variable_count_rules && (flag || library)
}

/// Conventional F4's always-on counters; none of them needs `measure_stages`.
fn f4_counters(s: &F4Statistics) -> Json {
    Json::object([
        ("batches", Json::size(s.batches)),
        ("pairs_reduced", Json::size(s.pairs_reduced)),
        ("zero_rows", Json::size(s.zero_rows)),
        ("elements_added", Json::size(s.elements_added)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        ("row_operations", Json::size(s.row_operations)),
        ("pivot_inversions", Json::size(s.pivot_inversions)),
        ("reducer_rows", Json::size(s.reducer_rows)),
        ("initial_nonzeros", Json::size(s.total_initial_nonzeros)),
        ("final_nonzeros", Json::size(s.total_final_nonzeros)),
        ("max_live_nonzeros", Json::size(s.max_live_nonzeros)),
        (
            "backward_products",
            Json::size(s.candidate_reduction.coefficient_products),
        ),
    ])
}

/// The forced signature engine's always-on counters and clocks.
#[cfg(feature = "research-sigf4")]
fn sig_counters(s: &zeebra::grobner::sigf4::SigF4Statistics) -> Json {
    Json::object([
        ("batches", Json::size(s.batches)),
        ("pairs_created", Json::size(s.pairs_created)),
        ("pairs_singular", Json::size(s.pairs_singular)),
        ("rejected_product", Json::size(s.rejected_product)),
        ("rejected_koszul", Json::size(s.rejected_koszul)),
        ("rejected_zero_row", Json::size(s.rejected_zero_row)),
        ("rejected_rewrite", Json::size(s.rejected_rewrite)),
        ("rejected_duplicate", Json::size(s.rejected_duplicate)),
        ("targets", Json::size(s.targets)),
        ("reducer_rows", Json::size(s.reducer_rows)),
        ("reductions_to_zero", Json::size(s.reductions_to_zero)),
        ("zero_rows", Json::size(s.zero_rows)),
        ("coefficient_products", Json::int(s.coefficient_products)),
        ("matrix_entries", Json::int(s.matrix_entries)),
        ("small_team_batches", Json::size(s.small_team_batches)),
        ("products_on_zero_rows", Json::int(s.products_on_zero_rows)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        (
            "signature_basis_elements",
            Json::size(s.signature_basis_elements),
        ),
        ("bookkeeping_ns", Json::nanos(s.bookkeeping)),
        ("element_hashing_ns", Json::nanos(s.element_hashing)),
        ("symbolic_ns", Json::nanos(s.symbolic)),
        ("elimination_ns", Json::nanos(s.elimination)),
        ("elimination_setup_ns", Json::nanos(s.elimination_setup)),
        ("elimination_settle_ns", Json::nanos(s.elimination_settle)),
        (
            "elimination_prereduce_ns",
            Json::nanos(s.elimination_prereduce),
        ),
        ("claim_phase_a_ns", Json::nanos(s.claim_phase_a)),
        ("claim_cascade_ns", Json::nanos(s.claim_cascade)),
        (
            "claim_announcement_waits",
            Json::int(s.claim_announcement_waits),
        ),
        ("claim_final_waits", Json::int(s.claim_final_waits)),
        (
            "claim_promotion_fallbacks",
            Json::size(s.claim_promotion_fallbacks),
        ),
        ("claim_promotion_kept", Json::size(s.claim_promotion_kept)),
        (
            "claim_discarded_products",
            Json::int(s.claim_discarded_products),
        ),
        ("claim_promoted_ns", Json::nanos(s.claim_promoted)),
        ("bookkeeping_select_ns", Json::nanos(s.bookkeeping_select)),
        ("interreduction_ns", Json::nanos(s.interreduction)),
        ("total_ns", Json::nanos(s.total)),
        ("elements_added", Json::size(s.elements_added)),
        (
            "reduced_basis_elements",
            Json::size(s.reduced_basis_elements),
        ),
        ("interreduction_rows", Json::size(s.interreduction_rows)),
        ("interreduction_team", Json::size(s.interreduction_team)),
        ("pairs_team_blocks", Json::size(s.pairs_team_blocks)),
        (
            "interreduction_columns",
            Json::size(s.interreduction_columns),
        ),
        (
            "interreduction_nonzeros",
            Json::size(s.interreduction_nonzeros),
        ),
        (
            "interreduction_products",
            Json::int(s.interreduction_products),
        ),
        #[cfg(feature = "research-sigf4-split")]
        ("split_batches", split_batches(&s.split)),
    ])
}

/// #1567: each batch of the serial cascade, in order, from the `research-sigf4-split` log.
#[cfg(feature = "research-sigf4-split")]
fn split_batches(log: &zeebra::grobner::sigf4::SplitLog) -> Json {
    Json::Array(
        log.batches
            .iter()
            .map(|b| {
                Json::object([
                    ("degree", Json::int(b.degree)),
                    ("targets", Json::size(b.targets)),
                    ("reducers", Json::size(b.reducers)),
                    ("columns", Json::size(b.columns)),
                    ("entries", Json::int(b.entries)),
                    (
                        "products",
                        Json::int(
                            b.parallel_products + b.serial_reducer_products + b.cascade_products,
                        ),
                    ),
                    ("cascade_products", Json::int(b.cascade_products)),
                    ("zero_rows", Json::size(b.zero_rows)),
                    ("elements", Json::size(b.elements)),
                    ("band_rows", Json::size(b.band_rows)),
                    ("lane_nonzeros", Json::int(b.lane_nonzeros)),
                    ("lane_sparse_nonzeros", Json::int(b.lane_sparse_nonzeros)),
                    ("setup_ns", Json::nanos(b.setup)),
                    ("parallel_pass_ns", Json::nanos(b.parallel_pass)),
                    ("serial_pass_ns", Json::nanos(b.serial_pass)),
                ])
            })
            .collect(),
    )
}

/// Every (characteristic, variable count) shape the full harness builds, read through `shapes!`.
///
/// Every field takes 2 to 16 variables. Some add the wider shapes a corpus has at that field: the
/// M34 public and structural corpora at 2^31 - 1 and 2^64 - 59, dense planted MQ over GF(31)
/// (#1442), and Eco-18 at the two other 64-bit primes. Each shape is a whole copy of every engine,
/// about 0.9 MB of machine code and two seconds of a release build (`docs/research/build-time.md`),
/// so a shape no record has is left out. To run one, add it here.
macro_rules! full_shapes {
    ($callback:ident) => {
        $callback! {
            "2" => Zp2: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            // 23 is #1789's planted MinRank support-minors rows (research/1789-minrank/smoke.jsonl).
            "31" => Zp31: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                           18, 20, 22, 23, 24, 26],
            "7681" => PrimeFieldElement32<7681>: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            "32003" => Zp32003: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23],
            "2147483647" => Zp2147483647: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                                           18, 20, 21, 22, 23, 24, 25, 34],
            "2013265921" => BabyBear: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 314, 612, 1208],
            // 18 to 22 are #1731's Poseidon2 rows at t = 16: 18 + R_P unknowns.
            "2130706433" => KoalaBear: [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
                                        18, 20, 21, 22],
            "18446744073709551557" => Zp18446744073709551557:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 34],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18],
            "18446744073709551263" => PrimeFieldElement64<18446744073709551263>:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18],
            // The pairing scalar fields (#1189) are capability rows: grobx needs p < 2^64.
            "21888242871839275222246405745257275088548364400416034343698204186575808495617" => Bn254Fr:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
            "52435875175126190479447740508185965837690552500527637822603658699938581184513" => Bls12_381Fr:
                [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
        }
    };
}

/// The shapes of M38's kernel rows (`docs/MILESTONE-SPARSE-LANE.md` §5), which a build with the
/// `m34-narrow-shapes` feature compiles in place of `full_shapes!` (#1574): Noon-9 (9 variables),
/// dense MQ-11 (11), Katsura-12, Chandrasekhar-H 12 and dense MQ-12 (12), and Eco-13 (13), at the
/// two scored 31-bit fields and the 64-bit guard. For development reads only: `tools/bench-job`
/// refuses a narrow binary in publication mode, by its build stamp.
macro_rules! kernel_shapes {
    ($callback:ident) => {
        $callback! {
            "2147483647" => Zp2147483647: [9, 11, 12, 13],
            "2013265921" => BabyBear: [9, 11, 12, 13],
            "18446744073709551557" => Zp18446744073709551557: [9, 11, 12, 13]
        }
    };
}

/// The shapes this build compiles: `kernel_shapes!` with the `m34-narrow-shapes` feature, else
/// `full_shapes!`.
#[cfg(not(feature = "m34-narrow-shapes"))]
macro_rules! shapes {
    ($callback:ident) => {
        full_shapes!($callback)
    };
}

#[cfg(feature = "m34-narrow-shapes")]
macro_rules! shapes {
    ($callback:ident) => {
        kernel_shapes!($callback)
    };
}

/// A shape list as a predicate on (characteristic, variable count). Compiles no engine; naming
/// each field type keeps a narrow build's imports in use.
macro_rules! membership {
    ($($p:literal => $f:ty: [$($n:literal),*]),*) => {
        |characteristic: &str, variables: usize| {
            $(let _ = std::marker::PhantomData::<$f>;)*
            matches!((characteristic, variables), $($(($p, $n))|*)|*)
        }
    };
}

/// Whether this build has the narrow shape set (`m34-narrow-shapes`, #1574).
const NARROW_SHAPES: bool = cfg!(feature = "m34-narrow-shapes");

/// The shape set this build compiles, as every reply's `shape_set` reports it.
const SHAPE_SET: &str = if NARROW_SHAPES {
    "m34-narrow-shapes"
} else {
    "full"
};

/// Whether `solve` builds an instantiation for a record of this shape.
fn instantiated(characteristic: &str, variables: usize) -> bool {
    shapes!(membership)(characteristic, variables)
}

/// Why a record of this shape cannot run, or `None` when this build has it. `narrow` is whether
/// the build has the narrow shape set. A shape the full harness has but a narrow build left out
/// names the feature, so the row fails as a build choice and not as a field the harness lacks.
fn shape_problem(characteristic: &str, variables: usize, narrow: bool) -> Option<String> {
    let full = full_shapes!(membership)(characteristic, variables);
    let built = if narrow {
        kernel_shapes!(membership)(characteristic, variables)
    } else {
        full
    };
    match (built, full) {
        (true, _) => None,
        (false, true) => Some(format!(
            "p = {characteristic} with {variables} variables is not compiled into this build: it \
             was built with `--features m34-narrow-shapes`, which keeps only M38's kernel-row \
             shapes (`kernel_shapes!` in examples/m34_matrix.rs). Rebuild without the feature"
        )),
        (false, false) => Some(format!(
            "no instantiation for p = {characteristic} with {variables} variables; add the shape \
             to `full_shapes!` in examples/m34_matrix.rs"
        )),
    }
}

fn solve(record: &Record, args: &Args) -> Result<Vec<(&'static str, Json)>, String> {
    let shape = (record.characteristic.as_str(), record.variables.len());
    if let Some(problem) = shape_problem(shape.0, shape.1, NARROW_SHAPES) {
        return Err(problem);
    }
    macro_rules! dispatch {
        ($($p:literal => $f:ty: [$($n:literal),*]),*) => {
            match shape {
                $($(($p, $n) => run::<$n, $f>(record, args),)*)*
                _ => unreachable!("`instantiated` admits a shape `solve` does not build"),
            }
        };
    }
    Ok(shapes!(dispatch))
}

/// The CPU list of this process's affinity mask, as the kernel prints it; `None` off Linux.
fn affinity_list() -> Option<String> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status
        .lines()
        .find_map(|l| l.strip_prefix("Cpus_allowed_list:"))?;
    Some(line.trim().to_string())
}

/// How many CPUs a kernel CPU list (`0-7,64`) names; `None` when it is malformed.
fn cpu_list_len(list: &str) -> Option<usize> {
    list.split(',').try_fold(0, |n, part| {
        let (lo, hi) = part.split_once('-').unwrap_or((part, part));
        let (lo, hi): (usize, usize) = (lo.trim().parse().ok()?, hi.trim().parse().ok()?);
        (lo <= hi).then(|| n + hi - lo + 1)
    })
}

/// #1729: why a launch whose mask is `affinity` is not `workers` workers on their own CPUs. A
/// 64-worker launch confined to two CCDs holds 16 or 32 CPUs and would time something else.
fn pinning_problem(workers: usize, affinity: Option<&str>) -> Option<String> {
    let Some(list) = affinity else {
        return Some("--require-pinned: this platform reports no affinity mask".into());
    };
    match cpu_list_len(list) {
        Some(n) if n == workers => None,
        Some(n) => Some(format!(
            "--require-pinned: {workers} workers on an affinity mask of {n} CPUs ({list})"
        )),
        None => Some(format!(
            "--require-pinned: unreadable affinity mask {list:?}"
        )),
    }
}

fn main() {
    let started = Instant::now();
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|e| panic!("{e}"));
    let affinity = affinity_list();
    // A failed attempt, never a typed refusal: the engine declined nothing.
    if let Some(problem) = args
        .require_pinned
        .then(|| pinning_problem(args.workers, affinity.as_deref()))
        .flatten()
    {
        panic!("{problem}");
    }
    let catalog = std::fs::read_to_string(&args.catalog).unwrap_or_else(|e| panic!("{e}"));
    let record = find_record(&catalog, &args.id).unwrap_or_else(|e| panic!("{e}"));
    // A shape a narrow build left out is a failed attempt, never a typed refusal: a refusal is a
    // normal exit that a campaign would score as the engine declining the row (#1574).
    let shape = (record.characteristic.as_str(), record.variables.len());
    if NARROW_SHAPES
        && full_shapes!(membership)(shape.0, shape.1)
        && !instantiated(shape.0, shape.1)
    {
        let problem = shape_problem(shape.0, shape.1, true).unwrap_or_default();
        panic!("{}: {problem}", record.id);
    }
    let mut fields = vec![
        ("id", Json::string(&record.id)),
        ("digest", Json::string(&record.digest)),
        ("characteristic", Json::string(&record.characteristic)),
        ("engine", Json::string(&args.engine)),
        ("shape_set", Json::string(SHAPE_SET)),
        ("workers", Json::size(args.workers)),
        (
            "affinity",
            affinity.as_deref().map_or(Json::Null, Json::string),
        ),
        ("lane31", args.lane31.map_or(Json::Null, Json::Bool)),
        ("lane64", args.lane64.map_or(Json::Null, Json::Bool)),
        ("reference_pairs", Json::Bool(args.reference_pairs)),
        ("syzygy_levels", Json::Bool(args.syzygy_levels)),
        ("table_prefetch", Json::string(&args.table_prefetch)),
        ("narrow_columns", Json::Bool(args.narrow_columns)),
    ];
    match solve(&record, &args) {
        Ok(solved) => fields.extend(solved),
        Err(e) => {
            fields.push(("status", Json::string("refused")));
            fields.push(("error", Json::string(format!("Unsupported: {e}"))));
        }
    }
    fields.push((
        "peak_rss_bytes",
        peak_resident_bytes().map(Json::int).unwrap_or(Json::Null),
    ));
    fields.push(("main_ns", Json::nanos(started.elapsed())));
    println!("{}", Json::object(fields).to_json().replace('\n', ""));
}

#[cfg(all(test, not(feature = "m34-narrow-shapes")))]
mod tests {
    use super::*;

    fn args(extra: &[&str]) -> Result<Args, String> {
        let mut raw: Vec<String> = ["--catalog", "c.json", "--id", "x@p31"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        raw.extend(extra.iter().map(|s| s.to_string()));
        parse_args(&raw)
    }

    const CATALOG: &str = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
        "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
        "variables":["x1","x2"],"normalized_input_digest":"d",
        "equations":[[{"exponents":[2,0],"coefficient":["3"]},{"exponents":[0,1],"coefficient":["1"]}],
                     [{"exponents":[0,2],"coefficient":["1"]},{"exponents":[0,0],"coefficient":["2147483646"]}]]}]"#;

    /// Arguments are validated: unknown engines, zero workers and missing inputs are refused.
    #[test]
    fn arguments_are_validated() {
        assert_eq!(
            args(&["--engine", "sig", "--workers", "8"])
                .unwrap()
                .workers,
            8
        );
        assert!(args(&["--engine", "entry"]).is_err());
        assert!(args(&["--workers", "0"]).is_err());
        assert!(parse_args(&["--id".into(), "x".into()]).is_err());
    }

    /// #1729: 32, 64 and 128 workers parse, and `--require-pinned` passes only a mask of exactly
    /// that many CPUs, so a 64-worker launch confined to two CCDs is refused.
    #[test]
    fn wide_worker_counts_need_a_mask_of_their_own_size() {
        for workers in ["32", "64", "128"] {
            let parsed = args(&["--workers", workers, "--require-pinned"]).unwrap();
            assert!(parsed.require_pinned);
            assert_eq!(parsed.workers.to_string(), workers);
        }
        assert!(!args(&[]).unwrap().require_pinned);
        assert_eq!(cpu_list_len("0-63"), Some(64));
        assert_eq!(cpu_list_len("8-23,72-87"), Some(32));
        assert_eq!(cpu_list_len("5"), Some(1));
        assert_eq!(cpu_list_len("7-3"), None);
        assert_eq!(cpu_list_len("a"), None);
        assert_eq!(pinning_problem(64, Some("0-63")), None);
        assert_eq!(pinning_problem(128, Some("0-127")), None);
        let confined = pinning_problem(64, Some("8-23")).unwrap();
        assert!(confined.contains("64 workers") && confined.contains("16 CPUs"));
        assert!(pinning_problem(64, Some("8-23,72-87")).is_some());
        assert!(pinning_problem(1, None).is_some());
    }

    /// #1729: a solve on 64 workers returns the one-worker basis.
    #[test]
    fn sixty_four_workers_return_the_one_worker_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |workers: &str| {
            let solved = solve(&record, &args(&["--workers", workers]).unwrap()).unwrap();
            let (_, value) = solved.iter().find(|(k, _)| *k == "basis_sha256").unwrap();
            value.to_json()
        };
        assert_eq!(digest("64"), digest("1"));
    }

    /// The reduced-basis digest equals `basis_digest` in `tools/m34_public_corpus.py` on a fixed basis.
    #[test]
    fn digest_matches_the_python_reference() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let basis = polynomials::<2, Zp2147483647>(&record);
        // python3 -c 'import sys; sys.path.insert(0,"tools"); import m34_public_corpus as m, json;
        //   r=json.loads(open("c.json").read())[0];
        //   print(m.basis_digest(r,[{(2,0):3,(0,1):1},{(0,2):1,(0,0):-1}]))'
        assert_eq!(
            reduced_basis_digest(&basis, &record, "grevlex"),
            "57758064fdf86dbe294d5d2209357d19fbaa82d4d6833a546e0156d72eff0bb2"
        );
    }

    /// #1342: `--column-basis` gives the default route's digest and element count at a 31-bit and
    /// a 64-bit prime on 1 and 4 workers, is refused off the gb task and the engines that have
    /// the entry point, with and without `--id-terms`.
    #[test]
    fn column_basis_keeps_the_digest() {
        assert!(args(&["--column-basis", "--task", "lex"]).is_err());
        assert!(args(&["--column-basis", "--engine", "mc"]).is_err());
        assert_eq!(args(&[]).unwrap().id_terms, None);
        assert_eq!(args(&["--id-terms"]).unwrap().id_terms, Some(true));
        assert_eq!(args(&["--no-id-terms"]).unwrap().id_terms, Some(false));
        let mut arms = vec![
            vec!["--engine", "f4"],
            vec!["--engine", "adaptive"],
            vec!["--engine", "adaptive", "--id-terms"],
            vec!["--engine", "adaptive", "--no-id-terms"],
        ];
        if cfg!(feature = "research-sigf4") {
            arms.push(vec!["--engine", "sig"]);
            arms.push(vec!["--engine", "sig", "--id-terms"]);
        }
        for p in ["2147483647", "18446744073709551557"] {
            for workers in ["1", "4"] {
                for arm in &arms {
                    let read = |extra: &[&str]| {
                        let mut flags = arm.clone();
                        flags.extend(["--workers", workers]);
                        flags.extend(extra);
                        let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                        ["basis_sha256", "basis_elements"]
                            .map(|key| field_of(&out, key).unwrap().to_json())
                    };
                    assert_eq!(
                        read(&["--column-basis"]),
                        read(&[]),
                        "p = {p}, {workers} workers, {arm:?}"
                    );
                }
            }
        }
    }

    /// #1415: `--shared-coefficients` and `--no-shared-coefficients` parse to the switch, reach
    /// the adaptive route and the `sig` arm, and keep the digest at a 31-bit and a 64-bit prime.
    #[test]
    fn shared_coefficients_keep_the_digest() {
        assert_eq!(args(&[]).unwrap().shared_coefficients, None);
        let on = args(&["--engine", "adaptive", "--shared-coefficients"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-shared-coefficients"]).unwrap();
        assert_eq!(on.shared_coefficients, Some(true));
        assert_eq!(off.shared_coefficients, Some(false));
        assert!(options(&on).signature.shared_coefficients);
        assert!(!options(&off).signature.shared_coefficients);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, on.wall).shared_coefficients);
            assert!(!sig_options(&off, off.wall).shared_coefficients);
        }
        let mut engines = vec!["adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["2147483647", "18446744073709551557"] {
            for engine in &engines {
                let read = |flag: &str| {
                    let flags = ["--engine", engine, "--column-basis", flag];
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                assert_eq!(
                    read("--shared-coefficients"),
                    read("--no-shared-coefficients"),
                    "p = {p}, {engine}"
                );
            }
        }
    }

    /// #1608: `--row-reuse` is refused off the `sig` arm, and with it the digest is the default's
    /// at 31 and 64 bits, at one and two workers, with packed keys off and on.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn row_reuse_keeps_the_digest() {
        assert!(!args(&[]).unwrap().row_reuse);
        assert!(args(&["--engine", "adaptive", "--row-reuse"]).is_err());
        for p in ["2147483647", "18446744073709551557"] {
            let read = |flags: &[&str]| {
                let flags = [&["--engine", "sig"], flags].concat();
                let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                (
                    field_of(&out, "basis_sha256").unwrap().to_json(),
                    field_of(&out, "row_reuse").map(Json::to_json),
                )
            };
            let (off, none) = read(&[]);
            assert!(none.is_none());
            for flags in [
                &["--row-reuse"][..],
                &["--row-reuse", "--packed-keys"],
                &["--row-reuse", "--workers", "2"],
            ] {
                let (digest, reuse) = read(flags);
                assert_eq!(digest, off, "p = {p}, {flags:?}");
                assert!(reuse.unwrap().contains("\"served_terms\""));
            }
        }
    }

    /// #1608: `--adjacent-flat` is refused off the one-worker `sig` arm or without its feature, and
    /// with it the flat buffer leaves the digest as the default's, with packed keys off and on.
    #[test]
    fn adjacent_flat_keeps_the_digest() {
        assert!(!args(&[]).unwrap().adjacent_flat);
        assert!(args(&["--engine", "adaptive", "--adjacent-flat"]).is_err());
        assert!(args(&["--engine", "sig", "--workers", "2", "--adjacent-flat"]).is_err());
        let on = args(&["--engine", "sig", "--adjacent-flat"]);
        assert_eq!(on.is_ok(), cfg!(feature = "research-adjacent"));
        #[cfg(feature = "research-adjacent")]
        for p in ["2147483647", "18446744073709551557"] {
            let read = |flags: &[&str]| {
                let flags = [&["--engine", "sig"], flags].concat();
                let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                (
                    field_of(&out, "basis_sha256").unwrap().to_json(),
                    field_of(&out, "adjacent").map(Json::to_json),
                )
            };
            let (off, none) = read(&[]);
            assert!(none.is_none());
            for flags in [
                &["--adjacent-flat"][..],
                &["--adjacent-flat", "--packed-keys"],
            ] {
                let (digest, adjacent) = read(flags);
                assert_eq!(digest, off, "p = {p}, {flags:?}");
                assert!(adjacent.unwrap().contains("\"saved_probes\""));
            }
        }
    }

    /// The column digest equals the polynomial digest on a fixed basis with a zero element.
    #[test]
    fn column_digest_is_the_polynomial_digest() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let mut basis = polynomials::<2, Zp2147483647>(&record);
        basis.push(MultivariatePolynomial::zero());
        let columns = ColumnBasis::from_polynomials(basis.clone(), ORDER);
        assert_eq!(
            column_basis_digest(&columns, &record, "grevlex"),
            reduced_basis_digest(&basis, &record, "grevlex")
        );
    }

    /// #1134's trigger is the four size refusals; batch budgets are the caller's and never fall back.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn fallback_triggers_on_size_refusals_only() {
        assert!(is_size_refusal(&F4Error::TooManyColumns { limit: 1 }));
        assert!(is_size_refusal(&F4Error::TooManyRows { limit: 1 }));
        assert!(is_size_refusal(&F4Error::TooManyNonzeros {
            nonzeros: 2,
            limit: 1
        }));
        assert!(is_size_refusal(&F4Error::TooManyLiveBytes {
            bytes: 2,
            limit: 1
        }));
        assert!(!is_size_refusal(&F4Error::TooManyBatches { limit: 1 }));
        assert!(!is_size_refusal(&F4Error::StoppedByObserver));
    }

    /// A conventional size refusal re-runs the signature engine, which completes with the same
    /// basis; a conventional completion is returned as it is, with no second attempt.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn fallback_reruns_the_signature_engine_after_a_size_refusal() {
        // Cyclic-4's degrees spread 1..4, so the dispatch keeps it on conventional F4.
        let system = zeebra::grobner::benchmark_systems::cyclic::<4, Zp2147483647>();
        let wall = Duration::from_secs(10);
        let sig = |remaining| {
            let mut options = zeebra::grobner::sigf4::SigF4Options::default();
            options.max_wall_time = Some(remaining);
            options
        };
        let adaptive = (F4Options::conventional()).configured(|options| {
            options.limits = F4Limits {
                max_wall_time: Some(wall),
                ..F4Limits::default()
            };
            options.reduction = F4Reduction {
                graded_engine: GradedEngine::Adaptive,
                ..F4Reduction::conventional()
            };
        });
        let (plain, quiet) = fallback(&system, &adaptive, sig);
        assert!(quiet.first.is_none(), "a completion never falls back");
        let tight = adaptive.clone().configured(|options| {
            options.limits.max_matrix_columns = 1;
        });
        let (rescued, fired) = fallback(&system, &tight, sig);
        let first = fired.first.expect("the size refusal falls back");
        assert!(first.0.contains("TooManyColumns"), "{}", first.0);
        assert_eq!(rescued.unwrap(), plain.unwrap());
    }

    /// `--stages` is off by default and parsed when given.
    #[test]
    fn stages_flag_is_parsed() {
        assert!(!args(&[]).unwrap().stages);
        assert!(args(&["--stages"]).unwrap().stages);
    }

    /// `--lane-census` takes `batches`, `arms` or `runs` at one worker, and only under its feature.
    #[test]
    fn lane_census_flag_is_parsed() {
        assert_eq!(args(&[]).unwrap().lane_census, None);
        assert!(args(&["--lane-census", "rows"]).is_err());
        assert!(args(&["--lane-census", "arms", "--workers", "2"]).is_err());
        let on = cfg!(feature = "research-lane-census");
        for (name, detail) in [
            ("batches", CensusDetail::Batches),
            ("arms", CensusDetail::Arms),
            ("runs", CensusDetail::Runs),
        ] {
            let parsed = args(&["--lane-census", name]);
            assert_eq!(
                parsed.ok().and_then(|a| a.lane_census),
                on.then_some(detail)
            );
        }
    }

    /// #1609: a forced `sig` attempt reports elimination's serial ends and the parallel cascade's
    /// two passes inside its elimination clock, and the cascade's only above one worker.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn sig_counters_split_elimination_by_pass() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        for workers in ["1", "2"] {
            let argv = ["--engine", "sig", "--stages", "--workers", workers];
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            let counters = field_of(&out, "counters").expect("counters");
            let int = |k: &str| counters.get(k).and_then(Json::as_int).expect(k);
            let passes = int("claim_phase_a_ns") + int("claim_cascade_ns");
            let ends = int("elimination_setup_ns") + int("elimination_settle_ns");
            assert!(int("elimination_setup_ns") > 0);
            assert!(ends + passes + int("elimination_prereduce_ns") <= int("elimination_ns"));
            assert_eq!(
                int("elimination_prereduce_ns") > 0,
                int("claim_promotion_fallbacks") > 0
            );
            assert_eq!(passes > 0, workers == "2");
            assert!(int("bookkeeping_select_ns") <= int("bookkeeping_ns"));
            assert!(int("claim_announcement_waits") + int("claim_final_waits") >= 0);
            assert!(int("claim_promotion_fallbacks") >= 0);
            let cpu = field_of(&out, "call_cpu_ns").expect("call_cpu_ns");
            let tick = if cfg!(target_os = "linux") {
                10_000_000
            } else {
                1_000
            };
            assert!(cpu.as_int().is_some_and(|ns| ns >= 0 && ns % tick == 0));
        }
    }

    /// The process CPU clock has a source on Linux and on macOS, and it counts work: a spin of
    /// 50 ms of wall time on this thread moves it by at least 20 ms.
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn process_cpu_counts_this_threads_work() {
        let before = process_cpu().expect("a process CPU clock");
        let wall = Instant::now();
        let mut x = 1u64;
        while wall.elapsed() < Duration::from_millis(50) {
            x = std::hint::black_box(x.wrapping_mul(6364136223846793005).wrapping_add(1));
        }
        let spent = process_cpu().expect("a process CPU clock") - before;
        assert!(spent >= Duration::from_millis(20), "{spent:?}");
        assert!(spent < Duration::from_secs(60), "{spent:?}");
    }

    /// `--band-census` takes `serial` or `block-first` on the `sig` arm at one worker, under its feature.
    #[test]
    fn band_census_flag_is_parsed() {
        assert_eq!(args(&[]).unwrap().band_census, None);
        assert!(args(&["--engine", "sig", "--band-census", "rows"]).is_err());
        assert!(args(&["--band-census", "serial"]).is_err());
        assert!(args(&[
            "--engine",
            "sig",
            "--band-census",
            "serial",
            "--workers",
            "2"
        ])
        .is_err());
        assert!(args(&["--engine", "sig", "--band-trace", "t"]).is_err());
        let on = cfg!(feature = "research-band-census");
        for (name, pass) in [
            ("serial", BandPass::Serial),
            ("block-first", BandPass::BlockFirst),
        ] {
            let parsed = args(&["--engine", "sig", "--band-census", name]);
            assert_eq!(parsed.ok().and_then(|a| a.band_census), on.then_some(pass));
        }
    }

    /// Under `research-stage-census` a staged `sig` attempt carries the census, and its rounds
    /// add up to the reply's own counters.
    #[cfg(feature = "research-stage-census")]
    #[test]
    fn stage_census_adds_up_to_the_counters() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let argv = ["--engine", "sig", "--stages"];
        let out = solve(&record, &args(&argv).unwrap()).unwrap();
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
        let counters = field_of(&out, "counters").expect("counters");
        let census = field_of(&out, "stage_census").expect("stage_census");
        let list = |j: &Json, k: &str| match j.get(k) {
            Some(Json::Array(items)) => items.clone(),
            _ => panic!("{k}"),
        };
        let fields: Vec<String> = list(census, "round_fields")
            .iter()
            .map(|f| f.to_json().trim_matches('"').to_string())
            .collect();
        let at = |name: &str| fields.iter().position(|f| f == name).expect("a field");
        let rounds = list(census, "rounds");
        let column = |name: &str| -> i128 {
            let k = at(name);
            rounds
                .iter()
                .map(|round| match round {
                    Json::Array(cells) => cells[k].as_int().expect("an integer"),
                    _ => panic!("a round"),
                })
                .sum()
        };
        assert_eq!(column("elements"), int(counters, "elements_added"));
        assert_eq!(
            column("queries"),
            column("covered_before") + column("covered_in_round") + column("pushed")
        );
        let interreduction = census.get("interreduction").expect("interreduction");
        let products: i128 = list(interreduction, "seed_products")
            .iter()
            .map(|p| p.as_int().expect("an integer"))
            .sum();
        assert_eq!(products, int(counters, "interreduction_products"));
        assert_eq!(
            list(interreduction, "seed_products").len() as i128,
            int(interreduction, "seeds")
        );
        let calls: i128 = list(census, "store_by_index")
            .iter()
            .map(|index| match index {
                Json::Array(cells) => cells[0].as_int().expect("an integer"),
                _ => panic!("an index"),
            })
            .sum();
        assert_eq!(calls, column("queries") + column("inserts"));
    }

    /// `--team-idle` is accepted on the `sig` and `adaptive` arms under its feature, and refused elsewhere.
    #[test]
    fn team_idle_flag_is_parsed() {
        assert!(!args(&[]).unwrap().team_idle);
        assert!(args(&["--engine", "f4", "--team-idle"]).is_err());
        for engine in ["sig", "adaptive"] {
            let parsed = args(&["--engine", engine, "--team-idle"]);
            assert_eq!(parsed.is_ok(), cfg!(feature = "research-team-idle"));
        }
    }

    /// Under `research-team-idle` a `sig` attempt's stages account for every thread-second of the
    /// recording, and the digest is the one the same attempt has without the flag.
    #[cfg(feature = "research-team-idle")]
    #[test]
    fn team_idle_accounts_for_the_call_and_keeps_the_digest() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = ["--engine", "sig", "--workers", "3"];
        let read = [&plain[..], &["--team-idle"]].concat();
        let without = solve(&record, &args(&plain).unwrap()).unwrap();
        let out = solve(&record, &args(&read).unwrap()).unwrap();
        assert!(field_of(&without, "team_idle").is_none());
        let digest = |fields: &[(&'static str, Json)]| field_of(fields, "basis_sha256").cloned();
        assert!(digest(&out).is_some());
        assert_eq!(digest(&out), digest(&without));

        let idle = field_of(&out, "team_idle").expect("team_idle");
        let int = |json: &Json, k: &str| json.get(k).and_then(Json::as_int).expect(k);
        let stages = idle.get("stages").expect("stages").items();
        assert!(stages.iter().any(|s| int(s, "seated_ns") > 0));
        let sum = |k: &str| stages.iter().map(|s| int(s, k)).sum::<i128>();
        assert_eq!(sum("wall_ns"), int(idle, "wall_ns"));
        assert_eq!(sum("busy_ns") + sum("idle_ns"), 3 * int(idle, "wall_ns"));
        assert_eq!(sum("busy_ns"), int(idle, "busy_ns"));
        let call = field_of(&out, "call_ns")
            .and_then(Json::as_int)
            .expect("call_ns");
        assert!(int(idle, "wall_ns") <= call);
    }

    /// `--cascade-census` takes a claim width on the `sig` arm above one worker, under its feature.
    #[test]
    fn cascade_census_flag_is_parsed() {
        assert_eq!(args(&[]).unwrap().cascade_census, None);
        let sig = ["--engine", "sig", "--workers", "4", "--cascade-census"];
        assert!(args(&[&sig[..], &["0"]].concat()).is_err());
        assert!(args(&["--engine", "sig", "--cascade-census", "4"]).is_err());
        assert!(args(&["--workers", "4", "--cascade-census", "4"]).is_err());
        let on = cfg!(feature = "research-cascade-census");
        for width in [1usize, 4] {
            let parsed = args(&[&sig[..], &[width.to_string().as_str()]].concat());
            assert_eq!(
                parsed.ok().and_then(|a| a.cascade_census),
                on.then_some(width)
            );
        }
    }

    /// `--cascade-census` keeps an uncounted attempt's digest and counters, and its applications
    /// sum to the products the cascade's outcomes report, at either claim width.
    #[cfg(feature = "research-cascade-census")]
    #[test]
    fn cascade_census_keeps_the_digest_and_sums_to_the_outcomes() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let team = ["--engine", "sig", "--stages", "--workers", "3"];
        let plain = solve(&record, &args(&team).unwrap()).unwrap();
        let basis = |out: &[(&'static str, Json)]| field_of(out, "basis_sha256").unwrap().to_json();
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
        assert!(field_of(&plain, "cascade_census").is_none());
        let mut digests = Vec::new();
        for width in ["1", "4"] {
            let argv = [&team[..], &["--cascade-census", width]].concat();
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            assert_eq!(basis(&out), basis(&plain));
            let census = field_of(&out, "cascade_census").expect("cascade_census");
            let (counters, plain_counters) = (
                field_of(&out, "counters").expect("counters"),
                field_of(&plain, "counters").expect("counters"),
            );
            assert_eq!(
                int(counters, "coefficient_products"),
                int(plain_counters, "coefficient_products")
            );
            for kind in ["kept", "abandoned"] {
                let mut products = 0;
                for pass in ["block_pass", "finish"] {
                    for source in ["block", "target"] {
                        for arm in ["sparse", "dense", "field"] {
                            let name = format!("{kind}_{pass}_{source}_{arm}_products");
                            products += int(census, &name);
                        }
                    }
                }
                assert_eq!(products, int(census, &format!("{kind}_outcome_products")));
            }
            digests.push(int(census, "rows_digest"));
        }
        assert_eq!(digests[0], digests[1]);
    }

    /// Under `research-abandon-census` a staged `sig` attempt lists a batch for every promotion
    /// fallback, with every target in one class, and nothing at one worker.
    #[cfg(feature = "research-abandon-census")]
    #[test]
    fn abandoned_batches_match_the_promotion_fallbacks() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
        for workers in ["1", "3"] {
            let argv = ["--engine", "sig", "--stages", "--workers", workers];
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            let counters = field_of(&out, "counters").expect("counters");
            let Some(Json::Array(batches)) = field_of(&out, "abandoned_batches") else {
                panic!("abandoned_batches");
            };
            assert_eq!(
                batches.len() as i128,
                int(counters, "claim_promotion_fallbacks")
            );
            assert!(workers != "1" || batches.is_empty());
            for batch in batches {
                let classes = ["settled", "below", "equal", "changed"];
                let targets: i128 = classes
                    .iter()
                    .map(|c| int(batch, &format!("{c}_targets")))
                    .sum();
                assert_eq!(targets, int(batch, "targets"));
                assert_eq!(int(batch, "settled_changed"), 0);
                assert_eq!(int(batch, "below_changed"), 0);
            }
        }
    }

    /// `--symbolic-census` is the `sig` arm's, under its feature, and not beside a row buffer.
    #[test]
    fn symbolic_census_flag_is_parsed() {
        assert!(!args(&[]).unwrap().symbolic_census);
        assert!(args(&["--symbolic-census"]).is_err());
        assert!(args(&["--engine", "sig", "--symbolic-census", "--row-reuse"]).is_err());
        let on = cfg!(feature = "research-symbolic-census");
        for workers in ["1", "4"] {
            let parsed = args(&["--engine", "sig", "--symbolic-census", "--workers", workers]);
            assert_eq!(parsed.is_ok_and(|a| a.symbolic_census), on);
        }
    }

    /// `--symbolic-census` keeps an uncounted attempt's digest, at one worker and at four, and
    /// counts a batch for each of the engine's with one search for every column, the same at
    /// both worker counts.
    #[cfg(feature = "research-symbolic-census")]
    #[test]
    fn symbolic_census_keeps_the_digest_and_counts_every_column() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&["--engine", "sig", "--stages"]).unwrap()).unwrap();
        assert!(field_of(&plain, "symbolic_census").is_none());
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
        let mut censuses = Vec::new();
        for workers in ["1", "4"] {
            let argv = [
                "--engine",
                "sig",
                "--stages",
                "--symbolic-census",
                "--workers",
                workers,
            ];
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "basis_sha256"),
                field_of(&plain, "basis_sha256")
            );
            let census = field_of(&out, "symbolic_census")
                .expect("symbolic_census")
                .clone();
            let Some(Json::Array(batches)) = census.get("batches") else {
                panic!("batches");
            };
            let counters = field_of(&out, "counters").expect("counters");
            assert_eq!(batches.len() as i128, int(counters, "batches"));
            for batch in batches {
                let Some(Json::Array(rounds)) = batch.get("rounds") else {
                    panic!("rounds");
                };
                let searches: i128 = rounds
                    .iter()
                    .map(|round| match round {
                        Json::Array(fields) => fields[0].as_int().expect("searches"),
                        _ => panic!("a round"),
                    })
                    .sum();
                assert_eq!(searches, int(batch, "columns"));
            }
            censuses.push(census);
        }
        assert_eq!(censuses[0], censuses[1]);
    }

    /// Both `--band-census` passes keep an uncounted attempt's digest, and their counts sum to its products.
    #[cfg(feature = "research-band-census")]
    #[test]
    fn band_census_keeps_the_digest_and_sums_to_the_products() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&["--engine", "sig", "--stages"]).unwrap()).unwrap();
        let basis = |out: &[(&'static str, Json)]| field_of(out, "basis_sha256").unwrap().to_json();
        assert!(field_of(&plain, "band_census").is_none());
        for pass in ["serial", "block-first"] {
            let argv = ["--engine", "sig", "--stages", "--band-census", pass];
            let out = solve(&record, &args(&argv).unwrap()).unwrap();
            assert_eq!(basis(&out), basis(&plain));
            let census = field_of(&out, "band_census").expect("band_census");
            let counters = field_of(&out, "counters").expect("counters");
            let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
            let mut products = 0;
            for phase in ["block_pass", "finish"] {
                for source in ["block", "target"] {
                    for arm in ["sparse", "dense", "field"] {
                        products += int(census, &format!("{phase}_{source}_{arm}_products"));
                    }
                }
            }
            assert_eq!(products, int(counters, "coefficient_products"));
        }
    }

    /// Under `--lane-census runs` the run buckets hold every sparse-arm product.
    #[cfg(feature = "research-lane-census")]
    #[test]
    fn lane_census_runs_sum_to_the_sparse_arm() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let argv = ["--engine", "sig", "--stages", "--lane-census", "runs"];
        let out = solve(&record, &args(&argv).unwrap()).unwrap();
        let census = field_of(&out, "lane_census").expect("lane_census");
        let int = |k: &str| census.get(k).and_then(Json::as_int).expect("an integer");
        let buckets: i128 = [1, 2, 3, 4, 8, 16, 32, 64]
            .iter()
            .map(|from| int(&format!("sparse_run_products_from_{from}")))
            .sum();
        assert_eq!(buckets, int("sparse_products"));
    }

    /// Two `--lane-census runs` attempts report the same counts, and the digest of an uncounted one.
    #[cfg(feature = "research-lane-census")]
    #[test]
    fn lane_census_runs_are_deterministic_and_keep_the_digest() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let counted = ["--engine", "sig", "--stages", "--lane-census", "runs"];
        let counts = |out: &[(&'static str, Json)]| -> String {
            let census = field_of(out, "lane_census").expect("lane_census").to_json();
            census
                .split(',')
                .filter(|field| !field.contains("_ticks"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let first = solve(&record, &args(&counted).unwrap()).unwrap();
        let second = solve(&record, &args(&counted).unwrap()).unwrap();
        let plain = solve(&record, &args(&["--engine", "sig", "--stages"]).unwrap()).unwrap();
        assert!(counts(&first).contains("field_run_products_from_8"));
        assert_eq!(counts(&first), counts(&second));
        assert!(field_of(&plain, "lane_census").is_none());
        let basis = |out: &[(&'static str, Json)]| field_of(out, "basis_sha256").unwrap().to_json();
        let products = |out: &[(&'static str, Json)]| {
            let counters = field_of(out, "counters").expect("counters");
            counters.get("coefficient_products").and_then(Json::as_int)
        };
        assert_eq!(basis(&first), basis(&plain));
        assert_eq!(products(&first), products(&plain));
    }

    /// A `sig` attempt under `--lane-census` reports counts that sum to the engine's own.
    #[cfg(feature = "research-lane-census")]
    #[test]
    fn lane_census_counts_sum_to_the_engines() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let argv = ["--engine", "sig", "--stages", "--lane-census", "batches"];
        let out = solve(&record, &args(&argv).unwrap()).unwrap();
        let int = |j: &Json, k: &str| j.get(k).and_then(Json::as_int).expect("an integer");
        let (census, counters) = (
            field_of(&out, "lane_census").expect("lane_census"),
            field_of(&out, "counters").expect("counters"),
        );
        assert!(int(census, "call_ticks") > 0);
        assert_eq!(
            int(census, "lane_batches") + int(census, "field_batches"),
            int(counters, "batches")
        );
        assert_eq!(
            int(census, "lane_products") + int(census, "field_products"),
            int(counters, "coefficient_products")
        );
    }

    fn record_at(p: &str) -> Record {
        find_record(&CATALOG.replace("2147483647", p), "x@p31").unwrap()
    }

    fn field_of<'a>(out: &'a [(&'static str, Json)], key: &str) -> Option<&'a Json> {
        out.iter().find(|(k, _)| *k == key).map(|(_, v)| v)
    }

    /// M35's characteristic ladder: GF(2) and GF(32003) records solve, not refuse.
    #[test]
    fn small_characteristics_are_instantiated() {
        for p in ["2", "32003"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1123: `--lane16` and `--lane-min-entries` reach F4's options, which Adaptive passes on, and
    /// the forced signature engine's; neither changes the basis.
    #[test]
    fn small_prime_lane_and_threshold_are_set_and_keep_the_basis() {
        let a = args(&[
            "--engine",
            "adaptive",
            "--lane16",
            "--lane-min-entries",
            "40",
        ])
        .unwrap();
        assert!(options(&a).lanes.small_prime_lane);
        assert_eq!(options(&a).lanes.min_entries, 40);
        assert!(!options(&args(&[]).unwrap()).lanes.small_prime_lane);
        assert!(args(&["--lane-min-entries", "many"]).is_err());
        #[cfg(feature = "research-sigf4")]
        {
            let s = sig_options(&a, Duration::from_secs(9));
            assert!(s.small_prime_lane);
            assert_eq!(s.lane_min_entries, 40);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_eq!(
            digest(&["--engine", "adaptive", "--lane16"]),
            digest(&["--engine", "adaptive"])
        );
    }

    /// #1806: `--pairs-team` reaches both arms' options and is off without it.
    #[test]
    fn pairs_team_reaches_both_arms() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let on = args(&["--engine", "adaptive", "--pairs-team"]).unwrap();
        assert!(!options(&default).signature.pairs_team);
        assert!(options(&on).signature.pairs_team);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(!sig_options(&default, Duration::from_secs(9)).pairs_team);
            assert!(sig_options(&on, Duration::from_secs(9)).pairs_team);
        }
    }

    /// #1655: `--interreduction-team` and `--no-interreduction-team` parse to the switch, reach
    /// the adaptive route and the `sig` arm, and default to the library's (on).
    #[test]
    fn interreduction_team_reaches_both_arms() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-interreduction-team"]).unwrap();
        let on = args(&["--engine", "adaptive", "--interreduction-team"]).unwrap();
        assert!(options(&default).signature.interreduction_team);
        assert!(!options(&off).signature.interreduction_team);
        assert!(options(&on).signature.interreduction_team);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&default, Duration::from_secs(9)).interreduction_team);
            assert!(!sig_options(&off, Duration::from_secs(9)).interreduction_team);
        }
    }

    /// #1840: `--interreduction-lane` reaches the adaptive route as well as the `sig` arm, is off
    /// without it, and keeps the basis at GF(31).
    #[test]
    fn interreduction_lane_reaches_both_arms_and_keeps_the_basis() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let on = args(&["--engine", "adaptive", "--interreduction-lane"]).unwrap();
        assert!(!options(&default).signature.interreduction_lane);
        assert!(options(&on).signature.interreduction_lane);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(!sig_options(&default, Duration::from_secs(9)).interreduction_lane);
            assert!(sig_options(&on, Duration::from_secs(9)).interreduction_lane);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        assert_eq!(
            digest(&["--engine", "adaptive", "--interreduction-lane"]),
            digest(&["--engine", "adaptive"])
        );
    }

    /// #1607, #1610: `--band`, `--no-band` and `--band-min-sparse` parse to the switch, reach the
    /// adaptive route and the `sig` arm, default to the library's (on), and keep the digest.
    #[test]
    fn band_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-band"]).unwrap();
        let on = args(&["--engine", "adaptive", "--band", "--band-min-sparse", "0"]).unwrap();
        assert_eq!(
            (default.band, off.band, on.band),
            (None, Some(false), Some(true))
        );
        assert_eq!((off.band_min_sparse, on.band_min_sparse), (None, Some(0)));
        assert!(options(&default).signature.band);
        assert!(!options(&off).signature.band);
        assert!(options(&on).signature.band);
        assert!(args(&["--band-min-sparse", "half"]).is_err());
        #[cfg(feature = "research-sigf4")]
        {
            let s = sig_options(&on, Duration::from_secs(9));
            assert!(s.band && s.band_min_sparse_percent == 0);
            let s = sig_options(&off, Duration::from_secs(9));
            assert!(!s.band && s.band_min_sparse_percent == 50);
            let s = sig_options(&default, Duration::from_secs(9));
            assert!(s.band && s.band_min_sparse_percent == 50);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        // #1639: the adaptive arm says how many rows the band swept, as `sig` does.
        let out = solve(&record, &args(&["--engine", "adaptive"]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "band_rows").unwrap().to_json(), "0");
        let default = digest(&["--engine", "adaptive"]);
        assert_eq!(digest(&["--engine", "adaptive", "--band"]), default);
        assert_eq!(digest(&["--engine", "adaptive", "--no-band"]), default);
    }

    /// #1649: `--keep-cascade` and `--no-keep-cascade` parse to the switch, reach the adaptive
    /// route and the `sig` arm, default to the library's (on), and keep the digest at 4 workers.
    #[test]
    fn keep_cascade_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-keep-cascade"]).unwrap();
        let on = args(&["--engine", "adaptive", "--keep-cascade"]).unwrap();
        assert_eq!(
            (default.keep_cascade, off.keep_cascade, on.keep_cascade),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.keep_cascade);
        assert!(!options(&off).signature.keep_cascade);
        assert!(options(&on).signature.keep_cascade);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, Duration::from_secs(9)).keep_cascade);
            assert!(!sig_options(&off, Duration::from_secs(9)).keep_cascade);
            assert!(sig_options(&default, Duration::from_secs(9)).keep_cascade);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let team = ["--engine", "adaptive", "--workers", "4"];
        let default = digest(&team);
        assert_eq!(digest(&[&team[..], &["--keep-cascade"]].concat()), default);
        assert_eq!(
            digest(&[&team[..], &["--keep-cascade", "--band-cascade"]].concat()),
            default
        );
        assert_eq!(
            digest(&[&team[..], &["--no-keep-cascade"]].concat()),
            default
        );
    }

    /// #1641: `--band-cascade` and `--no-band-cascade` parse to the switch, reach the adaptive
    /// route and the `sig` arm, default to the library's (on), and keep the digest at 4 workers.
    #[test]
    fn band_cascade_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-band-cascade"]).unwrap();
        let on = args(&["--engine", "adaptive", "--band-cascade"]).unwrap();
        assert_eq!(
            (default.band_cascade, off.band_cascade, on.band_cascade),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.band_cascade);
        assert!(!options(&off).signature.band_cascade);
        assert!(options(&on).signature.band_cascade);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&on, Duration::from_secs(9)).band_cascade);
            assert!(!sig_options(&off, Duration::from_secs(9)).band_cascade);
            assert!(sig_options(&default, Duration::from_secs(9)).band_cascade);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let team = ["--engine", "adaptive", "--workers", "4"];
        let default = digest(&team);
        assert_eq!(digest(&[&team[..], &["--band-cascade"]].concat()), default);
        assert_eq!(
            digest(&[&team[..], &["--no-band-cascade"]].concat()),
            default
        );
    }

    /// #1652: `--parallel-symbolic` and `--no-parallel-symbolic` parse to the switch, reach the
    /// adaptive route and the `sig` arm, default to the library's (on), and keep the digest at
    /// one and at four workers.
    #[test]
    fn parallel_symbolic_reaches_both_arms_and_keeps_the_digest() {
        let default = args(&["--engine", "adaptive"]).unwrap();
        let off = args(&["--engine", "adaptive", "--no-parallel-symbolic"]).unwrap();
        let on = args(&["--engine", "adaptive", "--parallel-symbolic"]).unwrap();
        assert_eq!(
            (
                default.parallel_symbolic,
                off.parallel_symbolic,
                on.parallel_symbolic
            ),
            (None, Some(false), Some(true))
        );
        assert!(options(&default).signature.parallel_symbolic);
        assert!(!options(&off).signature.parallel_symbolic);
        assert!(options(&on).signature.parallel_symbolic);
        #[cfg(feature = "research-sigf4")]
        {
            assert!(sig_options(&default, Duration::from_secs(9)).parallel_symbolic);
            assert!(sig_options(&on, Duration::from_secs(9)).parallel_symbolic);
            assert!(!sig_options(&off, Duration::from_secs(9)).parallel_symbolic);
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let default = digest(&["--engine", "adaptive", "--no-parallel-symbolic"]);
        for workers in ["1", "4"] {
            let team = ["--engine", "adaptive", "--workers", workers];
            assert_eq!(digest(&team), default, "{workers} workers");
            let on = [&team[..], &["--parallel-symbolic"]].concat();
            assert_eq!(digest(&on), default, "{workers} workers");
        }
    }

    /// #1805: the three row-sized rule flags parse to their switches, are off without them, and
    /// keep the digest at one and at four workers.
    #[test]
    fn the_row_sized_rule_flags_reach_the_dispatcher_and_keep_the_digest() {
        let rules = [
            "--team-by-work",
            "4096",
            "--narrow-by-terms",
            "--sparse-high-degree",
            "--resident-live-share",
        ];
        // Without a flag the library's defaults stand; `--variable-count-rules` clears them.
        let library = F4Options::default().signature;
        let default = options(&args(&["--engine", "adaptive"]).unwrap()).signature;
        assert_eq!(default.team_by_work, None);
        assert_eq!(
            (
                default.narrow_by_terms,
                default.sparse_high_degree,
                default.resident_live_share
            ),
            (
                library.narrow_by_terms,
                library.sparse_high_degree,
                library.resident_live_share
            )
        );
        let cleared =
            options(&args(&["--engine", "adaptive", "--variable-count-rules"]).unwrap()).signature;
        assert!(
            !(cleared.narrow_by_terms || cleared.sparse_high_degree || cleared.resident_live_share)
        );
        let on = options(&args(&[&["--engine", "adaptive"], &rules[..]].concat()).unwrap());
        let on = on.signature;
        assert_eq!(on.team_by_work, Some(4096));
        assert!(on.narrow_by_terms && on.sparse_high_degree && on.resident_live_share);
        #[cfg(feature = "research-sigf4")]
        {
            let on = args(&["--engine", "sig", "--resident-live-share"]).unwrap();
            assert!(
                sig_options(&on, Duration::from_secs(9))
                    .tuning
                    .resident_live_share
            );
        }
        let record = find_record(CATALOG, "x@p31").unwrap();
        let digest = |extra: &[&str]| {
            let out = solve(&record, &args(extra).unwrap()).unwrap();
            field_of(&out, "basis_sha256").unwrap().to_json()
        };
        let off = digest(&["--engine", "adaptive"]);
        for workers in ["1", "4"] {
            let team = [
                "--engine",
                "adaptive",
                "--workers",
                workers,
                "--memory-ceiling",
                "1G",
            ];
            assert_eq!(digest(&[&team[..], &rules[..]].concat()), off, "{workers}");
        }
    }

    /// #1321: the probabilistic engine returns the exact route's digest, states a bound within the
    /// plan's target, and records its seed; a fixed seed is reported as fixed.
    #[test]
    fn the_probabilistic_engine_states_its_bound_and_keeps_the_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "f4"]);
        let entropy = reply(&["--engine", "mc"]);
        let fixed = reply(&["--engine", "mc", "--seed", "7"]);
        for out in [&entropy, &fixed] {
            assert_eq!(text(out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(out, "failure_bound").parse().unwrap();
            assert!(bound > 0.0 && bound <= 0.5_f64.powi(32));
            assert_eq!(text(out, "route"), "MonteCarlo");
        }
        assert_eq!(text(&entropy, "seed_source"), "Entropy");
        assert_eq!(
            (text(&fixed, "seed"), text(&fixed, "seed_source")),
            ("7".to_string(), "Fixed".to_string())
        );
        assert!(field_of(&exact, "failure_bound").is_none());
        // #1334: the screening counts say whether the route screened at all.
        let screening = field_of(&fixed, "screening").expect("screening");
        for key in [
            "blocks",
            "discarded_blocks",
            "rows_ruled_zero",
            "strongest_test",
            "products",
        ] {
            assert!(screening.get(key).and_then(Json::as_int).is_some(), "{key}");
        }
        assert!(field_of(&exact, "screening").is_none());
        assert!(args(&["--seed", "x"]).is_err());
    }

    /// #1184: the signature Monte Carlo engine returns the exact route's digest, states its bound
    /// and seed, and reports what the sketch did under its flags. #1496: above one worker it is
    /// refused.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn the_signature_monte_carlo_engine_states_its_bound_and_keeps_the_basis() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "sig"]);
        let flags = ["--sketches", "3", "--sketch-min-reuse", "0"];
        let fixed = reply(&[&["--engine", "sig-mc", "--seed", "7"], &flags[..]].concat());
        let team = reply(&["--engine", "sig-mc"]);
        let refused = reply(&["--engine", "sig-mc", "--workers", "4"]);
        assert_eq!(text(&refused, "status"), "refused");
        assert!(text(&refused, "error").contains("one worker"));
        for out in [&fixed, &team] {
            assert_eq!(text(out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(out, "failure_bound").parse().unwrap();
            assert!(bound > 0.0 && bound <= 0.5_f64.powi(40));
            assert_eq!(text(out, "route"), "SignatureMonteCarlo");
            let sketch = field_of(out, "sketch").expect("sketch");
            for key in [
                "batches",
                "tests",
                "rows_ruled_zero",
                "failures",
                "products",
            ] {
                assert!(sketch.get(key).and_then(Json::as_int).is_some(), "{key}");
            }
        }
        assert_eq!(
            (text(&fixed, "seed"), text(&fixed, "seed_source")),
            ("7".to_string(), "Fixed".to_string())
        );
        assert_eq!(text(&team, "seed_source"), "Entropy");
        let tests = |out: &[(&'static str, Json)]| {
            field_of(out, "sketch")
                .unwrap()
                .get("tests")
                .and_then(Json::as_int)
        };
        assert!(tests(&fixed) > Some(0), "an ungated sketch tests rows");
        assert!(field_of(&exact, "sketch").is_none());
        assert!(args(&["--sketches", "x"]).is_err());
    }

    /// #1324: the handover engine returns the exact route's digest under a stated bound, at a
    /// fixed boundary and at the lead-fall boundary, and reports the prefix it handed over.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn the_handover_engine_keeps_the_basis_and_reports_its_prefix() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let reply = |extra: &[&str]| solve(&record, &args(extra).unwrap()).unwrap();
        let text = |out: &[(&'static str, Json)], key: &str| {
            field_of(out, key).unwrap().as_str().unwrap().to_string()
        };
        let exact = reply(&["--engine", "f4"]);
        for extra in [&["--carry", "continue@2"][..], &[]] {
            let out = reply(&[&["--engine", "handover", "--seed", "3"], extra].concat());
            assert_eq!(text(&out, "basis_sha256"), text(&exact, "basis_sha256"));
            let bound: f64 = text(&out, "failure_bound").parse().unwrap();
            assert!(bound <= 0.5_f64.powi(32));
            assert_eq!(text(&out, "route"), "Handover");
            assert!(field_of(&out, "handover").is_some());
        }
    }

    /// #1294: the reply carries the peak read when the call returns, before the digest is built,
    /// on every platform that reports one, and `null` (not an absent field) elsewhere.
    #[test]
    fn the_peak_at_the_end_of_the_call_is_reported() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&[]).unwrap()).unwrap();
        let peak = field_of(&out, "call_peak_rss_bytes").expect("the field is always present");
        assert_eq!(
            matches!(peak, Json::Null),
            peak_resident_bytes().is_none(),
            "{}",
            peak.to_json()
        );
    }

    /// #1080: `--hilbert` sets the selection on every conventional arm, refuses an unknown mode, and
    /// an active mode reports the count route's outcome without `--stages`.
    #[test]
    fn hilbert_selection_is_selectable_and_reported() {
        assert_eq!(
            options(&args(&[]).unwrap()).pairs.hilbert,
            HilbertSelection::Off
        );
        for engine in ["f4", "adaptive"] {
            let a = args(&["--engine", engine, "--hilbert", "certified-zeros+2"]).unwrap();
            assert_eq!(
                options(&a).pairs.hilbert,
                HilbertSelection::CertifiedZeros { slack: 2 }
            );
        }
        assert!(args(&["--hilbert", "certified-zeros+x"]).is_err());
        assert!(args(&["--hilbert", "sometimes"]).is_err());
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&[]).unwrap()).unwrap();
        assert!(field_of(&plain, "hilbert").is_none());
        let counted = solve(&record, &args(&["--hilbert", "certified-zeros+0"]).unwrap()).unwrap();
        let hilbert = field_of(&counted, "hilbert").expect("hilbert").to_json();
        assert!(hilbert.contains("\"count_route\""), "{hilbert}");
        assert!(hilbert.contains("\"pairs_certified_zero\""), "{hilbert}");
    }

    /// #1076: `--carry` parses both modes and both boundaries, refuses a malformed spec, and
    /// reaches `SigF4Options`.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn carry_is_parsed_and_set_on_the_signature_arm() {
        use zeebra::grobner::sigf4::carry::{Boundary, Carry, CarryMode};
        let wall = Duration::from_secs(9);
        let a = args(&["--engine", "sig", "--carry", "continue@4"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry,
            Some(Carry {
                boundary: Boundary::Degree(4),
                mode: CarryMode::Continue
            })
        );
        let a = args(&["--engine", "sig", "--carry", "continue@fall"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry.unwrap().boundary,
            Boundary::LeadFall
        );
        let a = args(&["--engine", "sig", "--carry", "restart@7"]).unwrap();
        assert_eq!(
            sig_options(&a, wall).research.carry.unwrap().mode,
            CarryMode::Restart
        );
        assert_eq!(
            sig_options(&args(&["--engine", "sig"]).unwrap(), wall)
                .research
                .carry,
            None
        );
        for bad in ["continue", "carry@3", "restart@x"] {
            assert!(args(&["--carry", bad]).is_err(), "{bad}");
        }
    }

    /// #1076: `--research-envelope` lifts only the signature engine's size limits; without it the
    /// `sig` arm keeps the shipping limits.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn research_envelope_lifts_only_the_signature_limits() {
        let wall = Duration::from_secs(9);
        let shipping = sig_options(&args(&["--engine", "sig"]).unwrap(), wall);
        let default = zeebra::grobner::sigf4::SigF4Options::default();
        assert_eq!(shipping.max_matrix_rows, default.max_matrix_rows);
        assert_eq!(shipping.max_live_bytes, default.max_live_bytes);
        let a = args(&["--engine", "sig", "--research-envelope"]).unwrap();
        let lifted = sig_options(&a, wall);
        assert_eq!(lifted.max_matrix_rows, RESEARCH_MATRIX_SIDE);
        assert_eq!(lifted.max_matrix_columns, RESEARCH_MATRIX_SIDE);
        assert_eq!(lifted.max_live_bytes, Some(RESEARCH_LIVE_BYTES));
        assert_eq!(lifted.max_wall_time, Some(wall));
        assert_eq!(
            options(&a).limits.max_live_bytes,
            zeebra::grobner::F4Options::conventional()
                .limits
                .max_live_bytes
        );
    }

    /// #1442: explicit limits reach the forced signature arm, with and without the envelope, whose
    /// figures stand only where no flag replaces them.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn explicit_limits_reach_the_signature_arm() {
        let wall = Duration::from_secs(9);
        let limits = |flags: &[&str]| {
            let o = sig_options(
                &args(&[&["--engine", "sig"], flags].concat()).unwrap(),
                wall,
            );
            (o.max_matrix_rows, o.max_matrix_columns, o.max_live_bytes)
        };
        let default = zeebra::grobner::sigf4::SigF4Options::default();
        let side = ["--matrix-side", "50000000"];
        let live = ["--live-budget-mb", "200000"];
        assert_eq!(
            limits(&side),
            (50_000_000, 50_000_000, default.max_live_bytes)
        );
        let both = [&side[..], &live[..]].concat();
        let expected = (50_000_000, 50_000_000, Some(200_000_000_000));
        assert_eq!(limits(&both), expected);
        assert_eq!(
            limits(&[&["--research-envelope"], &both[..]].concat()),
            expected
        );
    }

    /// #1186: `--live-budget-mb` sets the byte budget on every arm and lifts F4's entry cap, so the
    /// bytes bind at every field width, `--matrix-side` sets F4's row and column limits, and without
    /// either flag every limit keeps the library default.
    #[test]
    fn limit_flags_set_the_live_budget_and_the_matrix_side() {
        let default = F4Options::conventional();
        let shipping = options(&args(&["--engine", "adaptive"]).unwrap());
        assert_eq!(
            shipping.limits.max_live_bytes,
            default.limits.max_live_bytes
        );
        assert_eq!(
            shipping.limits.max_live_nonzeros,
            default.limits.max_live_nonzeros
        );
        let a = args(&["--engine", "adaptive", "--live-budget-mb", "3000"]).unwrap();
        let lifted = options(&a);
        assert_eq!(lifted.limits.max_live_bytes, 3_000_000_000);
        assert_eq!(
            lifted.live_entry_allowance::<Zp18446744073709551557>(),
            3_000_000_000 / 16
        );
        assert_eq!(lifted.live_entry_allowance::<Bn254Fr>(), 3_000_000_000 / 40);
        #[cfg(feature = "research-sigf4")]
        assert_eq!(
            sig_options(&a, Duration::from_secs(9)).max_live_bytes,
            Some(3_000_000_000)
        );
        assert!(args(&["--live-budget-mb", "x"]).is_err());
        assert_eq!(
            shipping.limits.max_matrix_rows,
            default.limits.max_matrix_rows
        );
        let side = options(&args(&["--matrix-side", "700000"]).unwrap());
        assert_eq!(
            (side.limits.max_matrix_rows, side.limits.max_matrix_columns),
            (700_000, 700_000)
        );
        assert_eq!(side.limits.max_live_bytes, default.limits.max_live_bytes);
    }

    /// #1730: `--memory-ceiling` derives every arm's limits from one size, a more specific flag
    /// replaces its own figure, and a malformed size is refused.
    #[test]
    fn memory_ceiling_derives_the_limits_of_every_arm() {
        let policy = zeebra::grobner::ResourcePolicy::from_memory_ceiling(32 << 30);
        let a = args(&["--engine", "adaptive", "--memory-ceiling", "32G"]).unwrap();
        let derived = options(&a);
        assert_eq!(derived.limits.memory_ceiling, Some(32 << 30));
        assert_eq!(derived.limits.max_live_bytes, policy.live_bytes());
        assert_eq!(derived.limits.max_live_nonzeros, policy.live_entries());
        assert_eq!(derived.limits.max_matrix_rows, policy.matrix_rows());
        assert_eq!(derived.limits.max_matrix_columns, policy.matrix_columns());
        assert_eq!(
            fglm_options(&a),
            FglmOptions::default().with_memory_ceiling(32 << 30)
        );
        #[cfg(feature = "research-sigf4")]
        {
            let sig = sig_options(&a, Duration::from_secs(9));
            assert_eq!(sig.memory_ceiling, Some(32 << 30));
            assert_eq!(sig.max_matrix_rows, policy.signature_matrix_rows());
            assert_eq!(sig.max_live_bytes, Some(policy.live_bytes()));
        }
        let a = args(&["--memory-ceiling", "32G", "--matrix-side", "700000"]).unwrap();
        let side = options(&a);
        assert_eq!(side.limits.max_matrix_rows, 700_000);
        assert_eq!(side.limits.max_live_bytes, policy.live_bytes());
        assert_eq!(options(&args(&[]).unwrap()).limits.memory_ceiling, None);
        assert!(args(&["--memory-ceiling", "32GB"]).is_err());
    }

    /// #1442, #1452: the conversion flags set FGLM's limits for `--task lex` and `point`, lifting the
    /// entry caps so the bytes bind; without them each limit keeps the library default.
    #[test]
    fn conversion_flags_set_the_fglm_limits() {
        assert_eq!(fglm_options(&args(&[]).unwrap()), FglmOptions::default());
        let a = args(&[
            "--conversion-dimension",
            "40000",
            "--conversion-mb",
            "64000",
        ])
        .unwrap();
        let set = fglm_options(&a);
        assert_eq!(set.max_quotient_dimension, 40_000);
        assert_eq!(set.max_operator_bytes, 64_000_000_000);
        assert_eq!(set.max_span_bytes, 64_000_000_000);
        assert_eq!(set.max_operator_entries, usize::MAX);
        assert_eq!(set.max_span_entries, usize::MAX);
        // The border batch's closure is bounded by the same bytes, at 16 bytes an entry, and
        // not by the default's entry, row and column counts (Katsura-13 stops on those).
        assert_eq!(set.border_batch.max_nonzeros, 4_000_000_000);
        assert_eq!(set.border_batch.max_reducer_rows, usize::MAX);
        assert_eq!(set.border_batch.max_columns, usize::MAX);
        assert_eq!(
            set.border_batch.size,
            FglmOptions::default().border_batch.size
        );
        assert!(args(&["--conversion-mb", "x"]).is_err());
        // #1778: `--border-ceiling` is opt-in and replaces the border batch's limits with the
        // derived ones; the stated ceiling alone leaves them as they are.
        let policy = zeebra::grobner::ResourcePolicy::from_memory_ceiling(64 << 30);
        let bounded = fglm_options(&args(&["--border-ceiling", "64G"]).unwrap());
        assert_eq!(
            bounded.border_batch,
            policy.border_batch(FglmOptions::default().border_batch)
        );
        let kept = fglm_options(&args(&["--memory-ceiling", "64G"]).unwrap());
        assert_eq!(kept.border_batch, FglmOptions::default().border_batch);
        assert!(args(&["--border-ceiling", "64GB"]).is_err());
        // A limit that binds is a typed stop, and a raised one leaves the basis alone.
        let record = record_at("2147483647");
        let run = |flags: &[&str]| {
            let out = solve(
                &record,
                &args(&[&["--task", "lex"], flags].concat()).unwrap(),
            )
            .unwrap();
            let get = |k| field_of(&out, k).unwrap().to_json();
            (get("status"), get("error"), get("basis_sha256"))
        };
        let stopped = run(&["--conversion-mb", "0"]);
        assert_eq!(stopped.0, "\"stopped\"");
        assert!(stopped.1.contains("Exceeded"), "{}", stopped.1);
        let plain = run(&[]);
        assert_eq!(plain.0, "\"complete\"");
        assert_eq!(
            run(&[
                "--conversion-dimension",
                "40000",
                "--conversion-mb",
                "64000"
            ]),
            plain
        );
    }

    /// #1233: `--conversion` and `--dense-operator-rule` set the conversion strategy and the
    /// dense-operator rule, and without them the library default stands.
    #[test]
    fn conversion_route_flags_set_the_strategy_and_the_rule() {
        for (flag, strategy) in [
            ("classical", ConversionStrategy::Classical),
            ("adaptive", ConversionStrategy::Adaptive),
            ("wiedemann", ConversionStrategy::Wiedemann),
        ] {
            let set = fglm_options(&args(&["--task", "lex", "--conversion", flag]).unwrap());
            assert_eq!(set.conversion_strategy, strategy);
            assert_eq!(set.dense_operator_rule, DenseOperatorRule::QuarterDense);
        }
        let set = fglm_options(&args(&["--dense-operator-rule", "operations"]).unwrap());
        assert_eq!(set.dense_operator_rule, DenseOperatorRule::OperationCount);
        assert_eq!(
            set.with_dense_operator_rule(DenseOperatorRule::QuarterDense),
            FglmOptions::default()
        );
        let quarter = fglm_options(&args(&["--dense-operator-rule", "quarter"]).unwrap());
        assert_eq!(quarter, FglmOptions::default());
        assert!(args(&["--conversion", "fast"]).is_err());
        assert!(args(&["--dense-operator-rule", "half"]).is_err());
    }

    /// #1200: BabyBear and KoalaBear records solve, not refuse.
    #[test]
    fn thirty_one_bit_ao_primes_are_instantiated() {
        for p in ["2013265921", "2130706433"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1442: a 26-variable record over GF(31), dense planted MQ's n = 26 rung, solves, not
    /// refuses.
    #[test]
    fn twenty_six_variables_over_gf31_are_instantiated() {
        let variables: Vec<String> = (1..=26).map(|i| format!("x{i}")).collect();
        let equations = (0..26)
            .map(|i| {
                let mut exponents = vec![0; 26];
                exponents[i] = 1;
                vec![("1".to_string(), exponents)]
            })
            .collect();
        let record = Record {
            id: "unit-26@p31".into(),
            digest: String::new(),
            characteristic: "31".into(),
            variables,
            equations,
        };
        let out = solve(&record, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
    }

    /// #1080: the wide-corpus dense MQ primes, Goldilocks and 2^64 - 353, solve, not refuse.
    #[test]
    fn wide_corpus_primes_are_instantiated() {
        for p in ["18446744069414584321", "18446744073709551263"] {
            let out = solve(&record_at(p), &args(&[]).unwrap()).unwrap();
            assert_eq!(
                field_of(&out, "status").unwrap().to_json(),
                "\"complete\"",
                "p = {p}"
            );
        }
    }

    /// #1185: `--reference-pairs` keeps the `sig` arm's basis and every per-criterion rejection count.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn reference_pairs_keep_the_basis_and_the_rejection_counts() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let run = |extra: &[&str]| {
            let mut argv = vec!["--engine", "sig", "--stages"];
            argv.extend_from_slice(extra);
            let a = args(&argv).unwrap();
            assert_eq!(a.reference_pairs, !extra.is_empty());
            let out = solve(&record, &a).unwrap();
            let counters = field_of(&out, "counters").expect("counters");
            let rejected: Vec<String> = [
                "pairs_singular",
                "rejected_product",
                "rejected_koszul",
                "rejected_zero_row",
                "rejected_rewrite",
                "rejected_duplicate",
            ]
            .iter()
            .map(|k| counters.get(k).expect(k).to_json())
            .collect();
            (field_of(&out, "basis_sha256").unwrap().to_json(), rejected)
        };
        assert_eq!(run(&["--reference-pairs"]), run(&[]));
    }

    /// #1123: GF(31) and GF(7681) records are instantiated, and Adaptive with `--lane16` returns
    /// the same basis there as without it.
    #[test]
    fn small_lane_primes_are_instantiated_and_the_lane_keeps_the_basis() {
        for p in ["31", "7681"] {
            let record = record_at(p);
            let digest = |extra: &[&str]| {
                let out = solve(&record, &args(extra).unwrap()).unwrap();
                assert_eq!(
                    field_of(&out, "status").unwrap().to_json(),
                    "\"complete\"",
                    "p = {p}"
                );
                field_of(&out, "basis_sha256").unwrap().to_json()
            };
            assert_eq!(
                digest(&["--engine", "adaptive", "--lane16"]),
                digest(&["--engine", "adaptive"]),
                "p = {p}"
            );
        }
    }

    /// `--stages` attaches the F4 stage clocks and always-on counters; without it neither appears.
    #[test]
    fn stages_are_reported_only_when_requested() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let plain = solve(&record, &args(&[]).unwrap()).unwrap();
        assert!(field_of(&plain, "stages").is_none());
        assert!(field_of(&plain, "counters").is_none());
        let staged = solve(&record, &args(&["--stages"]).unwrap()).unwrap();
        let stages = field_of(&staged, "stages").expect("stages");
        assert!(stages.get("forward_ns").is_some());
        assert!(stages.get("interreduction_ns").is_some());
        let counters = field_of(&staged, "counters").expect("counters");
        assert!(counters.get("zero_rows").is_some());
    }

    /// #1183, #1273: BabyBear and KoalaBear records solve, and `--lane31`, the default and a forced
    /// lane give every engine the basis digest `--no-lane31` gives at all three 31-bit primes.
    #[test]
    fn lane31_keeps_the_digest_at_31_bit_primes() {
        assert_eq!(args(&[]).unwrap().lane31, None);
        assert_eq!(args(&["--no-lane31"]).unwrap().lane31, Some(false));
        assert_eq!(
            args(&["--lane-min-reuse", "0"]).unwrap().lane_min_reuse,
            Some(0)
        );
        let mut engines = vec!["f4"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["2147483647", "2013265921", "2130706433"] {
            for engine in &engines {
                let digest = |extra: &[&str]| {
                    let mut flags = vec!["--engine", engine];
                    flags.extend(extra);
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                let off = digest(&["--no-lane31"]);
                assert_eq!(digest(&["--lane31"]), off, "p = {p}, {engine}");
                assert_eq!(digest(&[]), off, "p = {p}, {engine}");
                let forced = digest(&["--lane31", "--lane-min-reuse", "0"]);
                assert_eq!(forced, off, "p = {p}, {engine}");
            }
        }
    }

    /// #1408: `--lane64`, the default and a forced lane give every engine the basis digest
    /// `--no-lane64` gives at Goldilocks and 2^64 - 59.
    #[test]
    fn lane64_keeps_the_digest_at_64_bit_primes() {
        assert_eq!(args(&[]).unwrap().lane64, None);
        assert_eq!(args(&["--lane64"]).unwrap().lane64, Some(true));
        assert_eq!(args(&["--no-lane64"]).unwrap().lane64, Some(false));
        let mut engines = vec!["adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("sig");
        }
        for p in ["18446744069414584321", "18446744073709551557"] {
            for engine in &engines {
                let digest = |extra: &[&str]| {
                    let mut flags = vec!["--engine", engine];
                    flags.extend(extra);
                    let out = solve(&record_at(p), &args(&flags).unwrap()).unwrap();
                    assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
                    field_of(&out, "basis_sha256").unwrap().to_json()
                };
                let off = digest(&["--no-lane64"]);
                assert_eq!(digest(&["--lane64"]), off, "p = {p}, {engine}");
                assert_eq!(digest(&[]), off, "p = {p}, {engine}");
                let forced = digest(&["--lane64", "--lane-min-reuse", "0"]);
                assert_eq!(forced, off, "p = {p}, {engine}");
            }
        }
    }

    /// Every engine on a small record returns the same reduced basis.
    #[test]
    fn engines_agree_on_a_small_record() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let mut engines = vec!["f4", "cap16", "adaptive"];
        if cfg!(feature = "research-sigf4") {
            engines.push("fallback");
        }
        let digests: Vec<String> = engines
            .iter()
            .map(|engine| {
                let a = Args {
                    catalog: String::new(),
                    id: record.id.clone(),
                    engine: engine.to_string(),
                    workers: 1,
                    require_pinned: false,
                    wall: Duration::from_secs(10),
                    stages: false,
                    lane31: None,
                    lane64: None,
                    lane_min_reuse: None,
                    no_column_scan: false,
                    no_lead_index: false,
                    syzygy_levels: false,
                    narrow_columns: false,
                    interreduction_lane: false,
                    interreduction_team: None,
                    pairs_team: false,
                    band: None,
                    band_cascade: None,
                    keep_cascade: None,
                    band_min_sparse: None,
                    parallel_symbolic: None,
                    reference_pairs: false,
                    lane16: false,
                    lane_min_entries: 0,
                    lane16_min_reuse: None,
                    hilbert: HilbertSelection::Off,
                    research_envelope: false,
                    live_budget: None,
                    matrix_side: None,
                    memory_ceiling: None,
                    conversion_dimension: None,
                    conversion_bytes: None,
                    wiedemann_workers: FglmOptions::default().wiedemann_workers,
                    dependence_workers: 1,
                    border_ceiling: None,
                    conversion: None,
                    dense_operator_rule: None,
                    carry: None,
                    task: Task::GrevlexBasis,
                    seed: None,
                    sketches: None,
                    sketch_min_reuse: None,
                    sketch_sample: None,

                    lane_census: None,
                    band_census: None,
                    cascade_census: None,
                    team_idle: false,
                    band_trace: None,
                    band_sampling: (1, 1, u64::MAX),
                    symbolic_census: false,
                    column_basis: false,
                    id_terms: None,
                    shared_coefficients: None,
                    packed_keys: false,
                    row_reuse: false,
                    adjacent_flat: false,
                    table_prefetch: "off".to_string(),
                    team_by_work: None,
                    narrow_by_terms: false,
                    sparse_high_degree: false,
                    resident_live_share: false,
                    variable_count_rules: false,
                };
                let out = solve(&record, &a).unwrap();
                let get = |k| out.iter().find(|(key, _)| *key == k).unwrap().1.to_json();
                assert_eq!(get("status"), "\"complete\"");
                get("basis_sha256")
            })
            .collect();
        assert!(digests.windows(2).all(|w| w[0] == w[1]));
    }

    /// #1189: BN254 and BLS12-381 records solve (the capability rows grobx cannot run), and the
    /// 256-bit digest equals `basis_digest` in `tools/m34_public_corpus.py`.
    #[test]
    fn pairing_scalar_fields_are_instantiated() {
        // python3 -c 'import sys; sys.path.insert(0,"tools"); import m34_public_corpus as m;
        //   r={"field":{"characteristic":BN254,"extension_degree":1,"defining_polynomial":[]},
        //      "variables":["x1","x2"],"order":"grevlex"};
        //   print(m.basis_digest(r,[{(2,0):3,(0,1):1},{(0,2):1,(0,0):2147483646}]))'
        let bn254 = record_at(zeebra::fields::BN254_FR_MODULUS_DECIMAL);
        let out = solve(&bn254, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
        assert_eq!(
            field_of(&out, "basis_sha256").unwrap().to_json(),
            "\"56e271e9bb60da0be7b72a80cb9157f073f59c62b274eb55733d387472348b19\""
        );
        let bls = record_at(zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL);
        let out = solve(&bls, &args(&[]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
    }

    /// #1189: a coefficient wider than 64 bits is read exactly, not truncated or refused.
    #[test]
    fn wide_coefficients_are_read_exactly() {
        let p = zeebra::fields::BN254_FR_MODULUS_DECIMAL;
        // p - 1 is -1 in the field.
        let minus_one = format!("{}6", &p[..p.len() - 1]);
        assert_eq!(
            from_decimal::<zeebra::fields::Bn254Fr>(&minus_one).unwrap(),
            -<zeebra::fields::Bn254Fr as zeebra::One>::ONE
        );
        assert_eq!(
            from_decimal::<Zp2147483647>("2147483648").unwrap(),
            <Zp2147483647 as zeebra::One>::ONE
        );
        assert!(from_decimal::<Zp2147483647>("12a").is_err());
        assert!(from_decimal::<Zp2147483647>("").is_err());
    }

    /// #1189: `--task` selects the grevlex basis (default), the lex basis or one point.
    #[test]
    fn task_is_parsed() {
        assert_eq!(args(&[]).unwrap().task, Task::GrevlexBasis);
        assert_eq!(args(&["--task", "lex"]).unwrap().task, Task::LexBasis);
        assert_eq!(args(&["--task", "point"]).unwrap().task, Task::OnePoint);
        assert!(args(&["--task", "all-points"]).is_err());
    }

    /// #1189: the lex task reports the reduced lex basis under `reduced-basis-v1` with order
    /// "lex", matching the Python reference; this record's generators are already that basis.
    #[test]
    fn lex_task_digest_matches_the_python_reference() {
        // As `digest_matches_the_python_reference`, with `dict(r, order="lex")`.
        let record = find_record(CATALOG, "x@p31").unwrap();
        for engine in ["f4", "adaptive"] {
            let a = args(&["--task", "lex", "--engine", engine]).unwrap();
            let out = solve(&record, &a).unwrap();
            assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
            assert_eq!(field_of(&out, "task").unwrap().to_json(), "\"lex\"");
            assert_eq!(
                field_of(&out, "basis_sha256").unwrap().to_json(),
                "\"c73e20a9d3ecc0bd22bdbb266a9eee8d389e62aee281305cecd525bf1e9e4195\"",
                "{engine}"
            );
        }
    }

    #[test]
    fn lex_task_reports_conversion_route_and_dimension_with_stages() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let args = args(&["--task", "lex", "--stages"]).unwrap();
        let out = solve(&record, &args).unwrap();
        let report = field_of(&out, "fglm").unwrap();
        assert_eq!(report.get("quotient_dimension").unwrap().to_json(), "4");
        assert_eq!(report.get("route").unwrap().to_json(), "\"Classical\"");
        assert_eq!(report.get("stopped_at").unwrap().to_json(), "null");
    }

    /// #1803: `--conversion` forces FGLM's conversion route, so the dispatcher's choice can be read
    /// against both alternatives. At D = 4 the adaptive strategy declines Wiedemann as a small
    /// quotient, `classical` never considers it, and `wiedemann` attempts it whatever the size.
    #[test]
    fn conversion_flag_forces_the_conversion_route() {
        use zeebra::grobner::fglm::ConversionStrategy;
        assert_eq!(args(&[]).unwrap().conversion, None);
        assert_eq!(
            fglm_options(&args(&["--task", "lex"]).unwrap()).conversion_strategy,
            ConversionStrategy::Adaptive
        );
        for (flag, strategy) in [
            ("adaptive", ConversionStrategy::Adaptive),
            ("classical", ConversionStrategy::Classical),
            ("wiedemann", ConversionStrategy::Wiedemann),
        ] {
            for task in ["lex", "point"] {
                let a = args(&["--task", task, "--conversion", flag]).unwrap();
                assert_eq!(
                    fglm_options(&a).conversion_strategy,
                    strategy,
                    "{flag} {task}"
                );
            }
        }
        assert!(args(&["--task", "lex", "--conversion", "dense"]).is_err());
        assert!(
            args(&["--conversion", "classical"]).is_err(),
            "gb converts nothing"
        );
        let record = find_record(CATALOG, "x@p31").unwrap();
        let read = |conversion: &str| {
            let a = args(&["--task", "lex", "--stages", "--conversion", conversion]).unwrap();
            let out = solve(&record, &a).unwrap();
            let report = field_of(&out, "fglm").unwrap();
            (
                field_of(&out, "basis_sha256").unwrap().to_json(),
                report.get("wiedemann_fallback").unwrap().to_json(),
                report.get("wiedemann_attempts").unwrap().to_json(),
            )
        };
        let (adaptive, classical, wiedemann) =
            (read("adaptive"), read("classical"), read("wiedemann"));
        assert_eq!(adaptive.1, "\"SmallQuotient\"");
        assert_eq!((classical.1.as_str(), classical.2.as_str()), ("null", "0"));
        assert_ne!(wiedemann.2, "0", "the forced route attempts Wiedemann");
        assert_eq!(
            adaptive.0, classical.0,
            "every route returns the same lex basis"
        );
        assert_eq!(
            adaptive.0, wiedemann.0,
            "every route returns the same lex basis"
        );
    }

    /// #1189: the point task returns a point of the system. Over 2^31 - 1, 3 x1^2 + x2 = 0 and
    /// x2^2 = 1 have a point only at x2 = 1, since -1/3 is a square there and 1/3 is not.
    #[test]
    fn point_task_returns_a_point_of_the_system() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&["--task", "point"]).unwrap()).unwrap();
        assert_eq!(field_of(&out, "status").unwrap().to_json(), "\"complete\"");
        assert_eq!(field_of(&out, "point").unwrap().to_json(), "\"found\"");
        let coordinates: Vec<u128> = field_of(&out, "coordinates")
            .unwrap()
            .items()
            .iter()
            .map(|c| c.as_str().unwrap().parse().unwrap())
            .collect();
        let p = 2147483647u128;
        assert_eq!(coordinates[1], 1);
        assert_eq!(
            (3 * coordinates[0] * coordinates[0] + coordinates[1]) % p,
            0
        );
    }

    /// #1803: under `--stages` the point task's reply carries its six stages.
    #[test]
    fn point_task_reports_its_stages_under_stages() {
        let record = find_record(CATALOG, "x@p31").unwrap();
        let out = solve(&record, &args(&["--task", "point", "--stages"]).unwrap()).unwrap();
        let stages = field_of(&out, "point_stages").unwrap();
        for name in [
            "basis_ns",
            "operators_ns",
            "sequence_ns",
            "dependence_ns",
            "extraction_ns",
            "check_ns",
        ] {
            assert!(stages.get(name).is_some(), "{name}");
        }
        let unstaged = solve(&record, &args(&["--task", "point"]).unwrap()).unwrap();
        assert!(field_of(&unstaged, "point_stages").is_none());
    }

    const PRIMES: [&str; 12] = [
        "2",
        "31",
        "7681",
        "32003",
        "2147483647",
        "2013265921",
        "2130706433",
        "18446744073709551557",
        "18446744069414584321",
        "18446744073709551263",
        zeebra::fields::BN254_FR_MODULUS_DECIMAL,
        zeebra::fields::BLS12_381_FR_MODULUS_DECIMAL,
    ];

    /// #1462: every field takes 2 to 16 variables, and a wider shape is built only at a field
    /// whose corpus has it.
    #[test]
    fn wide_shapes_are_instantiated_only_where_a_corpus_has_them() {
        for p in PRIMES {
            for n in 2..=16 {
                assert!(instantiated(p, n), "{p} {n}");
            }
            assert!(!instantiated(p, 1) && !instantiated(p, 17), "{p}");
        }
        for p in ["2147483647", "18446744073709551557"] {
            for n in [18, 20, 21, 22, 24, 25, 34] {
                assert!(instantiated(p, n), "{p} {n}");
            }
        }
        for n in [18, 20, 22, 24, 26] {
            assert!(instantiated("31", n), "{n}");
        }
        assert!(instantiated("18446744069414584321", 18));
        assert!(instantiated("18446744073709551263", 18));
        // #1731: Poseidon2 at t = 16 has 18 + R_P unknowns.
        for n in [18, 20, 21, 22] {
            assert!(instantiated("2130706433", n), "{n}");
        }
        assert!(!instantiated("2130706433", 19));
        // #1789: the planted MinRank support-minors rows have 23 unknowns.
        for p in ["31", "32003", "2147483647"] {
            assert!(instantiated(p, 23), "{p}");
        }
        let built = PRIMES
            .iter()
            .flat_map(|p| (0..64).map(move |n| instantiated(p, n)))
            .filter(|&b| b)
            .count();
        assert_eq!(built, 12 * 15 + 2 * 7 + 5 + 2 + 4 + 3);
        assert!(!instantiated("65537", 4));
    }

    /// #1462: a record whose shape is not built is refused with the shape and where to add it.
    #[test]
    fn an_uninstantiated_shape_is_refused_by_name() {
        let record = find_record(&CATALOG.replace("2147483647", "65537"), "x@p31").unwrap();
        let error = solve(&record, &args(&[]).unwrap()).unwrap_err();
        assert!(error.contains("p = 65537 with 2 variables"), "{error}");
        assert!(error.contains("`full_shapes!`"), "{error}");
    }

    /// #1574: the narrow set is M38's kernel rows (Noon-9, dense MQ-11 and MQ-12, Katsura-12,
    /// Chandrasekhar-H 12, Eco-13) at 2^31 - 1, BabyBear and 2^64 - 59, and nothing the full
    /// harness lacks.
    #[test]
    fn the_narrow_set_is_the_kernel_rows_inside_the_full_set() {
        let kernel = kernel_shapes!(membership);
        let full = full_shapes!(membership);
        let mut narrow = Vec::new();
        for p in PRIMES {
            for n in 0..64 {
                if kernel(p, n) {
                    assert!(full(p, n), "{p} {n}");
                    narrow.push((p, n));
                }
            }
        }
        let mut expected = Vec::new();
        for p in ["2147483647", "2013265921", "18446744073709551557"] {
            for n in [9, 11, 12, 13] {
                expected.push((p, n));
            }
        }
        narrow.sort();
        expected.sort();
        assert_eq!(narrow, expected);
        assert_eq!((NARROW_SHAPES, SHAPE_SET), (false, "full"));
    }

    /// #1574: in a narrow build, a shape only the full harness has names the feature to drop; one
    /// neither has still says where to add it; a kernel shape runs.
    #[test]
    fn a_shape_the_narrow_build_left_out_names_the_feature() {
        let left_out = shape_problem("2147483647", 2, true).unwrap();
        assert!(
            left_out.contains("--features m34-narrow-shapes"),
            "{left_out}"
        );
        assert!(
            left_out.contains("p = 2147483647 with 2 variables"),
            "{left_out}"
        );
        let absent = shape_problem("65537", 12, true).unwrap();
        assert!(absent.contains("`full_shapes!`"), "{absent}");
        assert!(!absent.contains("m34-narrow-shapes"), "{absent}");
        assert_eq!(shape_problem("2013265921", 13, true), None);
        assert_eq!(shape_problem("2147483647", 2, false), None);
    }

    /// The (characteristic, variable count) of every object under `value` that states both.
    fn shapes_in(value: &Json, found: &mut Vec<(String, usize)>) {
        match value {
            Json::Object(fields) => {
                let characteristic = value
                    .get("characteristic")
                    .or_else(|| value.get("field").and_then(|f| f.get("characteristic")))
                    .and_then(Json::as_str);
                let variables = match value.get("variables") {
                    Some(Json::Int(n)) => usize::try_from(*n).ok(),
                    Some(Json::Array(names)) => Some(names.len()),
                    _ => None,
                };
                if let (Some(p), Some(n)) = (characteristic, variables) {
                    found.push((p.to_string(), n));
                }
                fields.iter().for_each(|(_, v)| shapes_in(v, found));
            }
            Json::Array(items) => items.iter().for_each(|v| shapes_in(v, found)),
            _ => {}
        }
    }

    /// #1462: every record checked in under `research/` that states a characteristic and its
    /// variables has an instantiation, so narrowing the shape list strands no committed row.
    #[test]
    fn every_checked_in_record_has_an_instantiation() {
        let mut pending = vec![std::path::PathBuf::from(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/research"
        ))];
        let mut found = Vec::new();
        while let Some(directory) = pending.pop() {
            for entry in std::fs::read_dir(&directory).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    pending.push(path);
                    continue;
                }
                let lines = match path.extension().and_then(|e| e.to_str()) {
                    Some("json") => false,
                    Some("jsonl") => true,
                    _ => continue,
                };
                let Ok(text) = std::fs::read_to_string(&path) else {
                    continue;
                };
                if !text.contains("\"characteristic\"") {
                    continue;
                }
                let before = found.len();
                if lines {
                    for line in text.lines() {
                        if let Ok(value) = Json::parse(line) {
                            shapes_in(&value, &mut found);
                        }
                    }
                } else if let Ok(value) = Json::parse(&text) {
                    shapes_in(&value, &mut found);
                }
                for (p, n) in &found[before..] {
                    assert!(
                        instantiated(p, *n),
                        "{}: p = {p} with {n} variables",
                        path.display()
                    );
                }
            }
        }
        assert!(
            found.iter().any(|(p, n)| p == "31" && *n == 26),
            "the walk did not reach research/1442-campaign/manifest.json"
        );
    }
}

/// What a `--features m34-narrow-shapes` build runs (#1574). The module above needs shapes this
/// build leaves out, so it is compiled only without the feature.
#[cfg(all(test, feature = "m34-narrow-shapes"))]
mod narrow_tests {
    use super::*;

    /// The build compiles the kernel shapes and nothing else, and says so.
    #[test]
    fn only_the_kernel_shapes_are_built() {
        assert_eq!(SHAPE_SET, "m34-narrow-shapes");
        for n in 0..64 {
            for p in ["2147483647", "2013265921", "18446744073709551557", "31"] {
                assert_eq!(
                    instantiated(p, n),
                    kernel_shapes!(membership)(p, n),
                    "{p} {n}"
                );
            }
        }
        assert!(instantiated("2013265921", 13) && !instantiated("2147483647", 2));
    }

    /// A record whose shape this build left out is an error naming the feature.
    #[test]
    fn a_left_out_shape_names_the_feature() {
        let catalog = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
            "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
            "variables":["x1","x2"],"normalized_input_digest":"d",
            "equations":[[{"exponents":[1,0],"coefficient":["1"]}]]}]"#;
        let record = find_record(catalog, "x@p31").unwrap();
        let raw: Vec<String> = ["--catalog", "c.json", "--id", "x@p31"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let error = solve(&record, &parse_args(&raw).unwrap()).unwrap_err();
        assert!(error.contains("--features m34-narrow-shapes"), "{error}");
    }
}
