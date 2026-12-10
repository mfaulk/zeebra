//! One fresh-process run of the #857 signature engine or the shipping F4 on a frozen wide-corpus
//! row; process wall belongs to the caller (`research/m30-sigf4/run.py`).
//!
//! cargo run --release --features research-sigf4 --example sig_f4_study -- \
//!     --field wide64 --name eco-12 --engine sigf4|f4|entry [--workers 16] [--wall-s 600]
//!     [--certify] [--claim]
//!
//! `--engine entry` runs the supported opt-in entry point, `grobner::f4_signature` with its
//! pre-solve dispatch (#905), under the same options as the `f4` arm; it reports the route taken.
//! `--field gf32003|m31` takes MQ10 (`--name mq-random-10`) from the published ladder, as
//! `m29_cost_model` does. #939's held-out candidates outside both catalogs (`goldilocks/cyclic-6`,
//! `m31/eco-11`, `gf32003/mq-random-9`) are generated here and refused unless they reproduce their
//! pinned digest (`research/m32-baseline/README.md`).
//!
//! `--generate` builds the row from its generator at any of the four fields instead of a catalog:
//! `katsura-N`, `eco-N`, `cyclic-N`, `noon-N`, `mq-random-N-sS` (the ladder's MQ generator at
//! seed S), or `mq-dense-N-sS` / `mq-dense-unplanted-N-sS` (#945's `m = 2n` dense family, #1033;
//! also `--field gf31`, and n = 15, 18, 20 at gf31 and gf32003), each in the external contract's canonical form, as M33's candidate pool is digested
//! (`research/m33-baseline/admission.py`); `--input-only` prints the row's digest, variables and
//! generators and solves nothing. The classical families go up to 16 variables. A run takes 15 or
//! 16 at m31 and wide64 only (#1442). `bilinear-KxL-sS` is #1034's census row: `K + L` planted affine
//! bilinear equations at full support, the first `K` variables being the `x` block, at m31, wide64,
//! gf31, gf32003, babybear, w59 and goldilocks up to 18 variables. `mq-half-N-sS` (#1731) is the
//! planted `mq-dense` row at half density, at any field; over gf2, where a full-density row is one
//! repeated polynomial, it is the family's only row.
//!
//! Every complete run reports `basis_m33`, the `m33-basis-v1` digest
//! (`tools/external/basis_digest.py`) every M33 solver is compared by. `--digest-only` skips the
//! text render, so the process renders nothing (plan §11.3); `--write-basis PATH` writes the rendered
//! basis, one element per line, for a verification run.
//!
//! `--catalog FILE` reads `--name` as a record id of a `corpus-instance-v1` catalog instead, such as
//! M34's public panel (`research/m34-public-corpus/catalog.json`), at the `--field` whose modulus is
//! the record's characteristic (#1136).
//!
//! `--stages` (f4) turns on stage measurement and reports the stage clocks, the concurrent passes'
//! worker time and products, and the work counters (#972); `--fl` (f4) runs the Faugère–Lachartre
//! batch order, whose forward clock `--stages` splits into the sweep and `D'` (#918); `--reducer
//! NAME` (f4) sets the symbolic reducer selection by its `ReducerSelection` variant name.
//!
//! `--live-gib G` (f4, entry, sigf4) raises the live-entry budget to G GiB, for #1033's information-only arm:
//! at the 512 MB default of the time (3 GB since #1186) the parallel forward pass falls back to
//! serial on the largest dense batches.
//!
//! `--matrix-side N` (sigf4) sets the batch row and column limits, and `--interreduction-live-gib G`
//! (sigf4) gives the column-space final interreduction a `G` GiB live budget under those limits in
//! place of F4's defaults (`SignatureResearch::interreduction_live_entries`): #1272's diagnostic for
//! Chandrasekhar-H 14, where the defaults refuse the closure. Neither is a shipping arm.
//!
//! `--capture DIR --batches i,j` (f4) writes those batches' matrices, as built and before
//! elimination, in the `macaulay::io` archive format with their fingerprints, and solves nothing
//! further (#1033's captures for #945's matrix-level gate).
//!
//! `--claim` (sigf4) runs #904's parallel cascade, #902's prereduce + claim schedule, on
//! `--workers` threads instead of design 2's serial cascade pass.
//!
//! `--lane` (sigf4) reduces each batch in a `u32` delayed-reduction lane: #945's below 46,337
//! (`SigF4Options::small_prime_lane`) or #1183's 31-bit one above it, for `m31`
//! (`SigF4Options::prime31_lane`, forced on every batch); the basis is unchanged. Without it both
//! lanes are off. Under `--engine f4` it sets `F4Lanes::prime31_lane` and `prime64_lane`
//! (#1409), the serial forward pass's lanes, which apply above 46,337 and below 2^31, and from
//! 2^32 up. `--lane-min-reuse N` sets `F4Lanes::forward_lane_min_reuse` (#1308), the row
//! operations per row the batch before must reach; `0` puts every batch in the lane. Under sigf4
//! it sets `SigF4Options::prime31_lane_min_reuse` (default here `0`), so `--lane --lane-min-reuse 4
//! --id-terms` is the engine's shipping options.
//!
//! `--interreduction-lane` (sigf4) runs the final interreduction's sweep in the 31-bit lane
//! (`SigF4Options::interreduction_lane`, #1571); the basis and counters are unchanged.
//!
//! `--id-terms` (sigf4) holds the signature basis's terms as monomial-table ids
//! (`SigF4Options::id_terms`, #1240); the basis is unchanged. Without the flag this harness keeps
//! full terms, though the library default is ids since #1240's decision. `--syzygy-levels`
//! (sigf4) sets `SigF4Options::syzygy_levels` (#1570); the basis and every count but the store's
//! masks are unchanged. `--m M` (with `--generate`) gives the
//! `mq-dense` rows `M` equations instead of `2n`, as #1030's `(n, m)` shapes (`--field gf31` also at
//! n = 16).
//!
//! With `--features research-sigf4-variants`, `--module schreyer|dpot|pot` and `--rewrite
//! ratio|newest` (sigf4, one worker) run one of #1194's module and rewrite orders
//! (`sigf4::variants`); `--reverse` (any engine) reverses the generators first, which decides
//! `pot`'s incremental order.
//!
//! With `--features research-run-test`, `--row-sketch` (sigf4, one worker, no `--claim`) is #1184
//! item 2's count, under `statistics.row_sketch`: a per-row sketch zero test that follows each
//! row's admissible pivots, the products of the rows it rules zero, and what keeping the sketch
//! current costs (`sigf4::row_sketch`).
//!
//! With `--features research-run-test`, `--run-test` (sigf4, one worker, no `--claim`) is #1296's
//! census: every batch's runs, what grobx's sequential run test and a speculative one would rule
//! zero at the field's `s` (`run_test::combinations`), and what their combinations cost, under
//! `statistics.run_test`; and `output_check`, the count of one random S-pair combination of the
//! output reduced by it. Lanes are off and extra combinations are reduced, so the run is untimed.
//!
//! With `--features research-reuse`, `--tail-store` (sigf4, one worker, no `--claim`) adds #1198's
//! per-batch count under `statistics.tail_store`: each batch's columns, its target and reducer
//! entries as built, the basis' terms after it and the bytes its elimination charged (#1415 reads
//! these). The count reduces nothing and changes no row, but the run is untimed.
//!
//! With `--features research-sigf4-usage`, `--early-stop LIMIT` (sigf4) adds #946's census under
//! `statistics.usage.early_stop`: at each finished signature degree, whether the elements are
//! provably a Gröbner basis already, and what a side Buchberger check would reduce, each check
//! capped at LIMIT products. It runs after the solve and changes nothing in it. With
//! `research-sigf4-split` too, `--past-lead LIMIT` adds #1292's `statistics.past_lead`: what plain
//! reduction makes of each element dominated at birth, by batch degree, each capped at LIMIT products.
//! `--coprime-stop` (sigf4) turns on #1538's `SignatureTuning::coprime_stop`, which ends the run
//! once its minimal leads are pairwise coprime and the inputs reduce to zero by them.
//!
//! `--basis` prints the reduced basis's SHA-256 (sorted rendered text), which is how two engines'
//! outputs are compared coefficient for coefficient without holding both in one process. With
//! `--features research-work`, `--density` (f4 or sigf4, one worker) adds #1033's
//! density-during-reduction trace from the dense working row: products by the target's density
//! before each application, with per-checkpoint row histograms, for the whole run and (f4) its
//! three largest batches. Under f4, `traced_products` below `forward_products` means part of the
//! forward pass ran on a path the trace does not observe; sigf4 reports no `forward_products`, so
//! compare `traced_products` with its `coefficient_products`. `--discovery` adds the shipping F4's serial census: forward and
//! backward coefficient products and those on rows that end zero (#835's instrument).
//!
//! With `--features research-sigf4-replay`, `--replay` (sigf4, `--workers ≥ 2`) runs design 1
//! twice, without and with recording, then design 2 recorded, and prints #902's cascade records
//! and schedule ceilings instead of a timing row; it refuses if recording moved any algebraic
//! quantity (`docs/research/m31-parallel-signature-elimination.md`).
//!
//! With `--features research-sigf4-replay`, `--symbolic-replay` (sigf4) replays every batch's
//! symbolic closure as #933's level-synchronous design at 1/4/8/16 workers beside the engine's own
//! (run at `--workers`, `--claim` as given), asserts each run equal to it, and prints the per-batch
//! clocks and the ceiling; `--min-frontier` (default 512) is the narrowest level a team scans
//! (`docs/research/m32-parallel-symbolic.md` §4).
#[path = "support/basis_digest.rs"]
mod basis_digest;

use std::time::{Duration, Instant};
#[cfg(feature = "research-run-test")]
use zeebra::grobner::sigf4::run_test;
use zeebra::{
    fields::{
        BabyBear, KoalaBear, PrimeFieldElement32, PrimeFieldElement64, Zp18446744073709551557, Zp2,
        Zp2147483647, Zp31, Zp32003,
    },
    grobner::{
        benchmark_systems::{bilinear, cyclic, eco, katsura, noon, BilinearSpec},
        certify_f4_output_with_workers,
        differential::polynomial_to_string,
        external::{corpus, ExternalSolver, FieldSpec, Instance, Limits, SingularSolver, Task},
        f4_reported, f4_signature_reported,
        reference::buchberger_reference,
        sigf4::{
            sig_f4_reported,
            signature::{InsertWork, ScanWork},
            PairWork, SigF4Options, SigF4Statistics,
        },
        BatchOrder, F4Diagnostics, F4Lanes, F4Limits, F4Options, F4Parallel, F4Reduction,
        F4Statistics, GradedEngine, ParallelForward, ParallelSymbolic, ReducerSelection,
    },
    util::{peak_resident_bytes, sha256_hex, Json},
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
type Wide = PrimeFieldElement64<18446744073709551263>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
/// Every `--field`. The last four are the M35 panel's other primes (#1248), read through
/// `--catalog` only.
const FIELDS: [&str; 10] = [
    "goldilocks",
    "wide64",
    "gf32003",
    "m31",
    "gf31",
    "gf7681",
    "w59",
    "babybear",
    "koalabear",
    "gf2",
];

#[derive(Debug, PartialEq)]
struct Args {
    field: String,
    name: String,
    engine: String,
    workers: usize,
    wall: Duration,
    certify: bool,
    discovery: bool,
    density: bool,
    replay: bool,
    claim: bool,
    lane: bool,
    lane_min_reuse: Option<usize>,
    id_terms: bool,
    syzygy_levels: bool,
    interreduction_lane: bool,
    equations: Option<usize>,
    symbolic: bool,
    min_frontier: usize,
    repeat: usize,
    order: MonomialOrder,
    sample_threads: bool,
    generate: bool,
    input_only: bool,
    digest_only: bool,
    write_basis: Option<String>,
    stages: bool,
    fl: bool,
    reducer: ReducerSelection,
    capture: Option<String>,
    batches: Vec<usize>,
    live_gib: Option<usize>,
    matrix_side: Option<usize>,
    interreduction_live_gib: Option<usize>,
    catalog: Option<String>,
    module: String,
    rewrite: String,
    reverse: bool,
    run_test: bool,
    row_sketch: bool,
    tail_store: bool,
    early_stop: Option<u64>,
    past_lead: Option<u64>,
    coprime_stop: bool,
}

/// The engines that compute a basis independently of Zeebra's F4 and signature engines (#941).
const REFERENCES: [&str; 3] = ["groebner-rs", "singular", "reference"];

fn parse_args(args: &[String]) -> Result<Args, String> {
    let mut parsed = Args {
        field: String::new(),
        name: String::new(),
        engine: String::new(),
        workers: 1,
        wall: Duration::from_secs(600),
        certify: false,
        discovery: false,
        density: false,
        replay: false,
        claim: false,
        lane: false,
        lane_min_reuse: None,
        id_terms: false,
        syzygy_levels: false,
        interreduction_lane: false,
        equations: None,
        symbolic: false,
        min_frontier: 512,
        repeat: 1,
        order: ORDER,
        sample_threads: false,
        generate: false,
        input_only: false,
        digest_only: false,
        write_basis: None,
        stages: false,
        fl: false,
        reducer: ReducerSelection::default(),
        capture: None,
        batches: Vec::new(),
        live_gib: None,
        matrix_side: None,
        interreduction_live_gib: None,
        catalog: None,
        module: "schreyer".into(),
        rewrite: "ratio".into(),
        reverse: false,
        run_test: false,
        row_sketch: false,
        tail_store: false,
        early_stop: None,
        past_lead: None,
        coprime_stop: false,
    };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or(format!("{arg} needs a value"));
        match arg.as_str() {
            "--field" => parsed.field = value()?,
            "--name" => parsed.name = value()?,
            "--engine" => parsed.engine = value()?,
            "--workers" => {
                parsed.workers = value()?
                    .parse()
                    .ok()
                    .filter(|&w| w > 0)
                    .ok_or("--workers takes a positive integer")?
            }
            "--wall-s" => {
                parsed.wall = Duration::from_secs(value()?.parse().map_err(|_| "--wall-s")?)
            }
            "--certify" => parsed.certify = true,
            "--sample-threads" => parsed.sample_threads = true,
            "--discovery" => parsed.discovery = true,
            "--density" => parsed.density = true,
            "--generate" => parsed.generate = true,
            "--catalog" => parsed.catalog = Some(value()?),
            "--module" => parsed.module = value()?,
            "--rewrite" => parsed.rewrite = value()?,
            "--reverse" => parsed.reverse = true,
            "--input-only" => parsed.input_only = true,
            "--digest-only" => parsed.digest_only = true,
            "--write-basis" => parsed.write_basis = Some(value()?),
            "--replay" => parsed.replay = true,
            "--claim" => parsed.claim = true,
            "--lane" => parsed.lane = true,
            "--lane-min-reuse" => {
                parsed.lane_min_reuse = Some(
                    value()?
                        .parse()
                        .map_err(|_| "--lane-min-reuse takes a count")?,
                )
            }
            "--id-terms" => parsed.id_terms = true,
            "--syzygy-levels" => parsed.syzygy_levels = true,
            "--interreduction-lane" => parsed.interreduction_lane = true,
            "--run-test" => parsed.run_test = true,
            "--row-sketch" => parsed.row_sketch = true,
            "--tail-store" => parsed.tail_store = true,
            "--coprime-stop" => parsed.coprime_stop = true,
            "--early-stop" => {
                parsed.early_stop = Some(
                    value()?
                        .parse()
                        .map_err(|_| "--early-stop takes a product limit")?,
                )
            }
            "--past-lead" => {
                parsed.past_lead = Some(
                    value()?
                        .parse()
                        .map_err(|_| "--past-lead takes a product limit")?,
                )
            }
            "--m" => {
                parsed.equations = Some(
                    value()?
                        .parse()
                        .ok()
                        .filter(|&m| m > 0)
                        .ok_or("--m takes a positive integer")?,
                )
            }
            "--stages" => parsed.stages = true,
            "--fl" => parsed.fl = true,
            "--capture" => parsed.capture = Some(value()?),
            "--live-gib" => {
                parsed.live_gib = Some(value()?.parse().map_err(|_| "--live-gib takes GiB")?)
            }
            "--matrix-side" => {
                parsed.matrix_side = Some(
                    value()?
                        .parse()
                        .map_err(|_| "--matrix-side takes a count")?,
                )
            }
            "--interreduction-live-gib" => {
                parsed.interreduction_live_gib = Some(
                    value()?
                        .parse()
                        .map_err(|_| "--interreduction-live-gib takes GiB")?,
                )
            }
            "--batches" => {
                parsed.batches = value()?
                    .split(',')
                    .map(|b| b.parse().map_err(|_| "--batches takes indices like 7,8"))
                    .collect::<Result<_, _>>()?
            }
            "--reducer" => {
                let name = value()?;
                parsed.reducer = ReducerSelection::ALL
                    .into_iter()
                    .find(|s| format!("{s:?}") == name)
                    .ok_or(format!("--reducer: no ReducerSelection::{name}"))?
            }
            "--symbolic-replay" => parsed.symbolic = true,
            "--min-frontier" => {
                parsed.min_frontier = value()?.parse().map_err(|_| "--min-frontier")?
            }
            "--repeat" => {
                parsed.repeat = value()?
                    .parse()
                    .ok()
                    .filter(|&k| k > 0)
                    .ok_or("--repeat takes a positive integer")?
            }
            "--order" => {
                parsed.order = match value()?.as_str() {
                    "grevlex" => MonomialOrder::GradedReverseLexicographic,
                    "grlex" => MonomialOrder::GradedLexicographic,
                    _ => return Err("--order must be grevlex or grlex".into()),
                }
            }
            other => return Err(format!("unexpected argument {other}")),
        }
    }
    if !FIELDS.contains(&parsed.field.as_str()) {
        return Err(format!("--field must be one of {}", FIELDS.join(", ")));
    }
    if !["sigf4", "f4", "entry", "adaptive"].contains(&parsed.engine.as_str())
        && !REFERENCES.contains(&parsed.engine.as_str())
    {
        return Err(
            "--engine must be sigf4, f4, entry, adaptive, groebner-rs, singular or reference"
                .into(),
        );
    }
    if REFERENCES.contains(&parsed.engine.as_str()) && (parsed.repeat > 1 || parsed.certify) {
        return Err("a reference engine is neither timed repeatedly nor certified".into());
    }
    if parsed.run_test && (parsed.engine != "sigf4" || parsed.workers != 1 || parsed.claim) {
        return Err("--run-test counts the serial signature cascade: sigf4, one worker".into());
    }
    if parsed.row_sketch && (parsed.engine != "sigf4" || parsed.workers != 1 || parsed.claim) {
        return Err("--row-sketch counts the serial signature cascade: sigf4, one worker".into());
    }
    if parsed.discovery && (parsed.engine != "f4" || parsed.workers != 1) {
        return Err("--discovery observes the serial shipping F4 only".into());
    }
    if parsed.capture.is_some() != !parsed.batches.is_empty()
        || (parsed.capture.is_some() && parsed.engine != "f4")
    {
        return Err("--capture DIR and --batches i,j go together, with --engine f4".into());
    }
    if parsed.density
        && (!["f4", "sigf4"].contains(&parsed.engine.as_str())
            || parsed.workers != 1
            || parsed.discovery
            || parsed.claim)
    {
        return Err("--density observes serial f4 or sigf4 only, without --discovery".into());
    }
    if (parsed.stages || parsed.fl || parsed.reducer != ReducerSelection::default())
        && parsed.engine != "f4"
    {
        return Err("--stages and --fl configure the shipping F4: --engine f4".into());
    }
    if parsed.live_gib.is_some() && !["f4", "entry", "sigf4"].contains(&parsed.engine.as_str()) {
        return Err("--live-gib sets the live budget: --engine f4, entry or sigf4".into());
    }
    if (parsed.matrix_side.is_some() || parsed.interreduction_live_gib.is_some())
        && parsed.engine != "sigf4"
    {
        return Err(
            "--matrix-side and --interreduction-live-gib configure the signature engine".into(),
        );
    }
    if parsed.tail_store
        && (!cfg!(feature = "research-reuse")
            || parsed.engine != "sigf4"
            || parsed.workers != 1
            || parsed.claim
            || parsed.replay)
    {
        return Err(
            "--tail-store counts the serial signature engine's batches: --engine sigf4, \
             --features research-reuse"
                .into(),
        );
    }
    if parsed.lane && (!["sigf4", "f4"].contains(&parsed.engine.as_str()) || parsed.replay) {
        return Err("--lane configures --engine sigf4 or --engine f4".into());
    }
    if parsed.claim && (parsed.engine != "sigf4" || parsed.replay) {
        return Err("--claim runs the signature engine's parallel cascade: --engine sigf4".into());
    }
    if parsed.symbolic && (parsed.engine != "sigf4" || parsed.replay) {
        return Err(
            "--symbolic-replay replays the signature engine's closure: --engine sigf4".into(),
        );
    }
    if parsed.repeat > 1
        && (parsed.certify
            || parsed.discovery
            || parsed.density
            || parsed.replay
            || parsed.symbolic)
    {
        return Err("--repeat times the solve alone".into());
    }
    if !["schreyer", "dpot", "pot"].contains(&parsed.module.as_str())
        || !["ratio", "newest"].contains(&parsed.rewrite.as_str())
    {
        return Err("--module is schreyer, dpot or pot; --rewrite is ratio or newest".into());
    }
    if (parsed.module != "schreyer" || parsed.rewrite != "ratio")
        && (parsed.engine != "sigf4" || parsed.workers != 1 || parsed.claim || parsed.replay)
    {
        return Err("--module and --rewrite configure serial sigf4: --engine sigf4".into());
    }
    if parsed.replay && (parsed.engine != "sigf4" || parsed.workers < 2) {
        return Err("--replay runs design 1 and design 2: --engine sigf4 --workers ≥ 2".into());
    }
    Ok(parsed)
}

/// #1194's variant from `--module` and `--rewrite`, which `parse_args` validated.
#[cfg(feature = "research-sigf4-variants")]
fn variant(args: &Args) -> zeebra::grobner::sigf4::variants::Variant {
    use zeebra::grobner::sigf4::variants::{ModuleOrder, RewriteOrder, Variant};
    let module = match args.module.as_str() {
        "dpot" => ModuleOrder::DegreePot,
        "pot" => ModuleOrder::Pot,
        _ => ModuleOrder::Schreyer,
    };
    let rewrite = match args.rewrite.as_str() {
        "newest" => RewriteOrder::Newest,
        _ => RewriteOrder::Ratio,
    };
    Variant::new(module, rewrite)
}

/// Shipping defaults; only the forward and symbolic worker caps vary, as in `m29_cost_model`.
fn f4_options(args: &Args) -> F4Options {
    let options = (F4Options::conventional()).configured(|options| {
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            ..F4Limits::default()
        };
        options.parallel = F4Parallel {
            forward: if args.workers == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto {
                    max_workers: args.workers,
                }
            },
            symbolic: if args.workers == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto {
                    max_workers: args.workers,
                }
            },
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: args.stages,
            ..F4Diagnostics::default()
        };
        options.lanes = F4Lanes {
            // #1409: `--lane` puts conventional F4's serial forward pass in the field's lane.
            prime31_lane: args.lane,
            prime64_lane: args.lane,
            // #1308: the per-batch rule's threshold, for the sweep that chose its default.
            forward_lane_min_reuse: args
                .lane_min_reuse
                .unwrap_or(F4Lanes::FORWARD_LANE_MIN_REUSE),
            ..F4Lanes::default()
        };
        options.reduction = F4Reduction {
            batch_order: if args.fl {
                BatchOrder::FaugereLachartre
            } else {
                BatchOrder::Forward
            },
            reducer_selection: args.reducer,
            ..F4Reduction::conventional()
        };
    });
    // #1033: a raised live budget, stated in bytes so both limits move (#322); not a shipping arm.
    match args.live_gib {
        Some(gib) => (options).configured(|options| {
            options.limits = F4Limits {
                max_live_bytes: gib << 30,
                max_live_nonzeros: usize::MAX,
                ..options.limits
            };
        }),
        None => options,
    }
}

/// #972: the shipping F4's stage clocks, concurrent-pass timings and work counters.
fn f4_stage_statistics(s: &F4Statistics) -> Json {
    let st = &s.stages;
    let p = &s.parallel_forward;
    let c = &s.candidate_reduction;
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
        ("parallel_batches", Json::size(p.batches)),
        ("parallel_fallback_batches", Json::size(p.fallback_batches)),
        ("parallel_retained_batches", Json::size(p.retained_batches)),
        ("parallel_retained_rows", Json::size(p.retained_rows)),
        ("passes", Json::size(p.passes)),
        ("worker_slots", Json::size(p.worker_slots)),
        ("busy_ns", Json::int(p.busy_ns)),
        ("critical_ns", Json::int(p.critical_ns)),
        ("scheduling_ns", Json::int(p.scheduling_ns)),
        ("publication_ns", Json::int(p.publication_ns)),
        ("parallel_products", Json::size(p.products)),
        ("retry_products", Json::size(p.retry_products)),
        ("lost_publications", Json::size(p.lost_publications)),
        ("backward_products", Json::size(c.coefficient_products)),
        ("backward_targets", Json::size(c.targets)),
        ("backward_parallel_batches", Json::size(c.parallel_batches)),
        ("row_operations", Json::size(s.row_operations)),
        ("pivot_inversions", Json::size(s.pivot_inversions)),
        ("reducer_rows", Json::size(s.reducer_rows)),
        ("initial_nonzeros", Json::size(s.total_initial_nonzeros)),
        ("final_nonzeros", Json::size(s.total_final_nonzeros)),
        ("max_live_nonzeros", Json::size(s.max_live_nonzeros)),
    ])
}

struct Input {
    digest: String,
    variables: Vec<String>,
    generators: Vec<String>,
    /// The contract's transformation line, which the digest covers (#1442).
    transformation: Option<String>,
}

/// MQ10 at the two M29 primes, from the published ladder under its pinned digest.
fn ladder(field: &str, name: &str) -> Input {
    let modulus = if field == "gf32003" {
        32003
    } else {
        2147483647
    };
    let input = corpus::instance(name, modulus, ORDER).expect("published ladder entry");
    let entry = corpus::ladder().into_iter().find(|e| e.name == input.name);
    assert_eq!(
        entry.and_then(|e| e.digest_at(modulus).map(str::to_string)),
        Some(input.digest())
    );
    Input {
        digest: input.digest(),
        variables: input.variables.clone(),
        generators: input.system.clone(),
        transformation: input.transformation.clone(),
    }
}

/// #939's held-out candidates (plan §10.1) by canonical SHA-256: `wide64/mq-random-12` and
/// `goldilocks/mq-random-10` are frozen in the wide catalog, `m31/katsura-10` in the published
/// ladder; the rest are generated by [`held_out`].
const HELD_OUT: [(&str, &str, &str); 6] = [
    (
        "goldilocks",
        "mq-random-10",
        "f69e955f898956df18bf174d1635f4f2cef7cf3e457e101713e826b3674a7bf3",
    ),
    (
        "wide64",
        "mq-random-12",
        "549302dc73ca71fcacde392a0e24dc4c26f469159b880d29a6b01c62c0a300a6",
    ),
    (
        "gf32003",
        "mq-random-9",
        "4e4ddcb645c8f6eddb73d21a1532437643f7a2a2a6faf6643886d1c4a5076b21",
    ),
    (
        "m31",
        "katsura-10",
        "67d6a96fadd21cc7a295c7100c93d84d2d7be37d9b7927377e57f973ebbbc8b0",
    ),
    (
        "m31",
        "eco-11",
        "3bdb17005b060d861412758860684229498a54906f610b9854b6bd09d8d11951",
    ),
    (
        "goldilocks",
        "cyclic-6",
        "2867c8eb39e07bec37ecb907e5b6971146a479594b0a9fc5ba20b64650a0c918",
    ),
];

/// A held-out candidate in neither catalog, in the external contract's canonical form (as the
/// ladder's rows are), or `None` for any other row. The MQ seed is the ladder's rule, seed = n.
fn held_out(field: &str, name: &str) -> Option<Input> {
    fn render<const N: usize, F: FiniteField>(
        name: &str,
        family: &str,
        system: &[MultivariatePolynomial<N, F>],
        modulus: u64,
    ) -> Instance {
        let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let text = system
            .iter()
            .map(|p| polynomial_to_string(p, &refs, ORDER))
            .collect();
        Instance::new(name, family, FieldSpec::prime(modulus), names, text, ORDER)
    }
    let instance = match (field, name) {
        ("goldilocks", "cyclic-6") => render(
            name,
            "cyclic",
            &cyclic::<6, Goldilocks>(),
            18446744069414584321,
        ),
        ("m31", "eco-11") => render(name, "eco", &eco::<11, Zp2147483647>(), 2147483647),
        ("gf32003", "mq-random-9") => corpus::random_mq_instance(9, 9, 32003, ORDER),
        _ => return None,
    };
    let pinned = HELD_OUT
        .iter()
        .find(|(f, n, _)| (*f, *n) == (field, name))
        .map(|row| row.2);
    assert_eq!(Some(instance.digest().as_str()), pinned, "{field}/{name}");
    Some(Input {
        digest: instance.digest(),
        variables: instance.variables.clone(),
        generators: instance.system.clone(),
        transformation: instance.transformation.clone(),
    })
}

/// `--catalog`: record `id` of a `corpus-instance-v1` catalog (#1006), rendered in the generator
/// syntax. The record's characteristic must be `field`'s modulus; only grevlex records are read.
fn catalog_input(catalog: &str, id: &str, field: &str) -> Result<Input, String> {
    let records = Json::parse(catalog).map_err(|e| format!("catalog is not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .ok_or(format!("no record {id}"))?;
    let text = |j: Option<&Json>| j.and_then(Json::as_str).unwrap_or("").to_string();
    if text(record.get("schema")) != "corpus-instance-v1" || text(record.get("order")) != "grevlex"
    {
        return Err(format!("{id}: not a grevlex corpus-instance-v1 record"));
    }
    let characteristic = text(record.get("field").and_then(|f| f.get("characteristic")));
    if characteristic != modulus(field).to_string() {
        return Err(format!(
            "{id}: characteristic {characteristic} is not --field {field}'s"
        ));
    }
    let variables: Vec<String> = record
        .get("variables")
        .map_or(&[][..], Json::items)
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect();
    let mut generators = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let mut terms = Vec::new();
        for term in equation.items() {
            let coefficient = text(term.get("coefficient").and_then(|c| c.items().first()));
            let mut factors: Vec<String> = term
                .get("exponents")
                .map_or(&[][..], Json::items)
                .iter()
                .zip(&variables)
                .filter_map(|(e, v)| match e.as_int() {
                    Some(0) => None,
                    Some(1) => Some(v.clone()),
                    Some(k) => Some(format!("{v}^{k}")),
                    None => Some(format!("{v}^?")),
                })
                .collect();
            if coefficient != "1" || factors.is_empty() {
                factors.insert(0, coefficient);
            }
            terms.push(factors.join("*"));
        }
        generators.push(terms.join(" + "));
    }
    Ok(Input {
        digest: text(record.get("normalized_input_digest")),
        variables,
        generators,
        transformation: None,
    })
}

/// The modulus of each `--field`.
fn modulus(field: &str) -> u64 {
    match field {
        "goldilocks" => 18446744069414584321,
        "wide64" => 18446744073709551263,
        "gf32003" => 32003,
        "m31" => 2147483647,
        "gf31" => 31,
        // #1123: an unseen field inside the small-prime lane, for generated rows only.
        "gf7681" => 7681,
        "w59" => 18446744073709551557,
        "babybear" => 2013265921,
        "koalabear" => 2130706433,
        "gf2" => 2,
        _ => panic!("unknown field {field}"),
    }
}

/// `generated_shaped` at each row's own equation count.
#[cfg(test)]
fn generated(field: &str, name: &str) -> Result<Input, String> {
    generated_shaped(field, name, None)
}

/// `--generate`: the row built from its generator at `field`, in the external contract's form;
/// `equations` is `--m`'s count for the dense MQ rows (#1030's `(n, m)` shapes).
fn generated_shaped(field: &str, name: &str, equations: Option<usize>) -> Result<Input, String> {
    fn render<const N: usize, F: FiniteField>(
        name: &str,
        family: &str,
        system: &[MultivariatePolynomial<N, F>],
        modulus: u64,
    ) -> Instance {
        let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let text = system
            .iter()
            .map(|p| polynomial_to_string(p, &refs, ORDER))
            .collect();
        Instance::new(name, family, FieldSpec::prime(modulus), names, text, ORDER)
    }
    fn family<F: FiniteField>(name: &str, family: &str, n: usize, p: u64) -> Option<Instance> {
        macro_rules! sized {
            ($($k:literal)*) => {
                match (family, n) {
                    $(("katsura", $k) => Some(render(name, family, &katsura::<$k, F>(), p)),
                      ("eco", $k) => Some(render(name, family, &eco::<$k, F>(), p)),
                      ("cyclic", $k) => Some(render(name, family, &cyclic::<$k, F>(), p)),
                      ("noon", $k) => Some(render(name, family, &noon::<$k, F>(), p)),)*
                    _ => None,
                }
            };
        }
        sized!(4 5 6 7 8 9 10 11 12 13 14 15 16)
    }
    /// #1034's census spec at `x + y` variables and as many equations (#1442).
    fn census<F: FiniteField>(
        name: &str,
        x: usize,
        y: usize,
        seed: u64,
        p: u64,
    ) -> Option<Instance> {
        let equations = x.checked_add(y).filter(|_| x > 0 && y > 0)?;
        let spec = BilinearSpec {
            x_variables: x,
            equations,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed,
        };
        macro_rules! sized {
            ($($k:literal)*) => {
                match equations {
                    $($k => render(name, "bilinear", &bilinear::<$k, F>(&spec).generators, p),)*
                    _ => return None,
                }
            };
        }
        let instance = sized!(4 5 6 7 8 9 10 11 12 13 14 15 16 17 18);
        Some(instance.transformed(format!(
            "seeded affine bilinear generation (#1034): seed {seed}, blocks {x} + {y}, \
             m = {equations}, full support, constant planted"
        )))
    }
    let p = modulus(field);
    let refused = || format!("--generate has no generator for {name}");
    if let Some(row) = name.strip_prefix("bilinear-") {
        let (shape, seed) = row.split_once("-s").ok_or_else(refused)?;
        let (x, y) = shape.split_once('x').ok_or_else(refused)?;
        let size = |t: &str| t.parse::<usize>().map_err(|_| refused());
        let (x, y) = (size(x)?, size(y)?);
        let seed = seed.parse::<u64>().map_err(|_| refused())?;
        if equations.is_some() {
            return Err("--m does not apply to bilinear rows".into());
        }
        let instance = match field {
            "m31" => census::<Zp2147483647>(name, x, y, seed, p),
            "wide64" => census::<Wide>(name, x, y, seed, p),
            "gf31" => census::<Zp31>(name, x, y, seed, p),
            "gf32003" => census::<Zp32003>(name, x, y, seed, p),
            // #1731: the M41 panel's confirmation and 64-bit fields.
            "babybear" => census::<BabyBear>(name, x, y, seed, p),
            "w59" => census::<Zp18446744073709551557>(name, x, y, seed, p),
            "goldilocks" => census::<Goldilocks>(name, x, y, seed, p),
            _ => None,
        }
        .ok_or_else(refused)?;
        return Ok(Input {
            digest: instance.digest(),
            variables: instance.variables.clone(),
            generators: instance.system.clone(),
            transformation: instance.transformation.clone(),
        });
    }
    let (stem, seed) = match name.rsplit_once("-s") {
        Some((stem, seed))
            if stem.starts_with("mq-random-")
                || stem.starts_with("mq-dense-")
                || stem.starts_with("mq-half-") =>
        {
            (stem, Some(seed.parse::<u64>().map_err(|_| refused())?))
        }
        _ => (name, None),
    };
    let (fam, n) = stem.rsplit_once('-').ok_or_else(refused)?;
    let n: usize = n.parse().map_err(|_| refused())?;
    let instance = match (fam, seed) {
        ("mq-random", Some(seed)) => corpus::random_mq_instance(n, seed, p, ORDER),
        // #1731: the planted family at half density, which over GF(2) is a uniform random system.
        ("mq-half", Some(seed)) if n > 0 => {
            corpus::dense_mq_shaped(n, equations.unwrap_or(2 * n), 500, seed, p, ORDER, true)
        }
        ("mq-dense", Some(seed)) => match equations {
            None => corpus::dense_mq_instance(n, seed, p, ORDER, true),
            Some(m) => corpus::dense_mq_shaped(n, m, 1000, seed, p, ORDER, true),
        },
        ("mq-dense-unplanted", Some(seed)) => match equations {
            None => corpus::dense_mq_instance(n, seed, p, ORDER, false),
            Some(m) => corpus::dense_mq_shaped(n, m, 1000, seed, p, ORDER, false),
        },
        (_, None) => match field {
            "goldilocks" => family::<Goldilocks>(name, fam, n, p),
            "wide64" => family::<Wide>(name, fam, n, p),
            "gf32003" => family::<Zp32003>(name, fam, n, p),
            "gf31" => family::<Zp31>(name, fam, n, p),
            "m31" => family::<Zp2147483647>(name, fam, n, p),
            "gf7681" => family::<PrimeFieldElement32<7681>>(name, fam, n, p),
            // #1296: Katsura-11 at the M35 panel's 64-bit prime, which its catalog does not hold.
            "w59" => family::<Zp18446744073709551557>(name, fam, n, p),
            // #1248's other fields are read through `--catalog` only.
            _ => None,
        }
        .ok_or_else(refused)?,
        _ => return Err(refused()),
    };
    Ok(Input {
        digest: instance.digest(),
        variables: instance.variables.clone(),
        generators: instance.system.clone(),
        transformation: instance.transformation.clone(),
    })
}

fn input(field: &str, name: &str) -> Input {
    held_out(field, name).unwrap_or_else(|| {
        if ["gf32003", "m31"].contains(&field) {
            ladder(field, name)
        } else {
            wide(field, name)
        }
    })
}

/// The frozen #738 catalog, compiled in: a path read at run time would embed the build directory,
/// and two archive builds of one commit would then differ by hash (#1021).
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");

/// A frozen #738 row, refused unless its canonical text still hashes to its digest.
fn wide(field: &str, name: &str) -> Input {
    let cases = Json::parse(WIDE_CATALOG).unwrap();
    let case = cases
        .items()
        .iter()
        .find(|c| {
            c.get("field").and_then(Json::as_str) == Some(field)
                && c.get("name").and_then(Json::as_str) == Some(name)
        })
        .unwrap_or_else(|| panic!("no frozen row {field}/{name}"));
    let text = |key| case.get(key).and_then(Json::as_str).unwrap().to_string();
    let strings = |key| -> Vec<String> {
        case.get(key)
            .unwrap()
            .items()
            .iter()
            .map(|s| s.as_str().unwrap().to_string())
            .collect()
    };
    let digest = text("digest");
    assert_eq!(sha256_hex(text("canonical").as_bytes()), digest);
    Input {
        digest,
        variables: strings("variables"),
        generators: strings("generators"),
        transformation: None,
    }
}

fn sig_statistics(s: &SigF4Statistics) -> Json {
    let size = |v: usize| Json::size(v);
    Json::object([
        ("batches", size(s.batches)),
        ("pairs_created", size(s.pairs_created)),
        ("pairs_singular", size(s.pairs_singular)),
        ("rejected_product", size(s.rejected_product)),
        ("rejected_koszul", size(s.rejected_koszul)),
        ("rejected_zero_row", size(s.rejected_zero_row)),
        ("rejected_rewrite", size(s.rejected_rewrite)),
        ("rejected_duplicate", size(s.rejected_duplicate)),
        ("targets", size(s.targets)),
        ("promoted_reducers", size(s.promoted_reducers)),
        ("reducer_rows", size(s.reducer_rows)),
        ("reductions_to_zero", size(s.reductions_to_zero)),
        ("zero_rows", size(s.zero_rows)),
        ("singular_rows", size(s.singular_rows)),
        ("rows_adding_no_rank", size(s.rows_adding_no_rank)),
        ("coefficient_products", Json::int(s.coefficient_products)),
        ("products_on_zero_rows", Json::int(s.products_on_zero_rows)),
        (
            "products_on_singular_rows",
            Json::int(s.products_on_singular_rows),
        ),
        ("max_matrix_rows", size(s.max_matrix_rows)),
        ("max_matrix_columns", size(s.max_matrix_columns)),
        ("elements_added", size(s.elements_added)),
        ("lead_ideal_stop", Json::Bool(s.lead_ideal_stop)),
        ("coprime_stop", Json::Bool(s.coprime_stop)),
        ("coprime_stop_checks", size(s.coprime_stop_checks)),
        ("coprime_stop_products", Json::int(s.coprime_stop_products)),
        ("lead_ideal_complete", Json::Bool(s.lead_ideal_complete)),
        (
            "lead_ideal_handoff_ms",
            Json::int(s.lead_ideal_handoff.as_millis() as u64),
        ),
        ("signature_basis_elements", size(s.signature_basis_elements)),
        ("dominated_at_birth", size(s.dominated_at_birth)),
        ("reduced_basis_elements", size(s.reduced_basis_elements)),
        ("interreduction_columns", size(s.interreduction_columns)),
        ("interreduction_nonzeros", size(s.interreduction_nonzeros)),
        (
            "interreduction_peak_nonzeros",
            size(s.interreduction_peak_nonzeros),
        ),
        ("syzygy_signatures", size(s.syzygy_signatures)),
        ("peak_pending", size(s.peak_pending)),
        ("signature_metadata_bytes", size(s.signature_metadata_bytes)),
        ("signature_basis_terms", size(s.signature_basis_terms)),
        (
            "signature_basis_term_bytes",
            size(s.signature_basis_term_bytes),
        ),
        ("bookkeeping_ns", Json::nanos(s.bookkeeping)),
        ("element_hashing_ns", Json::nanos(s.element_hashing)),
        ("bookkeeping_select_ns", Json::nanos(s.bookkeeping_select)),
        ("pair_work", pair_work(&s.pair_work)),
        ("symbolic_ns", Json::nanos(s.symbolic)),
        ("elimination_ns", Json::nanos(s.elimination)),
        ("interreduction_ns", Json::nanos(s.interreduction)),
        (
            "interreduction_in_columns",
            Json::Bool(s.interreduction_in_columns),
        ),
        ("interreduction_rows", size(s.interreduction_rows)),
        (
            "interreduction_products",
            Json::int(s.interreduction_products),
        ),
        ("total_ns", Json::nanos(s.total)),
        (
            "claim_announcement_waits",
            Json::int(s.claim_announcement_waits),
        ),
        ("claim_final_waits", Json::int(s.claim_final_waits)),
        (
            "claim_promotion_fallbacks",
            size(s.claim_promotion_fallbacks),
        ),
        ("claim_peak_live_bytes", size(s.claim_peak_live_bytes)),
        ("claim_peak_scratch_bytes", size(s.claim_peak_scratch_bytes)),
        ("claim_phase_a_ns", Json::nanos(s.claim_phase_a)),
        ("claim_cascade_ns", Json::nanos(s.claim_cascade)),
        #[cfg(feature = "research-reuse")]
        (
            "tail_store",
            Json::Array(s.tail_store.iter().map(|b| b.json()).collect()),
        ),
        #[cfg(feature = "research-sigf4-split")]
        ("split", split(&s.split)),
        #[cfg(feature = "research-sigf4-usage")]
        ("usage", usage(&s.usage)),
        #[cfg(feature = "research-run-test")]
        ("run_test", run_test_census(&s.run_test)),
        #[cfg(feature = "research-run-test")]
        ("run_test_cross", run_test_census(&s.run_test_cross)),
        #[cfg(feature = "research-run-test")]
        ("row_sketch", row_sketch_count(&s.row_sketch)),
        #[cfg(all(feature = "research-sigf4-usage", feature = "research-sigf4-split"))]
        ("dropped_census", dropped_census(&s.usage, &s.split)),
        #[cfg(all(feature = "research-sigf4-usage", feature = "research-sigf4-split"))]
        ("past_lead", past_lead(&s.usage, &s.split)),
    ])
}

/// #1292's second count: the elements dominated at birth by what plain reduction makes of them, per
/// batch degree. `engine_products` are what the run spent on those rows, joined by insertion index
/// as in [`dropped_census`], and `products` what the plain reduction past the lead takes.
#[cfg(all(feature = "research-sigf4-usage", feature = "research-sigf4-split"))]
fn past_lead(
    u: &zeebra::grobner::sigf4::usage::UsageReport,
    log: &zeebra::grobner::sigf4::SplitLog,
) -> Json {
    use std::collections::BTreeMap;
    use zeebra::grobner::sigf4::past_lead::Outcome;
    let Some(rows) = &u.past_lead else {
        return Json::Null;
    };
    assert_eq!(u.elements.len(), log.element_products.len());
    #[derive(Default)]
    struct Sum {
        elements: usize,
        engine_products: u64,
        products: u64,
        steps: u64,
        reducer_rows: u64,
        essential: usize,
        repeated: usize,
        ahead_batches: usize,
    }
    let mut sums: BTreeMap<(u64, &str), Sum> = BTreeMap::new();
    for r in rows {
        let e = &u.elements[r.element];
        let degree = u.batches.get(e.born).map_or(0, |b| b.degree);
        let name = match r.outcome {
            Outcome::Zero => "zero",
            Outcome::Redundant => "redundant",
            Outcome::New { .. } => "new",
            Outcome::Capped => "capped",
        };
        let s = sums.entry((degree, name)).or_default();
        s.elements += 1;
        s.engine_products += log.element_products[r.element];
        s.products += r.products;
        s.steps += r.steps;
        s.reducer_rows += e.reducer_rows;
        if let Outcome::New {
            essential,
            repeated,
            ahead,
        } = r.outcome
        {
            s.essential += usize::from(essential);
            s.repeated += usize::from(repeated);
            s.ahead_batches += ahead;
        }
    }
    Json::Array(
        sums.iter()
            .map(|(&(degree, outcome), s)| {
                Json::object([
                    ("degree", Json::int(degree)),
                    ("outcome", Json::string(outcome)),
                    ("elements", Json::size(s.elements)),
                    ("engine_products", Json::int(s.engine_products)),
                    ("products", Json::int(s.products)),
                    ("steps", Json::int(s.steps)),
                    ("reducer_rows", Json::int(s.reducer_rows)),
                    ("essential", Json::size(s.essential)),
                    ("repeated", Json::size(s.repeated)),
                    ("ahead_batches", Json::size(s.ahead_batches)),
                ])
            })
            .collect(),
    )
}

/// #1292's census of the signature-basis elements the reduced basis drops, by the degree of the
/// batch that made them: how many, what their rows cost, whether a lead already present dominated
/// them at birth, and how later batches used them. It joins the usage log to the split log's
/// per-element products by insertion index, and checks the join against the split log's own
/// dropped totals; `aligned` is false, with no census, if they disagree.
#[cfg(all(feature = "research-sigf4-usage", feature = "research-sigf4-split"))]
fn dropped_census(
    u: &zeebra::grobner::sigf4::usage::UsageReport,
    log: &zeebra::grobner::sigf4::SplitLog,
) -> Json {
    use std::collections::BTreeMap;
    let elements = &u.elements;
    let products = &log.element_products;
    let dropped = |i: usize| elements[i].dominated_from.is_some();
    let aligned = elements.len() == products.len() && {
        let count = (0..elements.len()).filter(|&i| dropped(i)).count();
        let cost: u64 = (0..elements.len())
            .filter(|&i| dropped(i))
            .map(|i| products[i])
            .sum();
        count == log.redundant_elements && cost == log.products_on_redundant_elements
    };
    if !aligned {
        return Json::object([
            ("aligned", Json::Bool(false)),
            ("usage_elements", Json::size(elements.len())),
            ("split_elements", Json::size(products.len())),
        ]);
    }

    #[derive(Default)]
    struct Row {
        elements: usize,
        dropped: usize,
        at_birth: usize,
        products_dropped: u64,
        products_dropped_at_birth: u64,
        products_kept: u64,
        terms_dropped: u64,
        reducer_rows_dropped: u64,
        reducer_rows_kept: u64,
        target_rows_dropped: u64,
        rows_after_dominated: u64,
        dropped_never_reducer: usize,
        products_dropped_never_reducer: u64,
        dropped_never_consulted: usize,
        products_dropped_never_consulted: u64,
        /// Batches from birth to domination, over the elements dominated after birth.
        lag_batches: usize,
    }
    let mut rows: BTreeMap<u64, Row> = BTreeMap::new();
    for (i, e) in elements.iter().enumerate() {
        let degree = u.batches.get(e.born).map_or(0, |b| b.degree);
        let row = rows.entry(degree).or_default();
        row.elements += 1;
        if !dropped(i) {
            row.products_kept += products[i];
            row.reducer_rows_kept += e.reducer_rows;
            continue;
        }
        row.dropped += 1;
        row.products_dropped += products[i];
        row.terms_dropped += e.terms as u64;
        row.reducer_rows_dropped += e.reducer_rows;
        row.target_rows_dropped += e.target_rows;
        row.rows_after_dominated += e.rows_after_dominated;
        match e.dominated_from {
            Some(at) if at == e.born => {
                row.at_birth += 1;
                row.products_dropped_at_birth += products[i];
            }
            Some(at) => row.lag_batches += at - e.born,
            None => {}
        }
        if e.reducer_rows == 0 {
            row.dropped_never_reducer += 1;
            row.products_dropped_never_reducer += products[i];
        }
        let consulted = e.reducer_rows + e.target_rows + e.partner_roles + e.rewriter_wins.get();
        if consulted == 0 {
            row.dropped_never_consulted += 1;
            row.products_dropped_never_consulted += products[i];
        }
    }
    let by_degree = rows.iter().map(|(&degree, r)| {
        Json::object([
            ("degree", Json::int(degree)),
            ("elements", Json::size(r.elements)),
            ("dropped", Json::size(r.dropped)),
            ("dropped_at_birth", Json::size(r.at_birth)),
            ("products_dropped", Json::int(r.products_dropped)),
            (
                "products_dropped_at_birth",
                Json::int(r.products_dropped_at_birth),
            ),
            ("products_kept", Json::int(r.products_kept)),
            ("terms_dropped", Json::int(r.terms_dropped)),
            ("reducer_rows_dropped", Json::int(r.reducer_rows_dropped)),
            ("reducer_rows_kept", Json::int(r.reducer_rows_kept)),
            ("target_rows_dropped", Json::int(r.target_rows_dropped)),
            ("rows_after_dominated", Json::int(r.rows_after_dominated)),
            ("dropped_never_reducer", Json::size(r.dropped_never_reducer)),
            (
                "products_dropped_never_reducer",
                Json::int(r.products_dropped_never_reducer),
            ),
            (
                "dropped_never_consulted",
                Json::size(r.dropped_never_consulted),
            ),
            (
                "products_dropped_never_consulted",
                Json::int(r.products_dropped_never_consulted),
            ),
            ("lag_batches", Json::size(r.lag_batches)),
        ])
    });
    Json::object([
        ("aligned", Json::Bool(true)),
        ("by_degree", Json::Array(by_degree.collect())),
    ])
}

/// #1296's census: the run's totals, then each batch.
#[cfg(feature = "research-run-test")]
fn run_test_census(batches: &[run_test::RunTestBatch]) -> Json {
    if batches.is_empty() {
        return Json::Null;
    }
    let mut total = run_test::RunTestBatch::default();
    for b in batches {
        total.add(b);
    }
    Json::object([
        ("total", total.json()),
        (
            "batches",
            Json::Array(batches.iter().map(|b| b.json()).collect()),
        ),
    ])
}

/// #1184 item 2's count: the run's totals, then each batch.
#[cfg(feature = "research-run-test")]
fn row_sketch_count(batches: &[zeebra::grobner::sigf4::row_sketch::RowSketchBatch]) -> Json {
    let Some(first) = batches.first() else {
        return Json::Null;
    };
    let mut total = first.clone();
    for b in &batches[1..] {
        total.add(b);
    }
    Json::object([
        ("total", total.json()),
        (
            "batches",
            Json::Array(batches.iter().map(|b| b.json()).collect()),
        ),
    ])
}

/// #1185: the criteria's and the syzygy store's work, counted.
fn pair_work(w: &PairWork) -> Json {
    let scan = |s: &ScanWork| {
        Json::object([
            ("calls", Json::int(s.calls)),
            ("masks", Json::int(s.masks)),
            ("divisibility", Json::int(s.divisibility)),
            ("hits", Json::int(s.hits)),
        ])
    };
    let insert = |i: &InsertWork| {
        Json::object([
            ("calls", Json::int(i.calls)),
            ("covering", scan(&i.covering)),
            ("sweep", scan(&i.sweep)),
            ("kept", Json::int(i.kept)),
            ("dropped", Json::int(i.dropped)),
        ])
    };
    Json::object([
        ("visited", Json::int(w.visited)),
        ("koszul", insert(&w.koszul)),
        ("koszul_skipped", Json::int(w.koszul_skipped)),
        ("zero_row", insert(&w.zero_row)),
        ("creation_queries", scan(&w.creation_queries)),
        ("selection_queries", scan(&w.selection_queries)),
        ("pushed", Json::int(w.pushed)),
        ("rewriter_calls", Json::int(w.rewriter_calls)),
        ("rewriter_scanned", Json::int(w.rewriter_scanned)),
        ("rewriter_divisibility", Json::int(w.rewriter_divisibility)),
    ])
}

/// #936: which signature-basis elements were consulted, and how; the syzygy-store replay.
#[cfg(feature = "research-sigf4-usage")]
fn usage(u: &zeebra::grobner::sigf4::usage::UsageReport) -> Json {
    use zeebra::grobner::sigf4::usage::ElementUse;
    let count =
        |f: &dyn Fn(&ElementUse) -> bool| Json::size(u.elements.iter().filter(|e| f(e)).count());
    let sum = |f: &dyn Fn(&ElementUse) -> u64| Json::int(u.elements.iter().map(f).sum::<u64>());
    let essential = |e: &ElementUse| e.dominated_from.is_none();
    let terms_read = |e: &ElementUse| e.reducer_rows + e.target_rows > 0;
    let consulted =
        |e: &ElementUse| terms_read(e) || e.partner_roles > 0 || e.rewriter_wins.get() > 0;
    let r = &u.replay;
    let batches = u.batches.iter().map(|b| {
        Json::object([
            ("degree", Json::int(b.degree)),
            ("targets", Json::size(b.targets)),
            ("elements_added", Json::size(b.elements_added)),
            ("essential_added", Json::size(b.essential_added)),
            ("essential_targets", Json::size(b.essential_targets)),
            ("select_ns", Json::nanos(b.select)),
            ("insert_ns", Json::nanos(b.insert)),
            ("symbolic_ns", Json::nanos(b.symbolic)),
            ("elimination_ns", Json::nanos(b.elimination)),
        ])
    });
    Json::object([
        ("elements", Json::size(u.elements.len())),
        ("essential", count(&essential)),
        ("dominated", count(&|e| !essential(e))),
        (
            "dominated_at_birth",
            count(&|e| e.dominated_from == Some(e.born)),
        ),
        ("never_consulted", count(&|e| !consulted(e))),
        ("terms_read", count(&terms_read)),
        (
            "dominated_terms_read_after",
            count(&|e| e.rows_after_dominated > 0),
        ),
        (
            "dominated_rewriter_won",
            count(&|e| !essential(e) && e.rewriter_wins.get() > 0),
        ),
        (
            "dominated_partner",
            count(&|e| !essential(e) && e.partner_roles > 0),
        ),
        ("reducer_rows", sum(&|e| e.reducer_rows)),
        (
            "reducer_rows_dominated",
            sum(&|e| if essential(e) { 0 } else { e.reducer_rows }),
        ),
        ("target_rows", sum(&|e| e.target_rows)),
        (
            "target_rows_dominated",
            sum(&|e| if essential(e) { 0 } else { e.target_rows }),
        ),
        ("rows_after_dominated", sum(&|e| e.rows_after_dominated)),
        ("partner_roles", sum(&|e| e.partner_roles)),
        ("rewriter_wins", sum(&|e| e.rewriter_wins.get())),
        ("terms", sum(&|e| e.terms as u64)),
        (
            "terms_dominated",
            sum(&|e| if essential(e) { 0 } else { e.terms as u64 }),
        ),
        (
            "terms_dominated_never_read_after",
            sum(&|e| {
                if !essential(e) && e.rows_after_dominated == 0 {
                    e.terms as u64
                } else {
                    0
                }
            }),
        ),
        ("rewriter_calls", Json::int(u.rewriter_calls.get())),
        ("rewriter_scanned", Json::int(u.rewriter_scanned.get())),
        ("rewriter_divisible", Json::int(u.rewriter_divisible.get())),
        ("reducer_lookups", Json::int(u.reducer_lookups)),
        ("reducer_scanned", Json::int(u.reducer_scanned)),
        ("minimal_selection_ns", Json::nanos(u.minimal_selection)),
        ("minimal_elements", Json::size(u.minimal_elements)),
        ("store_koszul_inserts", Json::size(r.koszul_inserts)),
        ("store_zero_row_inserts", Json::size(r.zero_row_inserts)),
        ("store_queries", Json::size(r.queries)),
        ("store_koszul_hits", Json::size(r.koszul_hits)),
        ("store_koszul_hits_equal", Json::size(r.koszul_hits_equal)),
        ("store_koszul_hits_lost", Json::size(r.koszul_hits_lost)),
        ("store_replay_full_ns", Json::nanos(r.full)),
        (
            "store_replay_without_koszul_ns",
            Json::nanos(r.without_koszul),
        ),
        ("store_koszul_skippable", Json::size(r.koszul_skippable)),
        ("store_replay_skip_covered_ns", Json::nanos(r.skip_covered)),
        ("batches", Json::Array(batches.collect())),
        (
            "early_stop",
            u.early_stop.as_ref().map_or(Json::Null, early_stop),
        ),
    ])
}

/// #946: each finished degree's stopping criteria and their price.
#[cfg(feature = "research-sigf4-usage")]
fn early_stop(census: &zeebra::grobner::sigf4::early_stop::EarlyStop) -> Json {
    use zeebra::grobner::sigf4::early_stop::{Obligations, SideCheck};
    let obligations = |o: &Obligations| {
        Json::object([
            ("pairs", Json::int(o.pairs)),
            ("lcms", Json::int(o.lcms)),
            ("uncertified", Json::int(o.uncertified)),
            ("uncertified_lcms", Json::int(o.uncertified_lcms)),
            ("examined_lcms", Json::int(o.examined_lcms)),
            ("chain_bound", Json::int(o.chain_bound)),
            ("lcm_bound", Json::int(o.lcm_bound)),
            ("open", Json::size(o.open.len())),
        ])
    };
    let side = |s: &SideCheck| {
        Json::object([
            ("s_polynomials", Json::size(s.s_polynomials)),
            ("inputs", Json::size(s.inputs)),
            ("nonzero", Json::size(s.nonzero)),
            ("products", Json::int(s.products)),
            ("steps", Json::int(s.steps)),
            ("capped", Json::Bool(s.capped)),
        ])
    };
    let degrees = census.degrees.iter().map(|d| {
        Json::object([
            ("degree", Json::int(d.degree)),
            ("batches", Json::size(d.batches)),
            ("elements", Json::size(d.elements)),
            ("essential", Json::size(d.essential)),
            ("leads_complete", Json::Bool(d.leads_complete)),
            ("obligations", obligations(&d.obligations)),
            ("side", d.side.as_ref().map_or(Json::Null, side)),
        ])
    });
    Json::object([
        ("degrees", Json::Array(degrees.collect())),
        ("plain", obligations(&census.plain)),
        ("plain_check", side(&census.plain_check)),
    ])
}

/// #901: per-batch reducer-block / cascade split and the engine's glue clocks.
#[cfg(feature = "research-sigf4-split")]
fn split(log: &zeebra::grobner::sigf4::SplitLog) -> Json {
    let batches = log.batches.iter().map(|b| {
        Json::object([
            ("targets", Json::size(b.targets)),
            ("reducers", Json::size(b.reducers)),
            ("columns", Json::size(b.columns)),
            ("entries", Json::int(b.entries)),
            ("setup_ns", Json::nanos(b.setup)),
            ("parallel_pass_ns", Json::nanos(b.parallel_pass)),
            ("serial_pass_ns", Json::nanos(b.serial_pass)),
            ("parallel_products", Json::int(b.parallel_products)),
            (
                "serial_reducer_products",
                Json::int(b.serial_reducer_products),
            ),
            ("cascade_products", Json::int(b.cascade_products)),
            ("cascading_targets", Json::size(b.cascading_targets)),
        ])
    });
    let symbolic = &log.symbolic;
    let sum = |f: fn(&zeebra::grobner::sigf4::SymbolicSplit) -> Duration| -> Duration {
        symbolic.iter().map(f).sum()
    };
    // Time-weighted over batches, each batch at the mean of its before and after readings.
    let read: Vec<(f64, f64)> = symbolic
        .iter()
        .filter_map(|b| {
            let khz = (b.khz_before? + b.khz_after?) as f64 / 2.0;
            Some((khz, b.total.as_secs_f64()))
        })
        .collect();
    let weight: f64 = read.iter().map(|r| r.1).sum();
    let khz = read.iter().map(|r| r.0 * r.1).sum::<f64>() / weight;
    let mut cpus: Vec<usize> = symbolic.iter().filter_map(|b| b.cpu).collect();
    cpus.sort_unstable();
    cpus.dedup();
    let symbolic = Json::object([
        ("total_ns", Json::nanos(sum(|b| b.total))),
        ("reducer_search_ns", Json::nanos(sum(|b| b.reducer_search))),
        ("multiply_ns", Json::nanos(sum(|b| b.multiply))),
        ("interning_ns", Json::nanos(sum(|b| b.interning))),
        ("column_sort_ns", Json::nanos(sum(|b| b.column_sort))),
        (
            "searches",
            Json::int(symbolic.iter().map(|b| b.searches).sum::<u64>()),
        ),
        (
            "terms",
            Json::int(symbolic.iter().map(|b| b.terms).sum::<u64>()),
        ),
        (
            "khz_weighted",
            if weight > 0.0 {
                Json::int(khz as u64)
            } else {
                Json::Null
            },
        ),
        (
            "cpus",
            Json::Array(cpus.into_iter().map(Json::size).collect()),
        ),
    ]);
    Json::object([
        ("symbolic", symbolic),
        ("inputs_ns", Json::nanos(log.inputs)),
        ("materialize_ns", Json::nanos(log.materialize)),
        ("drop_ns", Json::nanos(log.drop)),
        ("minimal_selection_ns", Json::nanos(log.minimal_selection)),
        ("redundant_elements", Json::size(log.redundant_elements)),
        (
            "products_on_redundant_elements",
            Json::int(log.products_on_redundant_elements),
        ),
        (
            "products_on_kept_elements",
            Json::int(log.products_on_kept_elements),
        ),
        ("batches", Json::Array(batches.collect())),
    ])
}

#[cfg(feature = "research-work")]
fn discovery(report: &zeebra::linalg::work::WorkReport) -> Json {
    let (mut forward, mut backward, mut zero_rows, mut zero_products) = (0u64, 0u64, 0u64, 0u64);
    for b in &report.batches {
        forward += b.forward.coefficient_products as u64;
        backward += b.backward.coefficient_products as u64;
        for r in &b.discovery {
            if r.completed && r.pivot_column.is_none() {
                zero_rows += 1;
                zero_products += (r.inherited_products + r.discovered_products) as u64;
            }
        }
    }
    Json::object([
        ("forward_products", Json::int(forward)),
        ("backward_products", Json::int(backward)),
        ("zero_rows", Json::int(zero_rows)),
        ("products_on_zero_rows", Json::int(zero_products)),
    ])
}

/// #1033's matrix capture: each `--batches` index as the shipping F4 built it, before elimination,
/// written in the `macaulay::io` archive format to `DIR/<field>__<name>__b<index>.zmat`. Each
/// capture stops the run after constructing its matrix.
fn capture<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    digest: &str,
    dir: &str,
    args: &Args,
) -> Json {
    use zeebra::grobner::f4::{
        macaulay::io::write_matrix,
        matrix_corpus::{capture_matrix, BatchSelector},
    };
    std::fs::create_dir_all(dir).expect("capture directory");
    let options = f4_options(args);
    let captured = args.batches.iter().map(|&index| {
        let c = capture_matrix(
            "dense",
            system,
            args.order,
            &options,
            BatchSelector::Prefix(index),
        )
        .unwrap_or_else(|e| panic!("batch {index}: {e:?}"));
        let path = format!("{dir}/{}__{}__b{index}.zmat", args.field, args.name);
        let mut bytes = Vec::new();
        write_matrix(&mut bytes, &c.matrix).expect("in-memory write");
        std::fs::write(&path, &bytes).expect("matrix file");
        let f = &c.fingerprint;
        Json::object([
            ("batch", Json::size(f.batch_index)),
            ("rows", Json::size(f.rows)),
            ("columns", Json::size(f.columns)),
            ("reducer_rows", Json::size(f.reducer_rows)),
            ("nonzeros", Json::size(f.nonzeros)),
            ("fingerprint", Json::string(&f.digest)),
            ("path", Json::string(&path)),
            ("file_sha256", Json::string(sha256_hex(&bytes))),
            ("file_bytes", Json::size(bytes.len())),
        ])
    });
    Json::object([
        ("field", Json::string(&args.field)),
        ("name", Json::string(&args.name)),
        ("input_digest", Json::string(digest)),
        ("captures", Json::Array(captured.collect())),
    ])
}

/// #1033's density trace: forward products on rows at least 25/50/75% dense, over all batches and
/// for the batches carrying the most forward products, with the summed trace.
#[cfg(feature = "research-work")]
fn density(report: &zeebra::linalg::work::WorkReport) -> Json {
    use zeebra::linalg::work::{DensityTrace, DENSITY_BUCKETS};
    let at_least = |b: &[usize]| {
        let total: usize = b.iter().sum();
        Json::Array(
            [5, 10, 15]
                .iter()
                .map(|&from| {
                    let above: usize = b[from..].iter().sum();
                    let share = if total == 0 {
                        0.0
                    } else {
                        above as f64 / total as f64
                    };
                    Json::string(format!("{share:.4}"))
                })
                .collect(),
        )
    };
    let summary = |t: &DensityTrace| {
        Json::object([
            ("thresholds", Json::string("0.25,0.50,0.75")),
            ("span_share_at_least", at_least(&t.products_by_span)),
            ("width_share_at_least", at_least(&t.products_by_width)),
        ])
    };
    // The signature engine opens no F4 batch scope, so its products land outside any batch.
    let mut total = report.outside_batch.forward_density.clone();
    for b in &report.batches {
        total.accumulate(&b.forward_density);
    }
    let mut largest: Vec<_> = report.batches.iter().enumerate().collect();
    largest.sort_by_key(|(_, b)| std::cmp::Reverse(b.forward.coefficient_products));
    let batches = largest.iter().take(3).map(|(i, b)| {
        Json::object([
            ("batch", Json::size(*i)),
            ("degree", Json::int(b.degree)),
            ("rows", Json::size(b.rows)),
            ("columns", Json::size(b.columns)),
            ("reducer_rows", Json::size(b.reducer_rows)),
            ("initial_entries", Json::size(b.initial_entries)),
            (
                "forward_products",
                Json::size(b.forward.coefficient_products),
            ),
            ("summary", summary(&b.forward_density)),
            ("trace", b.forward_density.json()),
        ])
    });
    debug_assert_eq!(total.products_by_span.len(), DENSITY_BUCKETS);
    Json::object([
        (
            "forward_products",
            Json::size(
                report
                    .batches
                    .iter()
                    .map(|b| b.forward.coefficient_products)
                    .sum::<usize>()
                    + report.outside_batch.forward.coefficient_products,
            ),
        ),
        (
            "traced_products",
            Json::size(total.products_by_span.iter().sum()),
        ),
        ("summary", summary(&total)),
        ("trace", total.json()),
        ("largest_batches", Json::Array(batches.collect())),
    ])
}

#[cfg(feature = "research-sigf4-replay")]
fn basis_sha256<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    names: &[&str; N],
) -> String {
    let mut text: Vec<_> = basis
        .iter()
        .map(|p| polynomial_to_string(p, names, ORDER))
        .collect();
    text.sort();
    sha256_hex(text.join("\n").as_bytes())
}

#[cfg(feature = "research-sigf4-replay")]
mod cascade {
    use super::*;
    use zeebra::grobner::sigf4::replay::{ceiling, record, BatchRecord, SCHEDULES};

    /// Every count the plan's validation names; timings excluded.
    fn algebraic(s: &SigF4Statistics) -> Vec<u64> {
        let counts = [
            s.batches,
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.singular_rows,
            s.elements_added,
            s.signature_basis_elements,
            s.reduced_basis_elements,
            s.syzygy_signatures,
        ];
        counts
            .iter()
            .map(|&v| v as u64)
            .chain([
                s.coefficient_products,
                s.products_on_zero_rows,
                s.products_on_singular_rows,
            ])
            .collect()
    }

    fn batch(r: &BatchRecord) -> Json {
        let int = |v: u64| Json::int(v);
        let size = |v: usize| Json::size(v);
        Json::object([
            ("columns", size(r.columns)),
            ("targets", size(r.targets)),
            ("zero_targets", size(r.zero_targets)),
            ("reducer_steps", int(r.reducer_steps)),
            ("target_steps", int(r.target_steps)),
            ("surviving", int(r.surviving)),
            ("shadowed", int(r.shadowed)),
            ("phase_a", int(r.phase_a)),
            ("max_phase_a", int(r.max_phase_a)),
            ("cascade", int(r.cascade)),
            ("max_target", int(r.max_target)),
            ("dependent_targets", size(r.dependent_targets)),
            ("edges", size(r.edges)),
            ("depth", size(r.depth)),
            ("width", size(r.width)),
            ("cp_dag", int(r.critical[0])),
            ("cp_frontier", int(r.critical[1])),
            ("cp_claim", int(r.critical[2])),
            ("would_displace", int(r.would_displace)),
            ("displaced_suffix", int(r.displaced_suffix)),
        ])
    }

    fn ratio(x: f64) -> Json {
        Json::string(format!("{x:.3}"))
    }

    /// Ceilings at 4/8/16 workers against design 1's products, per arm and schedule.
    fn ceilings(d1: &[BatchRecord], d2: &[BatchRecord]) -> Json {
        let base: u64 = d1.iter().map(BatchRecord::work).sum();
        let d2_work: u64 = d2.iter().map(BatchRecord::work).sum();
        let mut rows = Vec::new();
        for workers in [4, 8, 16] {
            let mut row = |arm: &str, schedule: &str, records: &[BatchRecord], s, work: u64| {
                let (bound, greedy) = ceiling(records, base, s, workers);
                rows.push(Json::object([
                    ("workers", Json::size(workers)),
                    ("arm", Json::string(arm)),
                    ("schedule", Json::string(schedule)),
                    ("ceiling", ratio(bound)),
                    ("greedy", ratio(greedy)),
                    ("products_ratio", ratio(work as f64 / base as f64)),
                ]));
            };
            for s in SCHEDULES {
                row("exact", s.name(), d1, Some(s), base);
                row("prereduce", s.name(), d2, Some(s), d2_work);
            }
            row("prereduce", "serial-cascade", d2, None, d2_work);
        }
        Json::Array(rows)
    }

    pub(super) fn report<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        names: &[&str; N],
        digest: &str,
        args: &Args,
    ) -> Json {
        let options = |workers| {
            (SigF4Options::default()).configured(|options| {
                options.max_wall_time = Some(args.wall);
                options.workers = workers;
            })
        };
        let (plain, plain_stats) = sig_f4_reported(system, ORDER, &options(1));
        let ((d1, d1_stats), d1_records) = record(|| sig_f4_reported(system, ORDER, &options(1)));
        let ((d2, d2_stats), d2_records) =
            record(|| sig_f4_reported(system, ORDER, &options(args.workers)));
        let (plain, d1, d2) = (
            plain.expect("design 1 finishes"),
            d1.expect("recorded design 1 finishes"),
            d2.expect("recorded design 2 finishes"),
        );
        let digest_of = |b: &[MultivariatePolynomial<N, F>]| basis_sha256(b, names);
        assert_eq!(
            algebraic(&d1_stats),
            algebraic(&plain_stats),
            "recording moved an algebraic quantity"
        );
        assert_eq!(
            digest_of(&d1),
            digest_of(&plain),
            "recording moved the basis"
        );
        assert_eq!(
            digest_of(&d2),
            digest_of(&plain),
            "design 2 moved the basis"
        );
        let all = |records: &[BatchRecord]| Json::Array(records.iter().map(batch).collect());
        Json::object([
            ("field", Json::string(&args.field)),
            ("name", Json::string(&args.name)),
            ("digest", Json::string(digest)),
            ("design2_workers", Json::size(args.workers)),
            ("basis_sha256", Json::string(digest_of(&plain))),
            ("replay_invariant", Json::Bool(true)),
            ("design1_statistics", sig_statistics(&plain_stats)),
            ("design2_statistics", sig_statistics(&d2_stats)),
            ("ceilings", ceilings(&d1_records, &d2_records)),
            ("design1_batches", all(&d1_records)),
            ("design2_batches", all(&d2_records)),
        ])
    }
}

/// #933: every batch's symbolic closure replayed at 1/4/8/16 workers beside the engine's own.
#[cfg(feature = "research-sigf4-replay")]
mod closure {
    use super::*;
    use zeebra::grobner::sigf4::symbolic_replay::{record, SymbolicRecord};

    fn batch(r: &SymbolicRecord) -> Json {
        let runs = r.runs.iter().map(|run| {
            Json::object([
                ("workers", Json::size(run.workers)),
                ("total_ns", Json::int(run.total)),
                ("scan_ns", Json::int(run.scan)),
                ("merge_ns", Json::int(run.merge)),
                ("sort_ns", Json::int(run.sort)),
            ])
        });
        Json::object([
            ("targets", Json::size(r.targets)),
            ("rows", Json::size(r.rows)),
            ("columns", Json::size(r.columns)),
            ("serial_ns", Json::int(r.serial_ns)),
            ("lookup_ns", Json::int(r.census.lookup_ns)),
            (
                "levels",
                Json::Array(r.levels.iter().map(|&n| Json::size(n)).collect()),
            ),
            ("runs", Json::Array(runs.collect())),
        ])
    }

    pub(super) fn report<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        names: &[&str; N],
        digest: &str,
        args: &Args,
    ) -> Json {
        // The replay reads full terms off its own threads.
        let options = (SigF4Options::default()).configured(|options| {
            options.tuning = zeebra::grobner::SignatureTuning {
                id_terms: false,
                ..(SigF4Options::default()).tuning
            };
            options.max_wall_time = Some(args.wall);
            options.workers = args.workers;
            options.parallel_cascade = args.claim;
        });
        let (plain, plain_stats) = sig_f4_reported(system, ORDER, &options);
        let ((recorded, stats), records) = record(args.min_frontier, || {
            sig_f4_reported(system, ORDER, &options)
        });
        let digest_of = |b: Result<Vec<MultivariatePolynomial<N, F>>, _>| {
            basis_sha256(&b.expect("the engine finishes"), names)
        };
        let basis = digest_of(plain);
        assert_eq!(digest_of(recorded), basis, "recording moved the basis");
        let census = |f: fn(&SymbolicRecord) -> u64| Json::int(records.iter().map(f).sum::<u64>());
        Json::object([
            ("field", Json::string(&args.field)),
            ("name", Json::string(&args.name)),
            ("digest", Json::string(digest)),
            ("engine_workers", Json::size(args.workers)),
            ("claim", Json::Bool(args.claim)),
            ("min_frontier", Json::size(args.min_frontier)),
            ("basis_sha256", Json::string(basis)),
            ("plain_statistics", sig_statistics(&plain_stats)),
            ("recorded_symbolic_ns", Json::nanos(stats.symbolic)),
            ("lookup_ns", census(|r| r.census.lookup_ns)),
            ("cache_current", census(|r| r.census.cache_current)),
            ("cache_stale", census(|r| r.census.cache_stale)),
            ("cache_missing", census(|r| r.census.cache_missing)),
            ("elements_scanned", census(|r| r.census.elements_scanned)),
            ("batches", Json::Array(records.iter().map(batch).collect())),
        ])
    }
}

/// The basis from an engine independent of Zeebra's: Singular through its adapter, the pinned
/// groebner-rs driver, or the naive Buchberger reference in-process. External answers are parsed back and
/// made monic, so the digest is computed exactly as for Zeebra's own bases.
fn reference<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    input: &Input,
    args: &Args,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    if args.engine == "reference" {
        return Ok(buchberger_reference(system, args.order));
    }
    let modulus = modulus(&args.field);
    let names: [&str; N] = std::array::from_fn(|i| input.variables[i].as_str());
    let instance = Instance::new(
        &args.name,
        args.name.split('-').next().unwrap_or("row"),
        FieldSpec::prime(modulus),
        input.variables.clone(),
        system
            .iter()
            .map(|p| polynomial_to_string(p, &names, args.order))
            .collect(),
        args.order,
    );
    let scratch = std::path::PathBuf::from(std::env::var("TMPDIR").map_err(|_| "set TMPDIR")?)
        .join(format!("sig-f4-study-{}", std::process::id()));
    let texts: Vec<String> = if args.engine == "singular" {
        let mut solver = SingularSolver::with_binary("Singular", &scratch, args.wall)
            .map_err(|e| format!("{e:?}"))?;
        let limits = Limits::wall(args.wall).with_workers(args.workers);
        let report = solver.run(&instance, Task::ReducedGrobnerBasis, &limits);
        let answer = report
            .status
            .answer()
            .ok_or_else(|| format!("{:?}", report.status))?;
        answer.basis.clone().ok_or("no basis in the answer")?
    } else {
        groebner_rs(&instance, modulus, args, &scratch)?
    };
    let _ = std::fs::remove_dir_all(&scratch);
    texts
        .iter()
        .map(|text| {
            let p = MultivariatePolynomial::<N, F>::parse(text, names)
                .map_err(|e| format!("{text}: {e}"))?;
            Ok(p.scale(&p.leading_coefficient(args.order).inverse()))
        })
        .collect()
}

/// The pinned groebner-rs driver (`$ZEEBRA_GROEBNER_RS_DRIVER`) through its JSON contract 2 directly:
/// the adapter would also verify against Zeebra, which needs built-in widths these fields lack, and
/// the comparison here is the digest.
fn groebner_rs(
    instance: &Instance,
    modulus: u64,
    args: &Args,
    scratch: &std::path::Path,
) -> Result<Vec<String>, String> {
    let quoted = |list: &[String]| {
        list.iter()
            .map(|s| format!("\"{s}\""))
            .collect::<Vec<_>>()
            .join(",")
    };
    let order = if args.order == MonomialOrder::GradedLexicographic {
        "grlex"
    } else {
        "grevlex"
    };
    let request = format!(
        "{{\"variables\":[{}],\"modulus\":{modulus},\"order\":\"{order}\",\"workers\":{},\"generators\":[{}]}}",
        quoted(&instance.variables),
        args.workers,
        quoted(&instance.system)
    );
    std::fs::create_dir_all(scratch).map_err(|e| e.to_string())?;
    let path = scratch.join("groebner-rs.json");
    std::fs::write(&path, request).map_err(|e| e.to_string())?;
    let driver =
        std::env::var("ZEEBRA_GROEBNER_RS_DRIVER").unwrap_or_else(|_| "groebner-rs-driver".into());
    let output = std::process::Command::new(driver)
        .arg(&path)
        .output()
        .map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    let json = Json::parse(&String::from_utf8_lossy(&output.stdout)).map_err(|e| e.to_string())?;
    json.get("basis")
        .ok_or("no basis in the driver's output")?
        .items()
        .iter()
        .map(|t| {
            t.as_str()
                .map(str::to_string)
                .ok_or("a basis entry is not text".into())
        })
        .collect()
}

/// The most threads alive in this process at once during the solve, besides the main thread and
/// the sampler, read from `/proc/self/task` every 50 µs (#941's worker discipline check). A lower
/// bound: a thread that lives less than one interval can be missed.
struct ThreadSampler {
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    handle: std::thread::JoinHandle<usize>,
}

impl ThreadSampler {
    fn start() -> Self {
        use std::sync::atomic::Ordering;
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let flag = stop.clone();
        let handle = std::thread::spawn(move || {
            let mut peak = 0;
            while !flag.load(Ordering::Relaxed) {
                if let Ok(tasks) = std::fs::read_dir("/proc/self/task") {
                    peak = peak.max(tasks.count());
                }
                std::thread::sleep(Duration::from_micros(50));
            }
            peak.saturating_sub(2)
        });
        Self { stop, handle }
    }

    fn finish(self) -> usize {
        self.stop.store(true, std::sync::atomic::Ordering::Relaxed);
        self.handle.join().expect("sampler")
    }
}

fn run<const N: usize, F: FiniteField>(input: Input, args: &Args) -> Json {
    let names: [&str; N] = std::array::from_fn(|i| input.variables[i].as_str());
    let mut system: Vec<MultivariatePolynomial<N, F>> = input
        .generators
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).expect("generator parses"))
        .collect();
    if args.reverse {
        system.reverse();
    }
    if args.symbolic {
        #[cfg(feature = "research-sigf4-replay")]
        return closure::report(&system, &names, &input.digest, args);
        #[cfg(not(feature = "research-sigf4-replay"))]
        panic!("--symbolic-replay requires --features research-sigf4-replay");
    }
    if let Some(dir) = &args.capture {
        return capture(&system, &input.digest, dir, args);
    }
    if args.replay {
        #[cfg(feature = "research-sigf4-replay")]
        return cascade::report(&system, &names, &input.digest, args);
        #[cfg(not(feature = "research-sigf4-replay"))]
        panic!("--replay requires --features research-sigf4-replay");
    }
    // `--repeat k` (#934): k solves in one process, the last one reported; `calls_ns` keeps every
    // call's time, the first of them cold.
    let mut calls = Vec::with_capacity(args.repeat);
    let solve = || {
        if args.engine == "adaptive" {
            let options = (f4_options(args)).configured(|options| {
                options.reduction = F4Reduction {
                    graded_engine: GradedEngine::Adaptive,
                    ..f4_options(args).reduction
                };
            });
            let (result, stats) = f4_reported(&system, args.order, &options);
            let route = stats.graded_route.as_ref();
            let summary = Json::object([
                (
                    "route",
                    Json::string(format!("{:?}", route.map(|r| &r.route))),
                ),
                (
                    "dispatch_ns",
                    route.map_or(Json::Null, |r| Json::nanos(r.dispatch)),
                ),
                ("team", route.map_or(Json::Null, |r| Json::size(r.workers))),
                (
                    "cascade",
                    Json::string(format!("{:?}", route.and_then(|r| r.cascade))),
                ),
                ("batches", Json::size(stats.batches)),
                ("elements_added", Json::size(stats.elements_added)),
                ("max_matrix_rows", Json::size(stats.max_matrix_rows)),
                ("max_matrix_columns", Json::size(stats.max_matrix_columns)),
            ]);
            (result.map_err(|e| e.to_string()), summary, Json::Null)
        } else if REFERENCES.contains(&args.engine.as_str()) {
            (reference(&system, &input, args), Json::Null, Json::Null)
        } else if args.engine == "entry" {
            let (result, report) = f4_signature_reported(&system, args.order, &f4_options(args));
            let summary = Json::object([
                ("route", Json::string(format!("{:?}", report.route))),
                ("dispatch_ns", Json::nanos(report.dispatch)),
                ("variables", Json::size(report.features.variables)),
                (
                    "min_nonlinear_degree",
                    Json::int(report.features.min_nonlinear_degree),
                ),
                ("max_degree", Json::int(report.features.max_degree)),
                ("terms", Json::size(report.features.terms)),
                ("monomials", Json::int(report.features.monomials)),
                ("field_bits", Json::int(report.features.field_bits)),
                ("max_workers", Json::size(report.features.workers)),
                ("team", Json::size(report.workers)),
                ("cascade", Json::string(format!("{:?}", report.cascade))),
            ]);
            (result.map_err(|e| e.to_string()), summary, Json::Null)
        } else if args.engine == "sigf4" {
            let options = (SigF4Options::default()).configured(|options| {
                options.tuning = zeebra::grobner::SignatureTuning {
                    // Graded-lex is opt-in on the engine (#961); this arm studies it directly.
                    allow_graded_lex: args.order == MonomialOrder::GradedLexicographic,
                    prime31_lane: args.lane,
                    prime31_lane_min_reuse: args.lane_min_reuse.map_or(0, |n| n as u32),
                    id_terms: args.id_terms,
                    coprime_stop: args.coprime_stop,
                    syzygy_levels: args.syzygy_levels,
                    interreduction_lane: args.interreduction_lane,
                    ..(SigF4Options::default()).tuning
                };
                options.max_wall_time = Some(args.wall);
                options.workers = args.workers;
                options.parallel_cascade = args.claim;
                options.small_prime_lane = args.lane;
                options.max_live_bytes = args
                    .live_gib
                    .map(|gib| gib << 30)
                    .or(SigF4Options::default().max_live_bytes);
                options.max_matrix_rows = args
                    .matrix_side
                    .unwrap_or(SigF4Options::default().max_matrix_rows);
                options.max_matrix_columns = args
                    .matrix_side
                    .unwrap_or(SigF4Options::default().max_matrix_columns);
                options.research.interreduction_live_entries = args
                    .interreduction_live_gib
                    .map(|gib| (gib << 30) / F4Options::bytes_per_entry::<F>());
                #[cfg(feature = "research-reuse")]
                {
                    options.research.tail_store_census = args.tail_store;
                }
                #[cfg(feature = "research-sigf4-variants")]
                {
                    options.research.variant = variant(args);
                }
                #[cfg(feature = "research-run-test")]
                {
                    options.research.run_test = args
                        .run_test
                        .then(|| run_test::combinations(modulus(&args.field)))
                        .flatten();
                    options.research.row_sketch = args.row_sketch;
                }
                #[cfg(feature = "research-sigf4-usage")]
                {
                    options.research.early_stop = args.early_stop;
                    options.research.past_lead = args.past_lead;
                }
            });
            #[cfg(not(feature = "research-sigf4-usage"))]
            assert!(
                args.early_stop.is_none(),
                "--early-stop requires research-sigf4-usage"
            );
            #[cfg(not(all(feature = "research-sigf4-usage", feature = "research-sigf4-split")))]
            assert!(
                args.past_lead.is_none(),
                "--past-lead requires research-sigf4-usage and research-sigf4-split"
            );
            #[cfg(not(feature = "research-run-test"))]
            assert!(
                !args.run_test && !args.row_sketch,
                "--run-test and --row-sketch require research-run-test"
            );
            #[cfg(not(feature = "research-sigf4-variants"))]
            assert!(
                args.module == "schreyer" && args.rewrite == "ratio",
                "--module and --rewrite require research-sigf4-variants"
            );
            let solve = || sig_f4_reported(&system, args.order, &options);
            #[cfg(feature = "research-work")]
            let ((result, stats), work) = if args.density {
                let (r, w) = zeebra::linalg::work::measure(solve);
                (r, density(&w))
            } else {
                (solve(), Json::Null)
            };
            #[cfg(not(feature = "research-work"))]
            let ((result, stats), work) = {
                assert!(!args.density, "--density requires research-work");
                (solve(), Json::Null)
            };
            (
                result.map_err(|e| e.to_string()),
                sig_statistics(&stats),
                work,
            )
        } else {
            let options = f4_options(args);
            let solve = || f4_reported(&system, args.order, &options);
            #[cfg(feature = "research-work")]
            let ((result, stats), work) = if args.discovery {
                let (r, w) = zeebra::linalg::work::measure_discovery(solve);
                (r, discovery(&w))
            } else if args.density {
                let (r, w) = zeebra::linalg::work::measure(solve);
                (r, density(&w))
            } else {
                (solve(), Json::Null)
            };
            #[cfg(not(feature = "research-work"))]
            let ((result, stats), work) = {
                assert!(!args.discovery, "--discovery requires research-work");
                assert!(!args.density, "--density requires research-work");
                (solve(), Json::Null)
            };
            let summary = Json::object([
                ("batches", Json::size(stats.batches)),
                ("pairs_reduced", Json::size(stats.pairs_reduced)),
                ("zero_rows", Json::size(stats.zero_rows)),
                ("elements_added", Json::size(stats.elements_added)),
                ("max_matrix_rows", Json::size(stats.max_matrix_rows)),
                ("max_matrix_columns", Json::size(stats.max_matrix_columns)),
                ("max_pair_degree", Json::int(stats.max_pair_degree)),
                (
                    "step_degrees",
                    Json::Array(stats.step_degrees.iter().map(|&d| Json::int(d)).collect()),
                ),
                (
                    "stages",
                    if args.stages {
                        f4_stage_statistics(&stats)
                    } else {
                        Json::Null
                    },
                ),
            ]);
            (result.map_err(|e| e.to_string()), summary, work)
        }
    };
    let threads = args.sample_threads.then(ThreadSampler::start);
    for _ in 1..args.repeat {
        let warm = Instant::now();
        drop(solve());
        calls.push(warm.elapsed());
    }
    let started = Instant::now();
    let (result, statistics, work) = solve();
    let elapsed = started.elapsed();
    let threads_peak = threads.map(ThreadSampler::finish);
    let m33 = Instant::now();
    let basis_m33 = result
        .as_ref()
        .ok()
        .map(|b| basis_digest::basis_digest(b, modulus(&args.field).into()));
    let m33 = m33.elapsed();
    let render = Instant::now();
    let (status, basis) = match &result {
        Ok(_) if args.digest_only => ("complete".to_string(), None),
        Ok(basis) => {
            let mut text: Vec<_> = basis
                .iter()
                .map(|p| polynomial_to_string(p, &names, args.order))
                .collect();
            text.sort();
            ("complete".to_string(), Some(text))
        }
        Err(error) => (format!("stopped: {error}"), None),
    };
    let render = render.elapsed();
    if let (Some(path), Some(text)) = (&args.write_basis, &basis) {
        std::fs::write(path, text.join("\n") + "\n").expect("--write-basis");
    }
    let certification = match (&result, args.certify) {
        (Ok(basis), true) => {
            let clock = Instant::now();
            // On the run's workers: serially, Eco-12's certificate outran its 600 s budget (#887).
            let report = certify_f4_output_with_workers(&system, basis, args.order, args.workers);
            Json::object([
                ("checks_passed", Json::Bool(report.checks_passed())),
                ("complete", Json::Bool(report.is_complete())),
                ("ns", Json::nanos(clock.elapsed())),
            ])
        }
        _ => Json::Null,
    };
    // #1296 item 3: what a randomized check of this output would cost, counted.
    #[cfg(feature = "research-run-test")]
    let output_check = match (&result, args.run_test) {
        (Ok(basis), true) => {
            let clock = Instant::now();
            let check = run_test::output_check(basis, args.order, 1296);
            let mut json = check.json();
            if let Json::Object(fields) = &mut json {
                fields.push(("ns".into(), Json::nanos(clock.elapsed())));
            }
            json
        }
        _ => Json::Null,
    };
    #[cfg(not(feature = "research-run-test"))]
    let output_check = Json::Null;
    Json::object([
        ("field", Json::string(&args.field)),
        ("name", Json::string(&args.name)),
        ("digest", Json::string(&input.digest)),
        ("engine", Json::string(&args.engine)),
        ("workers", Json::size(args.workers)),
        ("lane", Json::Bool(args.lane)),
        ("id_terms", Json::Bool(args.id_terms)),
        ("syzygy_levels", Json::Bool(args.syzygy_levels)),
        ("interreduction_lane", Json::Bool(args.interreduction_lane)),
        ("module", Json::string(&args.module)),
        ("rewrite", Json::string(&args.rewrite)),
        ("reverse", Json::Bool(args.reverse)),
        ("status", Json::string(status)),
        ("call_ns", Json::nanos(elapsed)),
        (
            "calls_ns",
            Json::Array(
                calls
                    .iter()
                    .chain([&elapsed])
                    .map(|&d| Json::nanos(d))
                    .collect(),
            ),
        ),
        ("render_ns", Json::nanos(render)),
        ("basis_m33", basis_m33.map_or(Json::Null, Json::string)),
        ("basis_m33_ns", Json::nanos(m33)),
        ("threads_peak", threads_peak.map_or(Json::Null, Json::size)),
        (
            "peak_rss_bytes",
            peak_resident_bytes().map(Json::int).unwrap_or(Json::Null),
        ),
        (
            "basis_elements",
            result.as_ref().map_or(Json::Null, |b| Json::size(b.len())),
        ),
        // #1415: what the returned basis holds. A polynomial is a hash map, so its storage is its
        // map's slots (`basis_map_capacity` is usable capacity, 7/8 of them), not its terms.
        (
            "basis_terms",
            result.as_ref().map_or(Json::Null, |b| {
                Json::size(b.iter().map(|p| p.terms().len()).sum())
            }),
        ),
        (
            "basis_map_capacity",
            result.as_ref().map_or(Json::Null, |b| {
                Json::size(b.iter().map(|p| p.terms().capacity()).sum())
            }),
        ),
        (
            "basis_slot_bytes",
            Json::size(std::mem::size_of::<(zeebra::Monomial<N>, F)>()),
        ),
        (
            "basis_sha256",
            basis.as_ref().map_or(Json::Null, |b| {
                Json::string(sha256_hex(b.join("\n").as_bytes()))
            }),
        ),
        ("statistics", statistics),
        ("work", work),
        ("certification", certification),
        ("output_check", output_check),
    ])
}

fn main() {
    let started = Instant::now();
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|e| panic!("{e}"));
    let input = if let Some(path) = &args.catalog {
        let catalog = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
        catalog_input(&catalog, &args.name, &args.field).unwrap_or_else(|e| panic!("{e}"))
    } else if args.generate {
        generated_shaped(&args.field, &args.name, args.equations).unwrap_or_else(|e| panic!("{e}"))
    } else {
        input(&args.field, &args.name)
    };
    let n = input.variables.len();
    if args.input_only {
        let strings = |v: &[String]| Json::Array(v.iter().map(Json::string).collect());
        let row = Json::object([
            ("field", Json::string(&args.field)),
            ("name", Json::string(&args.name)),
            ("modulus", Json::string(modulus(&args.field).to_string())),
            ("digest", Json::string(&input.digest)),
            ("variables", strings(&input.variables)),
            ("generators", strings(&input.generators)),
            (
                "transformation",
                input
                    .transformation
                    .as_deref()
                    .map_or(Json::Null, Json::string),
            ),
        ]);
        println!("{}", row.to_json().replace('\n', ""));
        return;
    }
    // Every field at every size a catalog, the ladder or `--generate` can produce.
    macro_rules! dispatch {
        ($($field:literal => $f:ty),*) => {
            match (args.field.as_str(), n) {
                $(
                    ($field, 4) => run::<4, $f>(input, &args),
                    ($field, 6) => run::<6, $f>(input, &args),
                    ($field, 7) => run::<7, $f>(input, &args),
                    ($field, 8) => run::<8, $f>(input, &args),
                    ($field, 9) => run::<9, $f>(input, &args),
                    ($field, 10) => run::<10, $f>(input, &args),
                    ($field, 11) => run::<11, $f>(input, &args),
                    ($field, 12) => run::<12, $f>(input, &args),
                    ($field, 13) => run::<13, $f>(input, &args),
                    ($field, 14) => run::<14, $f>(input, &args),
                )*
                // M34 panel records with 3 or 5 variables (`--catalog`, #1136).
                ("m31", 3) => run::<3, Zp2147483647>(input, &args),
                ("m31", 5) => run::<5, Zp2147483647>(input, &args),
                // Phosphorylation at 4–7 sites, with and without `-nonzero` (#1035).
                ("m31", 16) => run::<16, Zp2147483647>(input, &args),
                ("m31", 18) => run::<18, Zp2147483647>(input, &args),
                ("m31", 21) => run::<21, Zp2147483647>(input, &args),
                ("m31", 22) => run::<22, Zp2147483647>(input, &args),
                ("m31", 24) => run::<24, Zp2147483647>(input, &args),
                // #1033's dense MQ rows, at the two small primes only; 16 for #1030's shapes.
                ("gf31", 15 | 16 | 18 | 20) | ("gf32003", 15 | 18 | 20) => large(input, &args),
                // #1248: the M35 panel's signature-routed rows outside the instantiations above.
                ("m31" | "w59" | "babybear" | "koalabear" | "gf2", _) => m35(input, &args),
                // #1442: the campaign's 15- and 16-variable rungs at 2^64 - 353 (m31 has both).
                ("wide64", 15) => run::<15, Wide>(input, &args),
                ("wide64", 16) => run::<16, Wide>(input, &args),
                (field, n) => panic!("no instantiation for {field} with {n} variables"),
            }
        };
    }
    fn large(input: Input, args: &Args) -> Json {
        match (args.field.as_str(), input.variables.len()) {
            ("gf31", 15) => run::<15, Zp31>(input, args),
            ("gf31", 16) => run::<16, Zp31>(input, args),
            ("gf31", 18) => run::<18, Zp31>(input, args),
            ("gf31", 20) => run::<20, Zp31>(input, args),
            ("gf32003", 15) => run::<15, Zp32003>(input, args),
            ("gf32003", 18) => run::<18, Zp32003>(input, args),
            _ => run::<20, Zp32003>(input, args),
        }
    }
    fn m35(input: Input, args: &Args) -> Json {
        match (args.field.as_str(), input.variables.len()) {
            // #1415: the three memory rows at the 31-bit field.
            ("m31", 12) => run::<12, Zp2147483647>(input, args),
            ("m31", 13) => run::<13, Zp2147483647>(input, args),
            ("m31", 15) => run::<15, Zp2147483647>(input, args),
            ("m31", 18) => run::<18, Zp2147483647>(input, args),
            ("m31", 20) => run::<20, Zp2147483647>(input, args),
            ("m31", 25) => run::<25, Zp2147483647>(input, args),
            ("w59", 8) => run::<8, Zp18446744073709551557>(input, args),
            ("w59", 9) => run::<9, Zp18446744073709551557>(input, args),
            ("w59", 11) => run::<11, Zp18446744073709551557>(input, args),
            ("w59", 12) => run::<12, Zp18446744073709551557>(input, args),
            ("w59", 13) => run::<13, Zp18446744073709551557>(input, args),
            // #1272: Chandrasekhar-H 14 and Eco-14 at 2^64 - 59, #1163's n + 1 rungs.
            ("w59", 14) => run::<14, Zp18446744073709551557>(input, args),
            ("babybear", 11) => run::<11, BabyBear>(input, args),
            ("babybear", 12) => run::<12, BabyBear>(input, args),
            ("babybear", 13) => run::<13, BabyBear>(input, args),
            ("koalabear", 11) => run::<11, KoalaBear>(input, args),
            ("koalabear", 12) => run::<12, KoalaBear>(input, args),
            ("koalabear", 13) => run::<13, KoalaBear>(input, args),
            ("gf2", 10) => run::<10, Zp2>(input, args),
            (field, n) => panic!("no instantiation for {field} with {n} variables"),
        }
    }
    let mut report = dispatch!(
        "goldilocks" => Goldilocks, "wide64" => Wide, "gf32003" => Zp32003, "m31" => Zp2147483647,
        "gf31" => Zp31
    );
    // In-process time before and after the solve: with `call_ns` and `render_ns` this leaves only
    // exec and exit to the caller's process wall.
    if let Json::Object(fields) = &mut report {
        fields.push(("main_ns".into(), Json::nanos(started.elapsed())));
    }
    println!("{}", report.to_json().replace('\n', ""));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(list: &[&str]) -> Result<Args, String> {
        parse_args(&list.iter().map(|s| s.to_string()).collect::<Vec<_>>())
    }

    // #1194: a variant configures serial sigf4 only, and names outside the grid fail.
    #[test]
    fn variant_arguments_are_validated() {
        let base = ["--field", "wide64", "--name", "eco-12", "--engine"];
        let ok = args(
            &[
                &base[..],
                &["sigf4", "--module", "pot", "--rewrite", "newest"],
            ]
            .concat(),
        )
        .unwrap();
        assert_eq!((ok.module.as_str(), ok.rewrite.as_str()), ("pot", "newest"));
        assert!(args(&[&base[..], &["sigf4", "--module", "dpot", "--reverse"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--reverse"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--module", "pot"]].concat()).is_err());
        assert!(
            args(&[&base[..], &["sigf4", "--module", "pot", "--workers", "2"]].concat()).is_err()
        );
        assert!(args(&[&base[..], &["sigf4", "--module", "top"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--rewrite", "oldest"]].concat()).is_err());
    }

    // #1248: the M35 panel's other primes parse, and each names the characteristic its catalog
    // records carry (`research/1162-m35-baseline/panel.json`).
    #[test]
    fn m35_panel_fields_are_accepted() {
        for (field, p) in [
            ("w59", 18446744073709551557),
            ("babybear", 2013265921),
            ("koalabear", 2130706433),
            ("gf2", 2),
        ] {
            assert!(args(&["--field", field, "--name", "eco-12", "--engine", "sigf4"]).is_ok());
            assert_eq!(modulus(field), p, "{field}");
        }
    }

    // Both engines take workers, the census is serial-F4-only, and unknown fields or engines fail.
    #[test]
    fn arguments_are_validated() {
        let base = ["--field", "wide64", "--name", "eco-12", "--engine"];
        assert!(args(&[&base[..], &["sigf4"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--workers", "16"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--workers", "16"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--workers", "16", "--discovery"]].concat()).is_err());
        // #1033: the density trace observes the serial shipping F4 only.
        assert!(args(&[&base[..], &["f4", "--density"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--workers", "16", "--density"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--density"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--claim", "--density"]].concat()).is_err());
        assert!(args(&[&base[..], &["entry", "--density"]].concat()).is_err());
        // #1296: the run-test census counts the serial signature cascade only.
        assert!(args(&[&base[..], &["sigf4", "--run-test"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--workers", "2", "--run-test"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--claim", "--run-test"]].concat()).is_err());
        assert!(args(&[&base[..], &["f4", "--run-test"]].concat()).is_err());
        // #1184 item 2: so does the row-sketch count.
        assert!(args(&[&base[..], &["sigf4", "--row-sketch"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--claim", "--row-sketch"]].concat()).is_err());
        assert!(args(&[&base[..], &["f4", "--row-sketch"]].concat()).is_err());
        assert!(args(&[&base[..], &["entry", "--live-gib", "8"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--live-gib", "8"]].concat()).is_ok());
        assert!(args(&[&base[..], &["groebner-rs", "--live-gib", "8"]].concat()).is_err());
        let capture = ["--capture", "/x", "--batches", "7,8"];
        assert_eq!(
            args(&[&base[..], &["f4"], &capture[..]].concat())
                .unwrap()
                .batches,
            vec![7, 8]
        );
        assert!(args(&[&base[..], &["f4", "--capture", "/x"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4"], &capture[..]].concat()).is_err());
        // #1272: the raised-limit diagnostics configure the signature engine only.
        let raised = [
            "--matrix-side",
            "20000000",
            "--interreduction-live-gib",
            "48",
        ];
        let parsed = args(&[&base[..], &["sigf4"], &raised[..]].concat()).unwrap();
        assert_eq!(parsed.matrix_side, Some(20_000_000));
        assert_eq!(parsed.interreduction_live_gib, Some(48));
        assert!(args(&[&base[..], &["f4"], &raised[..]].concat()).is_err());
        // #972/#918: stage measurement and the FL order configure the shipping F4 only.
        assert!(args(&[&base[..], &["f4", "--workers", "4", "--stages", "--fl"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4", "--stages"]].concat()).is_err());
        assert!(args(&[&base[..], &["entry", "--fl"]].concat()).is_err());
        let fewest = args(&[&base[..], &["f4", "--reducer", "FewestTerms"]].concat()).unwrap();
        assert_eq!(fewest.reducer, ReducerSelection::FewestTerms);
        assert!(args(&[&base[..], &["f4", "--reducer", "Sparsest"]].concat()).is_err());
        assert!(args(&[&base[..], &["magma"]].concat()).is_err());
        assert!(args(&["--field", "bn254", "--name", "eco-12", "--engine", "f4"]).is_err());
        assert!(args(&[&base[..], &["entry", "--workers", "16"]].concat()).is_ok());
        assert!(args(&[
            "--field",
            "m31",
            "--name",
            "mq-random-10",
            "--engine",
            "entry"
        ])
        .is_ok());
    }

    // The option arm and the reference engines parse, under either graded order, and references are never repeated or certified.
    #[test]
    fn adaptive_arm_references_and_orders_parse() {
        let base = ["--field", "m31", "--name", "katsura-10", "--engine"];
        let parsed = args(&[&base[..], &["adaptive", "--order", "grlex"]].concat()).unwrap();
        assert_eq!(parsed.order, MonomialOrder::GradedLexicographic);
        assert_eq!(args(&[&base[..], &["f4"]].concat()).unwrap().order, ORDER);
        for engine in REFERENCES {
            assert!(args(&[&base[..], &[engine]].concat()).is_ok());
            assert!(args(&[&base[..], &[engine, "--repeat", "3"]].concat()).is_err());
            assert!(args(&[&base[..], &[engine, "--certify"]].concat()).is_err());
        }
        assert!(args(&[&base[..], &["f4", "--order", "lex"]].concat()).is_err());
    }

    // `--tail-store` is accepted only for the serial signature engine in a `research-reuse` build.
    #[test]
    fn tail_store_counts_the_serial_signature_engine() {
        let base = ["--field", "wide64", "--name", "eco-12", "--engine"];
        let reuse = cfg!(feature = "research-reuse");
        let parsed = args(&[&base[..], &["sigf4", "--tail-store"]].concat());
        assert_eq!(parsed.is_ok(), reuse);
        assert!(parsed.map_or(true, |a| a.tail_store));
        assert!(args(&[&base[..], &["f4", "--tail-store"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--workers", "2", "--tail-store"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--claim", "--tail-store"]].concat()).is_err());
    }

    // `--repeat` takes a positive count and times the solve alone, so it refuses the add-ons.
    #[test]
    fn repeat_times_the_solve_alone() {
        let base = [
            "--field",
            "wide64",
            "--name",
            "katsura-4",
            "--engine",
            "entry",
        ];
        assert_eq!(
            args(&[&base[..], &["--repeat", "5"]].concat())
                .unwrap()
                .repeat,
            5
        );
        assert!(args(&[&base[..], &["--repeat", "0"]].concat()).is_err());
        assert!(args(&[&base[..], &["--repeat", "5", "--certify"]].concat()).is_err());
    }

    // The replay runs both signature designs, so it needs the signature engine and two workers.
    #[test]
    fn replay_needs_the_signature_engine_and_two_workers() {
        let base = [
            "--field", "wide64", "--name", "eco-12", "--replay", "--engine",
        ];
        assert!(args(&[&base[..], &["sigf4", "--workers", "2"]].concat()).is_ok());
        assert!(args(&[&base[..], &["sigf4"]].concat()).is_err());
        assert!(args(&[&base[..], &["f4", "--workers", "2"]].concat()).is_err());
    }

    // The symbolic replay needs the signature engine and is not the cascade replay.
    #[test]
    fn symbolic_replay_needs_the_signature_engine() {
        let base = ["--field", "wide64", "--name", "eco-12", "--symbolic-replay"];
        let sig = |extra: &[&str]| args(&[&base[..], &["--engine", "sigf4"], extra].concat());
        assert_eq!(sig(&["--min-frontier", "64"]).unwrap().min_frontier, 64);
        assert!(sig(&["--workers", "16", "--claim"]).is_ok());
        assert!(sig(&["--workers", "2", "--replay"]).is_err());
        assert!(args(&[&base[..], &["--engine", "f4"]].concat()).is_err());
    }

    // The parallel cascade belongs to the signature engine and is not a replay arm.
    #[test]
    fn claim_needs_the_signature_engine() {
        let base = [
            "--field", "wide64", "--name", "eco-12", "--claim", "--engine",
        ];
        assert!(args(&[&base[..], &["sigf4", "--workers", "16"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--workers", "16"]].concat()).is_err());
        assert!(args(&[&base[..], &["sigf4", "--workers", "2", "--replay"]].concat()).is_err());
    }

    // The shipping F4 arm caps the symbolic team at the worker count, as forward is (#883).
    #[test]
    fn f4_arm_caps_the_symbolic_team() {
        use zeebra::grobner::ParallelSymbolic;
        let base = ["--field", "wide64", "--name", "eco-12", "--engine", "f4"];
        let one = f4_options(&args(&base).unwrap());
        assert_eq!(one.parallel.symbolic, ParallelSymbolic::Serial);
        let four = f4_options(&args(&[&base[..], &["--workers", "4"]].concat()).unwrap());
        assert_eq!(
            four.parallel.symbolic,
            ParallelSymbolic::Auto { max_workers: 4 }
        );
    }

    // Every #939 held-out candidate builds from its source and reproduces its pinned SHA-256.
    #[test]
    fn held_out_candidates_reproduce_their_pins() {
        for (field, name, pinned) in HELD_OUT {
            assert_eq!(input(field, name).digest, pinned, "{field}/{name}");
        }
    }

    /// `--generate` reproduces every row M32 pinned in the external contract's form, MQ at seed n.
    #[test]
    fn generated_rows_reproduce_the_code_pins() {
        let pins = [
            ("m31", "katsura-10", HELD_OUT[3].2),
            ("m31", "eco-11", HELD_OUT[4].2),
            ("goldilocks", "cyclic-6", HELD_OUT[5].2),
            ("gf32003", "mq-random-9-s9", HELD_OUT[2].2),
            (
                "gf32003",
                "mq-random-10-s10",
                "16422dafcdb6487ea541f976f7754112b811c85af2b3537ed10fe4ef9c8f3d7f",
            ),
        ];
        for (field, name, pinned) in pins {
            assert_eq!(
                generated(field, name).unwrap().digest,
                pinned,
                "{field}/{name}"
            );
        }
    }

    /// #1442: `--generate` reaches the campaign's 15- and 16-variable Katsura and Eco rungs, and a
    /// row it generated before keeps its digest.
    #[test]
    fn generate_reaches_sixteen_variables() {
        assert_eq!(
            generated("wide64", "katsura-14").unwrap().digest,
            "d08db410b9442d8428de9ba5cfcbf091f5376d9a478755b01659e4c288ebc94d"
        );
        assert_eq!(
            generated("wide64", "eco-14").unwrap().digest,
            "7710262112ca1248caf324ec7882cff02800a8988a1e3d525f20dcd264939008"
        );
        for n in [15, 16] {
            for family in ["katsura", "eco"] {
                for field in ["wide64", "m31"] {
                    let input = generated(field, &format!("{family}-{n}")).unwrap();
                    assert_eq!(input.variables.len(), n, "{field}/{family}-{n}");
                }
            }
        }
        assert!(generated("wide64", "katsura-17").is_err());
    }

    /// `--generate` refuses a family it has no generator for and an unseeded MQ row.
    #[test]
    fn generate_refuses_unknown_rows() {
        assert!(generated("m31", "bivium-3").is_err());
        assert!(generated("m31", "mq-random-10").is_err());
        assert!(generated("m31", "katsura-40").is_err());
        assert!(generated("gf31", "mq-dense-12").is_err());
    }

    /// `--generate` builds #1033's dense rows, planted and unplanted, as 2n generators over gf31.
    #[test]
    fn generate_builds_dense_mq_rows() {
        let planted = generated("gf31", "mq-dense-6-s6").unwrap();
        let unplanted = generated("gf31", "mq-dense-unplanted-6-s6").unwrap();
        assert_eq!(planted.variables.len(), 6);
        assert_eq!(planted.generators.len(), 12);
        assert_eq!(unplanted.generators.len(), 12);
        assert_ne!(planted.digest, unplanted.digest);
    }

    /// #1442: `bilinear-KxL-sS` is #1034's census instance, at every shape #1449's ladder names.
    #[test]
    fn generate_builds_the_census_bilinear_rows() {
        let spec = BilinearSpec {
            x_variables: 7,
            equations: 14,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed: 1,
        };
        let names: Vec<String> = (1..=14).map(|i| format!("x{i}")).collect();
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let census: Vec<String> = bilinear::<14, Zp2147483647>(&spec)
            .generators
            .iter()
            .map(|p| polynomial_to_string(p, &refs, ORDER))
            .collect();
        let row = generated("m31", "bilinear-7x7-s1").unwrap();
        assert_eq!(row.variables, names);
        assert_eq!(row.generators, census);
        for (shape, n) in [("8x8", 16), ("4x12", 16), ("9x9", 18)] {
            for field in ["m31", "wide64"] {
                let row = generated(field, &format!("bilinear-{shape}-s2")).unwrap();
                assert_eq!((row.variables.len(), row.generators.len()), (n, n));
            }
        }
        let digest = |name| generated("m31", name).unwrap().digest;
        assert_ne!(digest("bilinear-8x8-s1"), digest("bilinear-8x8-s2"));
        assert_ne!(digest("bilinear-8x8-s1"), digest("bilinear-4x12-s1"));
        for refused in [
            "bilinear-7x7",
            "bilinear-14-s1",
            "bilinear-0x8-s1",
            "bilinear-20x20-s1",
        ] {
            assert!(generated("m31", refused).is_err(), "{refused}");
        }
        assert!(generated_shaped("m31", "bilinear-7x7-s1", Some(15)).is_err());
    }

    /// #1731: the census bilinear rows also generate at BabyBear, 2^64 - 59 and Goldilocks, each a
    /// different input of the same shape.
    #[test]
    fn generate_builds_bilinear_rows_at_the_m41_fields() {
        let digests: Vec<String> = ["m31", "babybear", "w59", "goldilocks"]
            .iter()
            .map(|field| {
                let row = generated(field, "bilinear-3x3-s1").unwrap();
                assert_eq!((row.variables.len(), row.generators.len()), (6, 6));
                row.digest
            })
            .collect();
        let distinct: std::collections::BTreeSet<&String> = digests.iter().collect();
        assert_eq!(distinct.len(), 4);
        assert!(generated("koalabear", "bilinear-3x3-s1").is_err());
    }

    /// #1731: the planted dense rows generate over the 64-bit fields, and `mq-half-N-sS` is the
    /// half-density planted row, the only one of the family GF(2) admits.
    #[test]
    fn generate_builds_dense_rows_at_64_bits_and_half_density_rows_at_gf2() {
        for field in ["w59", "goldilocks"] {
            let row = generated(field, "mq-dense-6-s6").unwrap();
            assert_eq!((row.variables.len(), row.generators.len()), (6, 12));
        }
        let half = generated("gf2", "mq-half-8-s8").unwrap();
        assert_eq!((half.variables.len(), half.generators.len()), (8, 16));
        assert_ne!(
            half.digest,
            generated("gf2", "mq-half-8-s9").unwrap().digest
        );
        assert_eq!(
            generated_shaped("gf2", "mq-half-8-s8", Some(12))
                .unwrap()
                .generators
                .len(),
            12
        );
        assert!(generated("gf2", "mq-half-8").is_err());
        assert!(generated("gf2", "mq-half-0-s1").is_err());
    }

    /// `--m` sets the dense rows' equation count; without it the row is `2n`, unchanged.
    #[test]
    fn generate_shapes_dense_mq_rows_by_equation_count() {
        let shaped = generated_shaped("gf31", "mq-dense-6-s6", Some(9)).unwrap();
        assert_eq!(shaped.generators.len(), 9);
        let default = generated_shaped("gf31", "mq-dense-6-s6", None).unwrap();
        assert_eq!(
            default.digest,
            generated("gf31", "mq-dense-6-s6").unwrap().digest
        );
        let twice = generated_shaped("gf31", "mq-dense-6-s6", Some(12)).unwrap();
        assert_eq!(twice.digest, default.digest);
    }

    const CATALOG: &str = r#"[{"schema":"corpus-instance-v1","id":"x@p31","order":"grevlex",
        "field":{"characteristic":"2147483647","extension_degree":1,"defining_polynomial":[]},
        "variables":["x1","x2"],"normalized_input_digest":"d",
        "equations":[[{"exponents":[2,0],"coefficient":["3"]},{"exponents":[0,1],"coefficient":["1"]}],
                     [{"exponents":[0,2],"coefficient":["1"]},{"exponents":[0,0],"coefficient":["2147483646"]}]]}]"#;

    /// `--catalog` renders a `corpus-instance-v1` record in the generator syntax, at its field only.
    #[test]
    fn catalog_record_becomes_an_input() {
        let input = catalog_input(CATALOG, "x@p31", "m31").unwrap();
        assert_eq!(input.digest, "d");
        assert_eq!(input.variables, ["x1", "x2"]);
        assert_eq!(input.generators, ["3*x1^2 + x2", "x2^2 + 2147483646"]);
        assert!(catalog_input(CATALOG, "x@p31", "wide64").is_err());
        assert!(catalog_input(CATALOG, "y@p31", "m31").is_err());
    }

    /// The record parses and both engines agree on it.
    #[test]
    fn catalog_record_solves() {
        let input = catalog_input(CATALOG, "x@p31", "m31").unwrap();
        let a = args(&["--field", "m31", "--name", "x@p31", "--engine", "sigf4"]).unwrap();
        let sig = run::<2, Zp2147483647>(input, &a);
        assert_eq!(sig.get("status").and_then(Json::as_str), Some("complete"));
    }

    // The two engines agree on a small frozen row, which is what the basis digest relies on.
    #[test]
    fn engines_agree_on_katsura_4() {
        let run_engine = |engine: &str| {
            let a = args(&[
                "--field",
                "goldilocks",
                "--name",
                "katsura-4",
                "--engine",
                engine,
            ])
            .unwrap();
            run::<4, Goldilocks>(wide("goldilocks", "katsura-4"), &a)
                .get("basis_sha256")
                .and_then(Json::as_str)
                .map(str::to_string)
        };
        assert!(run_engine("sigf4").is_some());
        assert_eq!(run_engine("sigf4"), run_engine("f4"));
    }
}
