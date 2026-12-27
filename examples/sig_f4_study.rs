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
//! `--engine handover-trace` (#2258, one worker) is the offline trace of where a signature run
//! should hand over to conventional F4. It times the signature engine, conventional F4 and the
//! dispatcher on the row (`pure`; `--repeat k` times the first two k times), records a staged
//! signature run's batches as `[degree, entries, pending, zero_rows, wall_ns]`, and then stops a
//! prefix at every finished degree with work left (`boundaries`). Each boundary carries the
//! prefix's time, the probe (F4's pair update over the seed's leads alone: pairs above the
//! finished degree, pairs at or below it, and its time) and the conventional leg from the seed,
//! with the leg's batches as `[degree, pairs, basis elements before]`, and `seed_route`, where the
//! dispatcher would send the seed. `lead_fall` is the carry route as built, at
//! `Boundary::LeadFall`. Every flag but `--field`, `--name`, `--generate`,
//! `--catalog`, `--m`, `--wall-s` (per solve) and `--repeat` is ignored.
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
//! repeated polynomial, it is the family's only row. `mq-homogeneous-N-sS` (#2479) is `N` quadratic
//! forms in `N` variables with every degree-2 monomial present
//! (`benchmark_systems::homogeneous_mq`), at any field but gf2 and gf7681; a complete run on one
//! reports `regular_sequence`, whether the basis has the generic Hilbert series `(1 + z)^N`, and
//! `quotient_dimension`.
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
//! full terms, though the library default is ids since #1240's decision. `--m M` (with `--generate`) gives the
//! `mq-dense` rows `M` equations instead of `2n`, as #1030's `(n, m)` shapes (`--field gf31` also at
//! n = 16).
//!
//! `--reverse` (any engine) reverses the generators first.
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
        benchmark_systems::{
            bilinear, cyclic, eco, homogeneous_mq, homogeneous_mq::is_regular, katsura, noon,
            BilinearSpec,
        },
        certify_f4_output_with_workers,
        differential::polynomial_to_string,
        external::{corpus, ExternalSolver, FieldSpec, Instance, Limits, SingularSolver, Task},
        f4::{BatchObserver, MonicBasis},
        f4_observed_reported, f4_reported, f4_signature_reported,
        hilbert::HilbertSeries,
        pairs::{are_relatively_prime, leading_monomials},
        reference::buchberger_reference,
        sigf4::{
            carry::{prefix_seed, Boundary, Carry, CarryMode},
            sig_f4_reported,
            signature::{InsertWork, ScanWork},
            PairWork, SigF4Options, SigF4Statistics,
        },
        signature_route, BatchOrder, CriterionCounts, CriticalPair, F4Diagnostics, F4Lanes,
        F4Limits, F4Options, F4Parallel, F4Reduction, F4Statistics, GradedEngine, PairQueue,
        PairSchedule, ParallelForward, ParallelSymbolic, ReducerSelection,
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
    claim: bool,
    lane: bool,
    lane_min_reuse: Option<usize>,
    id_terms: bool,
    interreduction_lane: bool,
    equations: Option<usize>,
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
    reverse: bool,
    run_test: bool,
    row_sketch: bool,
    coprime_stop: bool,
}

/// The engines that compute a basis independently of Zeebra's F4 and signature engines (#941).
const REFERENCES: [&str; 3] = ["groebner-rs", "singular", "reference"];
/// #2258's offline hand-over trace.
const TRACE: &str = "handover-trace";

/// A conventional run's batches: lcm degree, pairs, and basis elements before the batch.
#[derive(Default)]
struct LegBatches(Vec<(u64, usize, usize)>);

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for LegBatches {
    fn batch(&mut self, basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        let degree = pairs.iter().map(|pair| pair.degree).max().unwrap_or(0);
        self.0.push((degree, pairs.len(), basis.len()));
    }
}

/// `--engine handover-trace`: see the header.
fn handover_trace<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    input: &Input,
    args: &Args,
) -> Json {
    let names: [&str; N] = std::array::from_fn(|i| input.variables[i].as_str());
    let digest = |basis: &[MultivariatePolynomial<N, F>]| {
        let mut text: Vec<_> = basis
            .iter()
            .map(|p| polynomial_to_string(p, &names, args.order))
            .collect();
        text.sort();
        Json::string(sha256_hex(text.join("\n").as_bytes()))
    };
    let status = |error: Option<String>| {
        Json::string(error.map_or("complete".to_string(), |e| format!("stopped: {e}")))
    };
    let signature = SigF4Options::default().configured(|options| {
        options.max_wall_time = Some(args.wall);
        options.workers = 1;
        options.parallel_cascade = false;
    });
    let conventional = F4Options::conventional().configured(|options| {
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            ..options.limits
        };
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    });
    // The options the carry route's own leg runs under: the dispatcher's, serial.
    let shipped = F4Options::default().configured(|options| {
        options.limits = conventional.limits;
        options.parallel = conventional.parallel;
    });
    let route = |seed: &[MultivariatePolynomial<N, F>]| {
        signature_route(seed, args.order, &shipped).map_or_else(
            |error| Json::string(error.to_string()),
            |dispatch| Json::string(format!("{:?}", dispatch.route)),
        )
    };
    // A conventional run from `seed`, timed, with its batches.
    let leg = |seed: &[MultivariatePolynomial<N, F>]| {
        let mut batches = LegBatches::default();
        let clock = Instant::now();
        let (result, stats) = f4_observed_reported(seed, args.order, &conventional, &mut batches);
        let wall = clock.elapsed();
        let report = Json::object([
            (
                "status",
                status(result.as_ref().err().map(|e| e.to_string())),
            ),
            ("ns", Json::nanos(wall)),
            ("basis_sha256", result.as_deref().map_or(Json::Null, digest)),
            ("batches", Json::size(stats.batches)),
            ("pairs_reduced", Json::size(stats.pairs_reduced)),
            ("zero_rows", Json::size(stats.zero_rows)),
            ("elements_added", Json::size(stats.elements_added)),
            (
                "series",
                Json::Array(
                    batches
                        .0
                        .iter()
                        .map(|&(degree, pairs, basis)| {
                            Json::Array(vec![
                                Json::int(degree),
                                Json::size(pairs),
                                Json::size(basis),
                            ])
                        })
                        .collect(),
                ),
            ),
        ]);
        (report, wall)
    };
    let nanos = |walls: &[Duration]| Json::Array(walls.iter().map(|&d| Json::nanos(d)).collect());

    let mut signature_walls = Vec::new();
    let mut signature_run = None;
    for _ in 0..args.repeat {
        let clock = Instant::now();
        let run = sig_f4_reported(system, args.order, &signature);
        signature_walls.push(clock.elapsed());
        signature_run = Some(run);
    }
    let (signature_result, signature_stats) = signature_run.expect("--repeat is positive");
    let mut conventional_walls = Vec::new();
    let mut conventional_run = Json::Null;
    for _ in 0..args.repeat {
        let (report, wall) = leg(system);
        conventional_run = report;
        conventional_walls.push(wall);
    }
    let clock = Instant::now();
    let (entry_result, entry) = f4_signature_reported(system, args.order, &shipped);
    let entry_wall = clock.elapsed();
    let pure = Json::object([
        ("signature_ns", nanos(&signature_walls)),
        (
            "signature_status",
            status(signature_result.as_ref().err().map(|e| e.to_string())),
        ),
        (
            "basis_sha256",
            signature_result.as_deref().map_or(Json::Null, digest),
        ),
        ("signature_batches", Json::size(signature_stats.batches)),
        (
            "signature_products",
            Json::int(signature_stats.coefficient_products),
        ),
        (
            "signature_basis_elements",
            Json::size(signature_stats.signature_basis_elements),
        ),
        (
            "lead_ideal_stop",
            Json::Bool(signature_stats.lead_ideal_stop),
        ),
        ("conventional_ns", nanos(&conventional_walls)),
        ("conventional", conventional_run),
        ("entry_ns", Json::nanos(entry_wall)),
        ("entry_route", Json::string(format!("{:?}", entry.route))),
        (
            "entry_status",
            status(entry_result.as_ref().err().map(|e| e.to_string())),
        ),
    ]);

    let staged = signature
        .clone()
        .configured(|options| options.measure_stages = true);
    let (_, staged) = sig_f4_reported(system, args.order, &staged);
    let series = staged
        .batch_series
        .iter()
        .map(|batch| {
            Json::Array(vec![
                Json::int(batch.degree),
                Json::size(batch.entries),
                Json::size(batch.pending),
                Json::size(batch.zero_rows),
                Json::nanos(batch.wall),
            ])
        })
        .collect();

    let mut boundaries = Vec::new();
    let mut ask = 0;
    loop {
        let clock = Instant::now();
        let prefix = prefix_seed(system, args.order, Boundary::Degree(ask), &signature);
        let prefix_wall = clock.elapsed();
        let (degree, seed, stats) = match prefix {
            Ok((Some((degree, seed)), stats)) => (degree, seed, stats),
            Ok((None, _)) => break,
            Err(error) => {
                boundaries.push(Json::object([
                    ("asked", Json::int(ask)),
                    ("status", status(Some(error.to_string()))),
                ]));
                break;
            }
        };
        let clock = Instant::now();
        let leads = leading_monomials(&seed, args.order);
        let mut discarded = CriterionCounts::default();
        let mut queue = PairQueue::seeded_from_leads_scheduled(
            &leads,
            &conventional.pairs.criteria,
            PairSchedule::default(),
            args.order,
            &mut discarded,
        );
        let (mut above, mut settled, mut coprime) = (0usize, 0usize, 0usize);
        let mut by_degree = std::collections::BTreeMap::<u64, usize>::new();
        while let Some(pair) = queue.pop() {
            if are_relatively_prime(&leads[pair.left], &leads[pair.right]) {
                coprime += 1;
                continue;
            }
            *by_degree.entry(pair.degree).or_default() += 1;
            if pair.degree > degree {
                above += 1;
            } else {
                settled += 1;
            }
        }
        let probe_wall = clock.elapsed();
        let probe = Json::object([
            ("ns", Json::nanos(probe_wall)),
            ("leads", Json::size(leads.len())),
            ("pairs_above", Json::size(above)),
            ("pairs_at_or_below", Json::size(settled)),
            ("coprime", Json::size(coprime)),
            ("discarded", Json::size(discarded.total())),
            (
                "by_degree",
                Json::Array(
                    by_degree
                        .iter()
                        .map(|(&d, &count)| Json::Array(vec![Json::int(d), Json::size(count)]))
                        .collect(),
                ),
            ),
        ]);
        boundaries.push(Json::object([
            ("asked", Json::int(ask)),
            ("status", status(None)),
            ("degree", Json::int(degree)),
            ("seed", Json::size(seed.len())),
            ("minimal_leads", Json::size(seed.len() - system.len())),
            (
                "signature_elements",
                Json::size(stats.carry.as_ref().map_or(0, |c| c.signature_elements)),
            ),
            ("prefix_ns", Json::nanos(prefix_wall)),
            ("prefix_batches", Json::size(stats.batches)),
            ("prefix_products", Json::int(stats.coefficient_products)),
            ("probe", probe),
            ("seed_route", route(&seed)),
            ("leg", leg(&seed).0),
        ]));
        ask = degree + 1;
    }

    let fall = signature.clone().configured(|options| {
        options.research.carry = Some(Carry {
            boundary: Boundary::LeadFall,
            mode: CarryMode::Continue,
        });
    });
    let clock = Instant::now();
    let (fall_result, fall_stats) = sig_f4_reported(system, args.order, &fall);
    let fall_wall = clock.elapsed();
    let lead_fall = Json::object([
        ("ns", Json::nanos(fall_wall)),
        (
            "status",
            status(fall_result.as_ref().err().map(|e| e.to_string())),
        ),
        (
            "basis_sha256",
            fall_result.as_deref().map_or(Json::Null, digest),
        ),
        (
            "carry",
            fall_stats.carry.as_ref().map_or(Json::Null, |carry| {
                Json::object([
                    ("degree", Json::int(carry.degree)),
                    ("seed", Json::size(carry.seed)),
                    ("signature_elements", Json::size(carry.signature_elements)),
                    ("prefix_ns", Json::nanos(carry.prefix)),
                    ("conventional_ns", Json::nanos(carry.conventional)),
                    (
                        "conventional_batches",
                        Json::size(carry.conventional_batches),
                    ),
                ])
            }),
        ),
    ]);

    Json::object([
        ("field", Json::string(&args.field)),
        ("name", Json::string(&args.name)),
        ("digest", Json::string(&input.digest)),
        ("engine", Json::string(TRACE)),
        ("workers", Json::size(1)),
        ("variables", Json::size(N)),
        ("generators", Json::size(system.len())),
        ("wall_s", Json::int(args.wall.as_secs())),
        ("pure", pure),
        ("signature_series", Json::Array(series)),
        ("boundaries", Json::Array(boundaries)),
        ("lead_fall", lead_fall),
        (
            "peak_rss_bytes",
            peak_resident_bytes().map(Json::int).unwrap_or(Json::Null),
        ),
    ])
}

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
        claim: false,
        lane: false,
        lane_min_reuse: None,
        id_terms: false,
        interreduction_lane: false,
        equations: None,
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
        reverse: false,
        run_test: false,
        row_sketch: false,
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
            "--reverse" => parsed.reverse = true,
            "--input-only" => parsed.input_only = true,
            "--digest-only" => parsed.digest_only = true,
            "--write-basis" => parsed.write_basis = Some(value()?),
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
            "--interreduction-lane" => parsed.interreduction_lane = true,
            "--run-test" => parsed.run_test = true,
            "--row-sketch" => parsed.row_sketch = true,
            "--coprime-stop" => parsed.coprime_stop = true,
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
    if !["sigf4", "f4", "entry", "adaptive", TRACE].contains(&parsed.engine.as_str())
        && !REFERENCES.contains(&parsed.engine.as_str())
    {
        return Err(
            "--engine must be sigf4, f4, entry, adaptive, handover-trace, groebner-rs, singular \
             or reference"
                .into(),
        );
    }
    if parsed.engine == TRACE && parsed.workers != 1 {
        return Err("--engine handover-trace reads one worker".into());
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
    if parsed.lane && (!["sigf4", "f4"].contains(&parsed.engine.as_str())) {
        return Err("--lane configures --engine sigf4 or --engine f4".into());
    }
    if parsed.claim && parsed.engine != "sigf4" {
        return Err("--claim runs the signature engine's parallel cascade: --engine sigf4".into());
    }
    if parsed.repeat > 1 && (parsed.certify || parsed.discovery || parsed.density) {
        return Err("--repeat times the solve alone".into());
    }
    Ok(parsed)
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
    /// #2479's `n` quadratic forms in `n` variables at `seed`.
    fn forms<F: FiniteField>(name: &str, n: usize, seed: u64, p: u64) -> Option<Instance> {
        macro_rules! sized {
            ($($k:literal)*) => {
                match n {
                    $($k => render(name, "mq-homogeneous", &homogeneous_mq::<$k, F>(seed), p),)*
                    _ => return None,
                }
            };
        }
        let instance = sized!(4 5 6 7 8 9 10 11 12 13 14 15 16);
        Some(instance.transformed(format!(
            "seeded homogeneous generation (#2479): seed {seed}, m = n = {n}, \
             every monomial of degree 2"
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
                || stem.starts_with("mq-half-")
                || stem.starts_with("mq-homogeneous-") =>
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
        ("mq-homogeneous", Some(_)) if equations.is_some() => {
            return Err("--m does not apply to mq-homogeneous rows: m = n".into());
        }
        ("mq-homogeneous", Some(seed)) => match field {
            "gf31" => forms::<Zp31>(name, n, seed, p),
            "gf32003" => forms::<Zp32003>(name, n, seed, p),
            "m31" => forms::<Zp2147483647>(name, n, seed, p),
            "babybear" => forms::<BabyBear>(name, n, seed, p),
            "koalabear" => forms::<KoalaBear>(name, n, seed, p),
            "goldilocks" => forms::<Goldilocks>(name, n, seed, p),
            "wide64" => forms::<Wide>(name, n, seed, p),
            "w59" => forms::<Zp18446744073709551557>(name, n, seed, p),
            _ => None,
        }
        .ok_or_else(refused)?,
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
        #[cfg(feature = "research-run-test")]
        ("run_test", run_test_census(&s.run_test)),
        #[cfg(feature = "research-run-test")]
        ("run_test_cross", run_test_census(&s.run_test_cross)),
        #[cfg(feature = "research-run-test")]
        ("row_sketch", row_sketch_count(&s.row_sketch)),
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
    if let Some(dir) = &args.capture {
        return capture(&system, &input.digest, dir, args);
    }
    if args.engine == TRACE {
        return handover_trace(&system, &input, args);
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
                #[cfg(feature = "research-run-test")]
                {
                    options.research.run_test = args
                        .run_test
                        .then(|| run_test::combinations(modulus(&args.field)))
                        .flatten();
                    options.research.row_sketch = args.row_sketch;
                }
            });
            #[cfg(not(feature = "research-run-test"))]
            assert!(
                !args.run_test && !args.row_sketch,
                "--run-test and --row-sketch require research-run-test"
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
    // #2479: a seed is kept in the homogeneous corpus whether or not it is generic, so say which.
    let regular = match &result {
        Ok(basis) if args.name.starts_with("mq-homogeneous-") => {
            let leads: Vec<_> = basis
                .iter()
                .map(|p| p.leading_monomial(args.order))
                .collect();
            let dimension = HilbertSeries::of_monomial_ideal(&leads)
                .and_then(|series| series.quotient_dimension(&leads))
                .ok()
                .flatten();
            (
                is_regular(basis, args.order).map_or(Json::Null, Json::Bool),
                dimension.map_or(Json::Null, Json::int),
            )
        }
        _ => (Json::Null, Json::Null),
    };
    Json::object([
        ("field", Json::string(&args.field)),
        ("name", Json::string(&args.name)),
        ("digest", Json::string(&input.digest)),
        ("engine", Json::string(&args.engine)),
        ("workers", Json::size(args.workers)),
        ("lane", Json::Bool(args.lane)),
        ("id_terms", Json::Bool(args.id_terms)),
        ("interreduction_lane", Json::Bool(args.interreduction_lane)),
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
        ("regular_sequence", regular.0),
        ("quotient_dimension", regular.1),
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

    // #2258: the hand-over trace parses as an engine, at one worker only.
    #[test]
    fn handover_trace_reads_one_worker() {
        let base = ["--field", "m31", "--name", "katsura-9", "--engine", TRACE];
        assert_eq!(args(&base).unwrap().engine, TRACE);
        assert!(args(&[&base[..], &["--workers", "2"]].concat()).is_err());
    }

    // `--reverse` is accepted for either engine.
    #[test]
    fn reverse_is_accepted_for_either_engine() {
        let base = ["--field", "wide64", "--name", "eco-12", "--engine"];
        assert!(
            args(&[&base[..], &["sigf4", "--reverse"]].concat())
                .unwrap()
                .reverse
        );
        assert!(
            args(&[&base[..], &["f4", "--reverse"]].concat())
                .unwrap()
                .reverse
        );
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

    // The parallel cascade belongs to the signature engine.
    #[test]
    fn claim_needs_the_signature_engine() {
        let base = [
            "--field", "wide64", "--name", "eco-12", "--claim", "--engine",
        ];
        assert!(args(&[&base[..], &["sigf4", "--workers", "16"]].concat()).is_ok());
        assert!(args(&[&base[..], &["f4", "--workers", "16"]].concat()).is_err());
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

    /// #2479: the homogeneous rows are `n` forms with every quadratic monomial, at each field of
    /// the first corpus; a seed and a field each change the digest, and `--m` is refused.
    #[test]
    fn generate_builds_the_homogeneous_mq_rows() {
        let pins = [
            ("gf31", "mq-homogeneous-6-s0", "38ac0911bcb83ca8c71f26b2346434fece5f89d9be08344b02f5ca3084bf6df9"),
            ("m31", "mq-homogeneous-6-s0", "95ab10b4dfc48f398cf39235ee628f490bc65df666dd94d38a4344280d143c21"),
            ("goldilocks", "mq-homogeneous-6-s0", "6f6f9fa7416924a0f74abc013ad8dfaa60b01c1d34d64104f56b4c984cb54c7c"),
            ("gf31", "mq-homogeneous-6-s1", "a23d2d378edf40b54e1242d8ac4e4cdbdb4e53b172b9b10a2bb2483bbc6b2f6e"),
        ];
        for (field, name, pinned) in pins {
            let input = generated(field, name).unwrap();
            assert_eq!(input.digest, pinned, "{field}/{name}");
            assert_eq!((input.variables.len(), input.generators.len()), (6, 6));
            for generator in &input.generators {
                assert_eq!(generator.split(" + ").count(), 21, "{generator}");
            }
            assert_eq!(
                input.transformation.as_deref(),
                Some(
                    format!(
                        "seeded homogeneous generation (#2479): seed {}, m = n = 6, every \
                         monomial of degree 2",
                        &name[name.len() - 1..]
                    )
                    .as_str()
                )
            );
        }
        assert_eq!(
            generated("gf31", "mq-homogeneous-12-s19")
                .unwrap()
                .variables
                .len(),
            12
        );
        assert!(generated_shaped("gf31", "mq-homogeneous-6-s0", Some(7)).is_err());
        assert!(generated("gf2", "mq-homogeneous-6-s0").is_err());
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

    /// #1449: `bilinear-9x9-s1` at BabyBear is the census generator's 18 bilinear quadrics, zero at its point.
    #[test]
    fn generate_builds_bilinear_9x9_at_babybear_on_its_planted_point() {
        use zeebra::grobner::planning::multigrading::{multigrading, BlockSplit};
        let spec = BilinearSpec {
            x_variables: 9,
            equations: 18,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed: 1,
        };
        let system = bilinear::<18, BabyBear>(&spec);
        let point = system.point.expect("planted");
        let names: Vec<String> = (1..=18).map(|i| format!("x{i}")).collect();
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let expected: Vec<String> = system
            .generators
            .iter()
            .map(|p| polynomial_to_string(p, &refs, ORDER))
            .collect();
        let row = generated("babybear", "bilinear-9x9-s1").unwrap();
        assert_eq!(row.variables, names);
        assert_eq!(row.generators, expected);
        assert_eq!(
            row.digest,
            generated("babybear", "bilinear-9x9-s1").unwrap().digest
        );
        assert_eq!(system.generators.len(), 18);
        assert!(system
            .generators
            .iter()
            .all(|g| g.eval(&point) == BabyBear::new(0)));
        let split = BlockSplit::two_blocks(18, 9).unwrap();
        let grading = multigrading(&system.generators, &split).unwrap();
        assert!(grading.within(&[1, 1]));
        assert!(grading.generators.iter().all(|g| g.bound == [1, 1]));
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
