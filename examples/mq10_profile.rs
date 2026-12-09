//! One digest-pinned MQ10 computation; stage clocks and passive work counters are independent controls.
use std::time::Instant;
use zeebra::{
    fields::{Zp2147483647, Zp32003},
    grobner::{
        differential::polynomial_to_string, external::corpus, f4_with_options, F4Diagnostics,
        F4Options, F4Pairs, F4Parallel, F4Statistics,
    },
    util::Json,
    KnownOrder, MonomialOrder, MultivariatePolynomial,
};

#[cfg(feature = "research-work")]
use zeebra::FiniteField;

#[cfg(feature = "research-work")]
#[path = "support/selective_backward.rs"]
mod selective_backward;

#[path = "support/whole_route.rs"]
mod whole_route;

#[path = "support/symbolic_team.rs"]
mod symbolic_team;

#[derive(Clone, Copy)]
struct RunMode<'a> {
    workers: Option<usize>,
    dynamic: bool,
    backward: Option<&'a str>,
    whole_route: Option<&'a str>,
    symbolic: Option<&'a str>,
    multirow: Option<&'a str>,
    forward_workers: Option<usize>,
}

fn forward_policy(workers: Option<usize>) -> zeebra::grobner::ParallelForward {
    match workers {
        Some(1) => zeebra::grobner::ParallelForward::Serial,
        Some(max_workers) => zeebra::grobner::ParallelForward::Auto { max_workers },
        None => F4Options::conventional().parallel.forward,
    }
}

fn symbolic_policy(workers: Option<usize>) -> zeebra::grobner::ParallelSymbolic {
    match workers {
        Some(_) => symbolic_team::capped_to(forward_policy(workers)),
        None => F4Options::conventional().parallel.symbolic,
    }
}

#[cfg(feature = "research-work")]
struct ConcurrentObserver<'a> {
    backward: Option<&'a str>,
    config: zeebra::linalg::concurrent::Config,
    batches: Vec<Json>,
    fallbacks: usize,
}

#[cfg(feature = "research-work")]
impl<const N: usize, F: FiniteField + Send + Sync> zeebra::grobner::f4::BatchObserver<N, F>
    for ConcurrentObserver<'_>
{
    fn batch(
        &mut self,
        _: &zeebra::grobner::f4::symbolic::MonicBasis<N, F>,
        _: &[zeebra::grobner::pairs::CriticalPair<N>],
    ) {
    }

    fn eliminate(
        &mut self,
        matrix: &mut zeebra::grobner::f4::macaulay::MacaulayMatrix<N, F>,
        options: &F4Options,
    ) -> Option<Result<zeebra::grobner::f4::structured::BlockOutcome, usize>> {
        use zeebra::{
            grobner::{
                f4::structured::{check_reducer_block, BlockOutcome},
                ReductionStrategy,
            },
            linalg::{concurrent, sparse::back_substitute_pivots_within, Backend},
        };
        if options.reduction.strategy != ReductionStrategy::Structured
            || options.reduction.elimination != Backend::Adaptive
        {
            self.fallbacks += 1;
            return None;
        }
        let mut input_leads = vec![
            false;
            if self.backward.is_some() {
                matrix.num_columns()
            } else {
                0
            }
        ];
        if self.backward.is_some() {
            for row in matrix.matrix().rows() {
                if let Some(c) = row.leading_column() {
                    input_leads[c] = true;
                }
            }
        }
        let split = matrix.partition_reducers_first();
        check_reducer_block(matrix.matrix(), split).expect("symbolic reducer invariant");
        let config = concurrent::Config {
            max_entries: options.live_entry_allowance::<F>(),
            ..self.config
        };
        let digest = config
            .measure_work
            .then(|| zeebra::grobner::f4::matrix_corpus::digest_of(matrix));
        let started = Instant::now();
        let report = match concurrent::reduce(
            matrix.matrix_mut(),
            split,
            &config,
            &std::sync::atomic::AtomicBool::new(false),
        ) {
            Ok(report) => report,
            Err(concurrent::Error::Entries { .. } | concurrent::Error::Workspace { .. }) => {
                self.fallbacks += 1;
                return None;
            }
            Err(error) => panic!("concurrent elimination failed: {error:?}"),
        };
        let forward = started.elapsed();
        let mut statistics = report.statistics.clone();
        let started = Instant::now();
        let mut backward_details = Json::Null;
        let backward =
            if options.reduction.reduce_batch_rows && self.backward == Some("dense-selected") {
                let selected: Vec<_> = matrix
                    .matrix()
                    .rows()
                    .iter()
                    .map(|r| r.leading_column().is_some_and(|c| !input_leads[c]))
                    .collect();
                let report = match zeebra::linalg::selective::reduce(
                    matrix.matrix_mut(),
                    &selected,
                    config.max_entries,
                    64 * 1024 * 1024,
                    &mut statistics,
                ) {
                    Ok(r) => r,
                    Err(zeebra::linalg::selective::Error::Entries(n)) => return Some(Err(n)),
                    Err(e) => panic!("selective research refusal: {e:?}"),
                };
                backward_details = selective_backward::details(&report);
                Some(report.targets)
            } else if options.reduction.reduce_batch_rows {
                match back_substitute_pivots_within(
                    matrix.matrix_mut(),
                    config.max_entries,
                    &mut statistics,
                ) {
                    Ok(rows) => Some(rows),
                    Err(nonzeros) => return Some(Err(nonzeros)),
                }
            } else {
                None
            };
        let backward_time = started.elapsed();
        self.batches.push(Json::object([
            (
                "batch_index",
                Json::size(self.batches.len() + self.fallbacks),
            ),
            (
                "input_matrix_digest",
                digest.map_or(Json::Null, Json::string),
            ),
            ("rows", Json::size(matrix.num_rows())),
            ("columns", Json::size(matrix.num_columns())),
            ("split", Json::size(split)),
            ("forward_ns", Json::nanos(forward)),
            ("backward_ns", Json::nanos(backward_time)),
            ("backward_details", backward_details),
            ("successes", Json::size(report.successful_publications)),
            ("retries", Json::size(report.failed_publications)),
            ("products", Json::size(report.products)),
            ("inherited_products", Json::size(report.inherited_products)),
            (
                "discovered_products",
                Json::size(report.discovered_products),
            ),
            ("retry_products", Json::size(report.retry_products)),
            (
                "peak_reserved_entries",
                Json::size(report.peak_reserved_entries),
            ),
            ("workspace_bytes", Json::size(report.workspace_bytes)),
            ("scheduling_ns", Json::int(report.scheduling_ns)),
            ("publication_ns", Json::int(report.publication_ns)),
            ("work", report.work.json()),
            (
                "worker_rows",
                Json::Array(report.worker_rows.into_iter().map(Json::size).collect()),
            ),
            (
                "worker_ns",
                Json::Array(report.worker_ns.into_iter().map(Json::int).collect()),
            ),
        ]));
        Some(Ok(BlockOutcome {
            statistics,
            free_pivots: split,
            back_substituted_rows: backward,
        }))
    }
}

#[cfg(feature = "research-multirow")]
fn multirow_report(mode: Option<&str>) -> Json {
    let Some(mode) = mode else {
        return Json::Null;
    };
    let census = zeebra::linalg::multirow::take_census();
    let matrices = census.matrices.iter().map(|m| {
        Json::object([
            ("rows", Json::size(m.rows)),
            ("columns", Json::size(m.columns)),
            ("first", Json::size(m.first)),
            ("target_entries", Json::size(m.target_entries)),
            ("bands", Json::size(m.bands)),
            ("partial_bands", Json::size(m.partial_bands)),
            ("pivot_applications", Json::size(m.pivot_applications)),
            ("pivot_reads", Json::size(m.pivot_reads)),
            ("entries_applied", Json::size(m.entries_applied)),
            ("entries_read", Json::size(m.entries_read)),
            ("lane_products", Json::size(m.lane_products)),
            (
                "reads_by_lanes",
                Json::Array(m.reads_by_lanes.iter().copied().map(Json::size).collect()),
            ),
            ("intra_band_pivots", Json::size(m.intra_band_pivots)),
            ("new_pivots", Json::size(m.new_pivots)),
            ("zero_rows", Json::size(m.zero_rows)),
            ("scratch_bytes", Json::size(m.scratch_bytes)),
        ])
    });
    Json::object([
        ("mode", Json::string(mode)),
        ("matrices", Json::Array(matrices.collect())),
    ])
}

#[cfg(not(feature = "research-multirow"))]
fn multirow_report(_: Option<&str>) -> Json {
    Json::Null
}

fn execute<T>(f: impl FnOnce() -> T) -> T {
    f()
}

fn statistics(s: &F4Statistics, measured: bool) -> Json {
    let time = |duration| {
        if measured {
            Json::nanos(duration)
        } else {
            Json::Null
        }
    };
    let t = s.stages;
    let c = t.construction_split;
    Json::object([
        ("total_ns", time(s.total)),
        ("symbolic_ns", time(t.symbolic)),
        ("construction_ns", time(t.construction)),
        ("elimination_ns", time(t.elimination)),
        ("forward_ns", time(t.forward)),
        ("backward_ns", time(t.backward)),
        ("extraction_ns", time(t.extraction)),
        ("interreduction_ns", time(t.interreduction)),
        ("other_ns", time(s.total.saturating_sub(t.sum()))),
        ("construction_collect_ns", time(c.collect)),
        ("construction_sort_ns", time(c.sort)),
        ("construction_map_ns", time(c.map)),
        ("construction_scatter_ns", time(c.scatter)),
        ("construction_scatter_rows_ns", time(c.scatter_rows)),
        ("construction_scatter_assemble_ns", time(c.scatter_assemble)),
        ("batches", Json::size(s.batches)),
        ("pairs_considered", Json::size(s.pairs_considered)),
        ("pairs_reduced", Json::size(s.pairs_reduced)),
        (
            "pair_multiples_removed",
            Json::size(s.pair_multiples_removed),
        ),
        ("elements_added", Json::size(s.elements_added)),
        ("empty_batches", Json::size(s.empty_batches)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        ("max_live_nonzeros", Json::size(s.max_live_nonzeros)),
        (
            "max_live_nonzeros_as_built",
            Json::size(s.max_live_nonzeros_as_built),
        ),
        ("row_operations", Json::size(s.row_operations)),
        ("reducer_rows_reused", Json::size(s.reducer_rows_reused)),
        ("divisor_queries", Json::size(s.divisor_queries)),
        ("divisor_scan_steps", Json::size(s.divisor_scan_steps)),
        ("peak_basis_elements", Json::size(s.peak_basis_elements)),
        ("peak_basis_terms", Json::size(s.peak_basis_terms)),
        (
            "degree_sequence",
            Json::Array(s.step_degrees.iter().map(|d| Json::int(*d)).collect()),
        ),
        (
            "candidate_reduction",
            Json::object([
                ("batches", Json::size(s.candidate_reduction.batches)),
                ("targets", Json::size(s.candidate_reduction.targets)),
                (
                    "coefficient_products",
                    Json::size(s.candidate_reduction.coefficient_products),
                ),
                (
                    "workspace_bytes",
                    Json::size(s.candidate_reduction.workspace_bytes),
                ),
                (
                    "reserved_entries",
                    Json::size(s.candidate_reduction.reserved_entries),
                ),
                (
                    "peak_sparse_capacity_entries",
                    Json::size(s.candidate_reduction.peak_sparse_capacity_entries),
                ),
                (
                    "fallback_batches",
                    Json::size(s.candidate_reduction.fallback_batches),
                ),
            ]),
        ),
        ("full_statistics", Json::string(format!("{s:#?}"))),
    ])
}

fn run<const N: usize, F: KnownOrder + Send + Sync>(
    modulus: u64,
    measured: bool,
    measure_work: bool,
    discovery: bool,
    mode: RunMode<'_>,
    problem: &str,
) {
    let RunMode {
        workers,
        dynamic,
        backward,
        whole_route,
        symbolic,
        multirow,
        forward_workers,
    } = mode;
    assert!(
        multirow.is_none() || (whole_route.is_none() && workers.is_none() && backward.is_none()),
        "--multirow requires production serial reduction"
    );
    assert!(
        whole_route.is_none() || symbolic.is_none(),
        "whole-route requires production symbolic policy"
    );
    let order = MonomialOrder::GradedReverseLexicographic;
    let input = corpus::instance(problem, modulus, order)
        .or_else(|| zeebra::grobner::external::public_corpus::instance(problem, modulus, order))
        .expect("published corpus problem");
    let entry = corpus::ladder()
        .into_iter()
        .chain(zeebra::grobner::external::public_corpus::entries())
        .find(|e| e.name == input.name)
        .unwrap();
    assert_eq!(entry.digest_at(modulus), Some(input.digest().as_str()));
    assert_eq!(input.variables.len(), N);
    let names: [&str; N] = std::array::from_fn(|i| input.variables[i].as_str());
    let system: Vec<MultivariatePolynomial<N, F>> = input
        .system
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect();
    let options = (F4Options::conventional()).configured(|options| {
        options.diagnostics = F4Diagnostics {
            measure_stages: measured,
            ..F4Diagnostics::default()
        };
        options.parallel = F4Parallel {
            forward: forward_policy(forward_workers),
            symbolic: symbolic_policy(forward_workers),
        };
        options.pairs = F4Pairs {
            // #831: `original` and `order` are the pre-dedup arm; no flag is the shipping default.
            pair_multiples: match symbolic {
                Some("original" | "order") => zeebra::grobner::PairMultiples::Every,
                Some(_) => zeebra::grobner::PairMultiples::Distinct,
                None => F4Options::conventional().pairs.pair_multiples,
            },
            ..F4Pairs::default()
        };
    });
    let forward_report = forward_workers.map(Json::size).unwrap_or(Json::Null);
    if let Some(route) = whole_route {
        println!(
            "{}",
            Json::object([
                ("checkpoint", Json::string("input")),
                ("digest", Json::string(input.digest())),
                ("modulus", Json::int(modulus)),
                ("problem", Json::string(problem)),
            ])
            .to_json()
            .replace('\n', "")
        );
        let Json::Object(mut fields) =
            whole_route::profile(&system, &names, &options, route, measure_work)
        else {
            unreachable!()
        };
        fields.extend([
            ("modulus".into(), Json::int(modulus)),
            ("problem".into(), Json::string(problem)),
            ("digest".into(), Json::string(input.digest())),
            ("measured".into(), Json::Bool(measured)),
            ("forward_workers".into(), forward_report.clone()),
            (
                "field_type".into(),
                Json::string(std::any::type_name::<F>()),
            ),
            ("options".into(), Json::string(format!("{options:?}"))),
            (
                "peak_rss_bytes".into(),
                zeebra::util::peak_resident_bytes()
                    .map(Json::int)
                    .unwrap_or(Json::Null),
            ),
            (
                "input".into(),
                Json::object([
                    (
                        "variables",
                        Json::Array(input.variables.iter().cloned().map(Json::string).collect()),
                    ),
                    (
                        "generators",
                        Json::Array(input.system.iter().cloned().map(Json::string).collect()),
                    ),
                ]),
            ),
        ]);
        println!("{}", Json::Object(fields).to_json().replace('\n', ""));
        return;
    }
    let started = Instant::now();
    #[cfg(feature = "research-work")]
    let mut observer = workers.map(|workers| ConcurrentObserver {
        backward,
        config: zeebra::linalg::concurrent::Config {
            workers,
            schedule: if dynamic {
                zeebra::linalg::concurrent::Schedule::Dynamic
            } else {
                zeebra::linalg::concurrent::Schedule::Static
            },
            measure_work,
            ..Default::default()
        },
        batches: Vec::new(),
        fallbacks: 0,
    });
    #[cfg(feature = "research-work")]
    let mut selective =
        backward
            .filter(|_| workers.is_none())
            .map(|mode| selective_backward::Observer {
                mode,
                detailed: measure_work,
                batches: Vec::new(),
            });
    let solve = || {
        #[cfg(feature = "research-work")]
        if let Some(observer) = selective.as_mut() {
            return zeebra::grobner::f4::f4_observed(&system, order, &options, observer)
                .expect("selective backward corpus computation failed");
        }
        #[cfg(feature = "research-work")]
        if let Some(observer) = observer.as_mut() {
            return zeebra::grobner::f4::f4_observed(&system, order, &options, observer)
                .expect("bounded concurrent corpus computation failed");
        }
        f4_with_options(&system, order, &options).expect("corpus computation failed")
    };
    #[cfg(feature = "research-work")]
    let mut symbolic_report = None;
    #[cfg(feature = "research-work")]
    let solve = || {
        if let Some(mode) = symbolic {
            let (result, report) = zeebra::grobner::f4::live_symbolic::observe(
                zeebra::grobner::f4::live_symbolic::Policy {
                    order_initial: matches!(mode, "order" | "both"),
                },
                system.len(),
                solve,
            );
            symbolic_report = Some(report);
            result
        } else {
            execute(solve)
        }
    };
    #[cfg(feature = "research-multirow")]
    let multirow_mode = match multirow {
        Some("band4") => zeebra::linalg::multirow::Mode::Band4,
        Some("lanes4") => zeebra::linalg::multirow::Mode::Lanes4,
        _ => zeebra::linalg::multirow::Mode::Single,
    };
    #[cfg(feature = "research-multirow")]
    let solve = || zeebra::linalg::multirow::with_mode(multirow_mode, solve);
    #[cfg(not(feature = "research-multirow"))]
    assert!(
        multirow.is_none(),
        "--multirow requires --features research-multirow"
    );
    #[cfg(feature = "research-work")]
    let ((basis, stats), work) = if measure_work {
        let (result, report) = if discovery {
            zeebra::linalg::work::measure_discovery(solve)
        } else {
            zeebra::linalg::work::measure(solve)
        };
        (result, Some(report))
    } else {
        (execute(solve), None)
    };
    #[cfg(not(feature = "research-work"))]
    let (basis, stats) = {
        assert!(
            symbolic.is_none(),
            "--symbolic requires --features research-work"
        );
        assert!(
            backward.is_none(),
            "--backward requires --features research-work"
        );
        assert!(!discovery, "--discovery requires --features research-work");
        assert!(
            workers.is_none(),
            "--workers requires --features research-work"
        );
        assert!(!measure_work, "--work requires --features research-work");
        execute(solve)
    };
    let elapsed = started.elapsed();
    #[cfg(feature = "research-work")]
    let work = work.map_or(Json::Null, |report| report.json());
    #[cfg(not(feature = "research-work"))]
    let work = Json::Null;
    #[cfg(feature = "research-work")]
    let parallel = observer.map_or(Json::Null, |observer| {
        Json::object([
            ("workers", Json::size(observer.config.workers)),
            (
                "backward_mode",
                Json::string(observer.backward.unwrap_or("full")),
            ),
            ("dynamic", Json::Bool(dynamic)),
            ("fallbacks", Json::size(observer.fallbacks)),
            ("batches", Json::Array(observer.batches)),
        ])
    });
    #[cfg(not(feature = "research-work"))]
    let parallel = {
        let _ = dynamic;
        Json::Null
    };
    #[cfg(feature = "research-work")]
    let backward_report = selective.map_or(Json::Null, |o| {
        Json::object([
            ("mode", Json::string(o.mode)),
            ("batches", Json::Array(o.batches)),
        ])
    });
    #[cfg(not(feature = "research-work"))]
    let backward_report = Json::Null;
    #[cfg(feature = "research-work")]
    let symbolic_report = symbolic_report.map_or(Json::Null, |r| {
        Json::object([
            ("mode", Json::string(symbolic.unwrap())),
            ("initial_generators", Json::size(r.initial_generators)),
            ("batches", Json::size(r.batches)),
            ("offered_seeds", Json::size(r.offered_seeds)),
            ("retained_seeds", Json::size(r.retained_seeds)),
            ("peak_seed_capacity", Json::size(r.peak_seed_capacity)),
            ("peak_order_capacity", Json::size(r.peak_order_capacity)),
        ])
    });
    #[cfg(not(feature = "research-work"))]
    let symbolic_report = Json::Null;
    let mut basis: Vec<_> = basis
        .iter()
        .map(|p| polynomial_to_string(p, &names, order))
        .collect();
    basis.sort();
    println!(
        "{}",
        Json::object([
            ("modulus", Json::int(modulus)),
            ("problem", Json::string(problem)),
            ("digest", Json::string(input.digest())),
            ("measured", Json::Bool(measured)),
            ("forward_workers", forward_report),
            ("work", work),
            ("parallel", parallel),
            ("backward", backward_report),
            ("symbolic", symbolic_report),
            ("multirow", multirow_report(multirow)),
            ("field_type", Json::string(std::any::type_name::<F>())),
            ("options", Json::string(format!("{options:?}"))),
            ("f4_call_ns", Json::nanos(elapsed)),
            (
                "peak_rss_bytes",
                zeebra::util::peak_resident_bytes()
                    .map(Json::int)
                    .unwrap_or(Json::Null)
            ),
            (
                "input",
                Json::object([
                    (
                        "variables",
                        Json::Array(input.variables.iter().cloned().map(Json::string).collect())
                    ),
                    (
                        "generators",
                        Json::Array(input.system.iter().cloned().map(Json::string).collect())
                    ),
                ])
            ),
            ("statistics", statistics(&stats, measured)),
            (
                "basis",
                Json::Array(basis.into_iter().map(Json::string).collect())
            ),
        ])
        .to_json()
    );
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "dispatch") {
        assert_eq!(args.len(), 2, "usage: mq10_profile dispatch WORKERS");
        let workers: usize = args[1].parse().unwrap();
        assert!((1..=64).contains(&workers));
        let samples = (0..16)
            .map(|_| {
                let started = Instant::now();
                std::thread::scope(|scope| {
                    for _ in 0..workers {
                        scope.spawn(|| std::hint::black_box(()));
                    }
                });
                Json::nanos(started.elapsed())
            })
            .collect();
        println!(
            "{}",
            Json::object([
                ("workers", Json::size(workers)),
                ("samples_ns", Json::Array(samples))
            ])
            .to_json()
        );
        return;
    }
    let modulus: u64 = args
        .first()
        .expect("usage: mq10_profile MODULUS [--stages] [--work | --discovery] [--workers=P] [--schedule=dynamic|static] [--backward=full|dense-all|dense-selected] [--symbolic=original|order|dedup|both] [--whole-route=fglm|direct] [--forward-workers=N] [--multirow=single|band4|lanes4]")
        .parse()
        .unwrap();
    assert!(
        args[1..].iter().all(|s| s == "--stages"
            || s == "--work"
            || s == "--discovery"
            || s.starts_with("--workers=")
            || s.starts_with("--forward-workers=")
            || s.starts_with("--problem=")
            || s.starts_with("--backward=")
            || s.starts_with("--whole-route=")
            || s.starts_with("--symbolic=")
            || s.starts_with("--multirow=")
            || s == "--schedule=dynamic"
            || s == "--schedule=static")
            && args[1..]
                .iter()
                .collect::<std::collections::HashSet<_>>()
                .len()
                == args.len() - 1,
        "unexpected argument"
    );
    let measured = args.iter().any(|s| s == "--stages");
    let discovery = args.iter().any(|s| s == "--discovery");
    assert!(
        !(discovery && args.iter().any(|s| s == "--work")),
        "choose --work or --discovery"
    );
    let measure_work = discovery || args.iter().any(|s| s == "--work");
    let worker_args: Vec<_> = args
        .iter()
        .filter_map(|s| s.strip_prefix("--workers="))
        .collect();
    assert!(worker_args.len() <= 1, "one worker count required");
    let workers = worker_args
        .first()
        .map(|s| s.parse::<usize>().expect("integer workers"));
    assert!(workers != Some(0), "workers must be positive");
    let schedules: Vec<_> = args
        .iter()
        .filter(|s| s.starts_with("--schedule="))
        .collect();
    assert!(
        schedules.len() <= 1 && (schedules.is_empty() || workers.is_some()),
        "one schedule requires workers"
    );
    assert!(
        !discovery || workers.is_none(),
        "discovery observes the serial control only"
    );
    let dynamic = !args.iter().any(|s| s == "--schedule=static");
    let problems: Vec<_> = args
        .iter()
        .filter_map(|s| s.strip_prefix("--problem="))
        .collect();
    assert!(problems.len() <= 1, "one problem required");
    let problem = problems.first().copied().unwrap_or("mq-random-10");
    let backwards: Vec<_> = args
        .iter()
        .filter_map(|s| s.strip_prefix("--backward="))
        .collect();
    assert!(backwards.len() <= 1, "one backward policy required");
    let backward = backwards.first().copied();
    assert!(
        backward.is_none_or(|p| matches!(p, "full" | "dense-all" | "dense-selected")),
        "unknown backward policy"
    );
    assert!(
        backward.is_none() || (!discovery && (workers.is_none() || backward != Some("dense-all"))),
        "dense-all requires serial forward; backward policies exclude discovery"
    );
    let symbolics: Vec<_> = args
        .iter()
        .filter_map(|s| s.strip_prefix("--symbolic="))
        .collect();
    assert!(symbolics.len() <= 1, "one symbolic policy required");
    let symbolic = symbolics.first().copied();
    assert!(
        symbolic.is_none_or(|s| matches!(s, "original" | "order" | "dedup" | "both")),
        "unknown symbolic policy"
    );
    let forward_args: Vec<_> = args
        .iter()
        .filter_map(|s| s.strip_prefix("--forward-workers="))
        .collect();
    assert!(forward_args.len() <= 1, "one forward worker count required");
    let forward_workers = forward_args
        .first()
        .map(|s| s.parse::<usize>().expect("integer forward workers"));
    assert!(
        forward_workers != Some(0),
        "forward workers must be positive"
    );
    assert!(
        forward_workers.is_none() || workers.is_none(),
        "--forward-workers sets production F4; --workers is the research observer"
    );
    let mode = RunMode {
        forward_workers,
        workers,
        dynamic,
        backward,
        whole_route: args.iter().find_map(|s| s.strip_prefix("--whole-route=")),
        symbolic,
        multirow: args.iter().find_map(|s| s.strip_prefix("--multirow=")),
    };
    assert!(
        mode.multirow
            .is_none_or(|m| matches!(m, "single" | "band4" | "lanes4")),
        "unknown multirow mode"
    );
    assert!(
        mode.whole_route
            .is_none_or(|r| matches!(r, "direct" | "fglm")),
        "unknown whole route"
    );
    assert!(
        mode.whole_route.is_none() || (workers.is_none() && backward.is_none() && !discovery),
        "whole-route requires production serial reduction"
    );
    macro_rules! run_field {
        ($field:ty) => {
            match problem {
                "mq-random-10" => {
                    run::<10, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "mq-random-14" => {
                    run::<14, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "katsura-6" => {
                    run::<6, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "katsura-11" => {
                    run::<11, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "public-eco-4" => {
                    run::<4, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "public-noon-3" | "public-reimer-3" => {
                    run::<3, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                "cyclic-5" => {
                    run::<5, $field>(modulus, measured, measure_work, discovery, mode, problem)
                }
                _ => panic!("supported problems: mq-random-10, mq-random-14, katsura-6, katsura-11, cyclic-5, public-eco-4, public-noon-3, public-reimer-3"),
            }
        };
    }
    match modulus {
        32003 => run_field!(Zp32003),
        2147483647 => run_field!(Zp2147483647),
        _ => panic!("supported moduli: 32003, 2147483647"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    // --forward-workers=1 is serial F4 and N caps the adaptive default; absent keeps the default.
    #[test]
    fn forward_workers_select_the_forward_policy() {
        use zeebra::grobner::f4::ParallelForward;
        assert_eq!(forward_policy(Some(1)), ParallelForward::Serial);
        assert_eq!(
            forward_policy(Some(16)),
            ParallelForward::Auto { max_workers: 16 }
        );
        assert_eq!(
            forward_policy(None),
            F4Options::conventional().parallel.forward
        );
    }

    // --forward-workers=N caps the symbolic team at N as well; absent keeps the default (#891).
    #[test]
    fn forward_workers_cap_the_symbolic_team() {
        use zeebra::grobner::ParallelSymbolic;
        assert_eq!(symbolic_policy(Some(1)), ParallelSymbolic::Serial);
        assert_eq!(
            symbolic_policy(Some(4)),
            ParallelSymbolic::Auto { max_workers: 4 }
        );
        assert_eq!(
            symbolic_policy(None),
            F4Options::conventional().parallel.symbolic
        );
    }

    // A whole-route request must reject a symbolic override rather than silently ignore it.
    #[test]
    #[should_panic(expected = "whole-route requires production symbolic policy")]
    fn whole_route_rejects_symbolic_policy() {
        run::<3, Zp32003>(
            32003,
            false,
            false,
            false,
            RunMode {
                workers: None,
                dynamic: true,
                backward: None,
                whole_route: Some("fglm"),
                symbolic: Some("both"),
                multirow: None,
                forward_workers: None,
            },
            "public-noon-3",
        );
    }

    // Forward/backward refinements aggregate without being counted twice in elimination.
    #[test]
    fn production_elimination_refinements_are_not_a_second_stage() {
        let mut timings = zeebra::grobner::f4::StageTimings::default();
        timings.elimination = Duration::from_millis(7);
        timings.forward = Duration::from_millis(5);
        timings.backward = Duration::from_millis(2);
        let mut accumulated = zeebra::grobner::f4::StageTimings::default();
        accumulated.add(&timings);
        assert_eq!(accumulated.sum(), Duration::from_millis(7));
        assert_eq!(
            accumulated.forward + accumulated.backward,
            accumulated.elimination
        );
    }

    // Selective and all-target research policies return the exact ordinary basis and pair schedule.
    #[cfg(feature = "research-work")]
    #[test]
    fn backward_policies_preserve_complete_solves() {
        use zeebra::grobner::{
            benchmark_systems::{cyclic, katsura},
            f4::f4_observed,
        };
        for system in [cyclic::<4, Zp32003>(), katsura::<4, Zp32003>()] {
            for order in [
                MonomialOrder::GradedReverseLexicographic,
                MonomialOrder::Lexicographic,
            ] {
                let options = F4Options::conventional();
                let (expected, original) = f4_with_options(&system, order, &options).unwrap();
                for mode in ["full", "dense-all", "dense-selected"] {
                    let mut observer = selective_backward::Observer {
                        mode,
                        detailed: true,
                        batches: Vec::new(),
                    };
                    let (basis, actual) =
                        f4_observed(&system, order, &options, &mut observer).unwrap();
                    assert_eq!(basis, expected, "{mode}");
                    assert_eq!(actual.batches, original.batches);
                    assert_eq!(actual.step_degrees, original.step_degrees);
                    assert!(!observer.batches.is_empty());
                }
            }
        }
    }

    // Concurrent forward pivots compose with candidate-only backward reduction without changing a basis.
    #[cfg(feature = "research-work")]
    #[test]
    fn concurrent_forward_accepts_selective_backward() {
        use zeebra::grobner::{
            benchmark_systems::{cyclic, katsura},
            f4::f4_observed,
        };
        for system in [cyclic::<4, Zp32003>(), katsura::<4, Zp32003>()] {
            let options = F4Options::conventional();
            let order = MonomialOrder::GradedReverseLexicographic;
            let expected = f4_with_options(&system, order, &options).unwrap().0;
            for workers in [1, 4] {
                let mut observer = ConcurrentObserver {
                    config: zeebra::linalg::concurrent::Config {
                        workers,
                        ..Default::default()
                    },
                    backward: Some("dense-selected"),
                    batches: Vec::new(),
                    fallbacks: 0,
                };
                let actual = f4_observed(&system, order, &options, &mut observer)
                    .unwrap()
                    .0;
                assert_eq!(actual, expected);
                assert_eq!(observer.fallbacks, 0);
            }
        }
    }

    // Refining timers are excluded from the partition, so stage shares never double count them.
    #[test]
    fn stage_partition_excludes_refinements() {
        let mut s = F4Statistics {
            total: Duration::from_millis(20),
            ..Default::default()
        };
        s.stages.symbolic = Duration::from_millis(3);
        s.stages.construction = Duration::from_millis(4);
        s.stages.construction_split.scatter = Duration::from_millis(4);
        s.stages.elimination = Duration::from_millis(8);
        s.stages.extraction = Duration::from_millis(1);
        s.stages.interreduction = Duration::from_millis(2);
        s.stages.interreduction_reduce = Duration::from_millis(2);
        let report = statistics(&s, true);
        assert_eq!(
            report.get("other_ns").and_then(Json::as_int),
            Some(2_000_000)
        );
        assert_eq!(
            report.get("total_ns").and_then(Json::as_int),
            Some(20_000_000)
        );
    }

    // Disabled clocks remain absent rather than publishing zero as a measured stage duration.
    #[test]
    fn disabled_clocks_are_absent() {
        assert_eq!(
            statistics(&F4Statistics::default(), false).get("total_ns"),
            Some(&Json::Null)
        );
    }
}
