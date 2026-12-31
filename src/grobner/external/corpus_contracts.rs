//! Published ladder contracts against the public F4, dispatch and FGLM APIs.

use crate::grobner::FglmOptions;
#[cfg(feature = "external-runners")]
use crate::{
    fields::{Zp2147483647, Zp32003},
    grobner::{
        f4::{f4_reported, F4Error, F4Options, MonicBasis, ReducerCache},
        signature_route, CriticalPair, ParallelForward, ParallelSymbolic, ShippingReason,
        SignatureRoute, SIGNATURE_CROSSOVER_WORKERS,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

/// The planted MQ family's quotient dimension is `2^N`, and the corpus reaches N = 14.
///
/// Pinned at N = 6 against a run: `conversion.rs`'s own tests convert `planted::<6>` and
/// assert `quotient_dimension == 64`. §10.3 of `docs/MILESTONE-FGLM-SOLVING.md` records the
/// identity across the family — 64, 1024, 4096, 16384 at N = 6, 10, 12, 14 — which is also the
/// solution count, since those ideals are radical with every zero rational.
const PLANTED_QUOTIENT_DIMENSIONS: &[(&str, usize)] = &[
    ("mq-planted-6", 64),
    ("mq-planted-10", 1_024),
    ("mq-planted-14", 16_384),
];

/// The corpus holds rungs past the recommended cap, and these are they.
///
/// The relationship #348 wants written down where a test can break it. The corpus **already**
/// exceeds the cap and that is correct: `mq-planted-14`'s conversion is a limit stop while the
/// direct lex route solves the same instance, so the budget is doing its job. What must not
/// recur is the relationship being asserted nowhere — adding a planted rung, or lowering the
/// cap, fails this.
#[test]
fn test_the_corpus_reaches_past_the_recommended_cap() {
    let cap = FglmOptions::recommended().max_quotient_dimension;
    let largest = PLANTED_QUOTIENT_DIMENSIONS
        .iter()
        .map(|(_name, dimension)| *dimension)
        .max()
        .expect("a nonempty table");

    assert!(
        largest > cap,
        "the table's largest dimension {largest} is within the cap {cap}; if the corpus really \
         shrank, this test and the cap's doc comment both need rewriting"
    );
    assert_eq!(largest, 16_384, "#261's cross-library rung");

    // Which rungs are inside and which are outside, so the split is data rather than prose.
    let (within, beyond): (Vec<_>, Vec<_>) = PLANTED_QUOTIENT_DIMENSIONS
        .iter()
        .partition(|(_name, dimension)| *dimension <= cap);
    assert_eq!(
        within.iter().map(|(name, _)| *name).collect::<Vec<_>>(),
        vec!["mq-planted-6", "mq-planted-10"]
    );
    assert_eq!(
        beyond.iter().map(|(name, _)| *name).collect::<Vec<_>>(),
        vec!["mq-planted-14"]
    );
}

/// Every planted rung on the ladder has a declared quotient dimension, and the figures agree.
///
/// The anti-staleness half, and the #333 lesson applied: a statement about the corpus that
/// lives outside the corpus has to be pinned to it, or the next expansion falsifies it in
/// silence. Adding `mq-planted-18` fails here until its dimension is declared and the cap
/// relationship above is reconsidered.
///
/// The **figures** are pinned too, not only the names. `CorpusEntry::quotient_dimension` now
/// carries the same numbers, and a second copy that nothing compares is the duplication #333
/// is about: a corpus figure corrected here and not there would leave the cap argument above
/// reasoning from the stale one.
#[test]
#[cfg(feature = "external-runners")]
fn test_every_planted_rung_has_a_declared_quotient_dimension() {
    let declared: Vec<&str> = PLANTED_QUOTIENT_DIMENSIONS
        .iter()
        .map(|(name, _)| *name)
        .collect();
    let ladder = crate::grobner::external::corpus::ladder();
    let planted: Vec<&crate::grobner::external::corpus::CorpusEntry> = ladder
        .iter()
        .filter(|entry| entry.family == "mq-planted")
        .collect();
    let on_the_ladder: Vec<String> = planted.iter().map(|entry| entry.name.to_string()).collect();

    assert_eq!(
        on_the_ladder, declared,
        "the ladder's planted rungs and the declared dimensions have diverged"
    );
    for (entry, (name, dimension)) in planted.iter().zip(PLANTED_QUOTIENT_DIMENSIONS) {
        assert_eq!(
            entry.quotient_dimension,
            Some(*dimension as u64),
            "{name}: the corpus and the figure this cap argument reads have diverged"
        );
    }
}

/// Zero-dimensional rungs whose quotient dimension is **not** recorded, and the reason.
///
/// Exactly one, and it is not an oversight: `mq-random-14`'s *basis* does not finish in this
/// tree, so there is no conversion to read a dimension off. Zeebra stops at 20 006 072 live
/// nonzero entries after 34.4 s and Singular hits its 60 s wall
/// (`research/competitive/COMPETITIVE.md`), on the basis alone and before any order
/// conversion. Unlike the other rungs #473 named, all of which now carry a figure, this one
/// cannot be closed by recording something somebody already knows.
///
/// **Named individually rather than exempted by family**, which is the whole point: a rung
/// added without a dimension fails the test below instead of joining a silent exemption.
#[cfg(feature = "external-runners")]
const UNDECLARED_ZERO_DIMENSIONAL: &[&str] = &["mq-random-14"];

/// Every zero-dimensional rung on the **whole** ladder declares a quotient dimension.
///
/// #473: the planted test above covers three of the ladder's rungs because the planted
/// family's dimension is an identity in `N`. The envelope assertion it exists for is about the
/// corpus and not about one family, so a rung of another family added with no dimension used
/// to trip nothing. Every such rung now carries one, so the assertion widens to all of them
/// with [`UNDECLARED_ZERO_DIMENSIONAL`] as the one named exception.
///
/// The converse is asserted in the same pass, because it is the error that would make the
/// first half vacuous: a **positive-dimensional** ideal has no finite quotient dimension, so a
/// figure on one of those rungs is a figure about something else. `cyclic-4`, `cyclic-8` and
/// `cyclic-9` are the rungs this holds for.
#[test]
#[cfg(feature = "external-runners")]
fn test_every_zero_dimensional_rung_declares_a_quotient_dimension() {
    let mut undeclared: Vec<&str> = Vec::new();
    let mut positive_dimensional = 0usize;
    for entry in crate::grobner::external::corpus::ladder() {
        match (entry.zero_dimensional, entry.quotient_dimension) {
            (true, Some(dimension)) => assert!(
                dimension > 0,
                "{}: a zero-dimensional ideal has a nonzero quotient dimension",
                entry.name
            ),
            (true, None) => undeclared.push(entry.name),
            (false, None) => positive_dimensional += 1,
            (false, Some(dimension)) => panic!(
                "{}: positive-dimensional, so it has no finite quotient dimension, yet it \
                 declares {}",
                entry.name, dimension
            ),
        }
    }
    assert_eq!(
        undeclared, UNDECLARED_ZERO_DIMENSIONAL,
        "a zero-dimensional rung with no declared quotient dimension is outside the envelope \
         assertion; record its dimension, or name it and say why it cannot be recorded"
    );
    assert_eq!(
        positive_dimensional, 3,
        "cyclic-4, cyclic-8 and cyclic-9; a change here means the ladder's shape moved"
    );
}

/// `mq-random-10`'s live-entry peak sits far under the default cap, which it used to cross — #490.
///
/// #322 recorded this instance stopping at **20 000 277** live entries against the 20 000 000
/// cap — over by 0.0014%, one of three workloads whose refusal was a coincidence rather than a
/// policy. #575's defaults changed the computation underneath that: with each batch left reduced
/// the matrices are smaller, and the peak fell to 3 933 045. Candidate-only backward reduction
/// (`268d58ff`, #757) took it to 1 164 559, and seeding each repeated pair multiple once
/// (`da5b658c`, #841) to 1 145 545 on one thread (#2135). Promoting the first candidate on a
/// quadratic batch, a `conventional` default since `fe51d5a6` (#2459), takes it to 728 462;
/// with `promote_first_on_quadratic` off it reads 1 145 545 again (#2622). Keeping the oldest pair
/// of an equal-lcm class (`740a76bf`, #2511) takes it to **694 975**, 28x under the cap (#2386).
///
/// So the question #490 asks of this workload is answered and the answer is that there is no
/// longer anything to answer: the cap does not bind here at any of the three settings below, and
/// raising it would change nothing. Asserted rather than recorded in prose because the figure is
/// exact — a live-entry count is a counter, identical on any machine and under any load — and
/// because a default that moved it back would otherwise be invisible.
///
/// `#[ignore]` for cost, not for confidence: four runs of the instance is minutes in a debug
/// build. The nightly optimized job runs it, and `docs/research/f4-resource-scaling.md` §14
/// carries the figure.
#[test]
#[ignore]
#[cfg(feature = "external-runners")]
fn test_mq_random_10_no_longer_approaches_the_live_entry_cap() {
    use crate::grobner::external::corpus::{instance, REFERENCE_CHARACTERISTIC};
    type G = Zp2147483647;
    let built = instance(
        "mq-random-10",
        REFERENCE_CHARACTERISTIC,
        MonomialOrder::GradedReverseLexicographic,
    )
    .expect("a corpus rung");
    let names: Vec<&str> = built.variables.iter().map(String::as_str).collect();
    let mut compiled = [""; 10];
    compiled.copy_from_slice(&names[..10]);
    let system: Vec<MultivariatePolynomial<10, G>> = built
        .system
        .iter()
        .map(|t| MultivariatePolynomial::parse(t, compiled).expect("renders"))
        .collect();

    // Three caps spanning the default and the 25 000 000 that #490's 400 MB would buy. The peak is
    // a property of the computation, so all three must agree — a peak that moved with the cap
    // would mean the budget was shaping the work rather than bounding it. Serial, because the
    // count is exact only on one thread: under the default parallel forward elimination (#813)
    // how many rows are live at once depends on scheduling, and four runs at `56d2eb18` read
    // 1 513 608 to 1 518 297. The pin is `740a76bf`'s (#2511, #2386); see the doc comment.
    for entries in [20_000_000usize, 25_000_000, 64_000_000] {
        let options = F4Options::conventional()
            .with_live_entries::<G>(entries)
            .configured(|o| o.parallel = crate::grobner::F4Parallel::baseline());
        let (result, statistics) =
            f4_reported(&system, MonomialOrder::GradedReverseLexicographic, &options);
        assert!(
            result.is_ok(),
            "the default cap no longer binds on this instance, so no setting of it should refuse"
        );
        assert_eq!(
            statistics.max_live_nonzeros, 694_975,
            "the peak is the computation's, not the cap's, at cap {entries}"
        );
    }

    // The default, parallel, configuration is not exact, but it is still far under the cap.
    let (result, statistics) = f4_reported(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        &F4Options::conventional().with_live_entries::<G>(20_000_000),
    );
    assert!(
        result.is_ok(),
        "the default cap does not bind in parallel either"
    );
    assert!(
        statistics.max_live_nonzeros < 4_000_000,
        "the parallel peak {} is no longer far under the 20 000 000 cap",
        statistics.max_live_nonzeros
    );
}

// Public random MQ construction reports the same exact demand through entry and byte budgets.
#[test]
#[cfg(feature = "external-runners")]
fn test_public_mq_refusal_reports_full_construction_demand() {
    use crate::grobner::{external::corpus::random_mq_instance, f4::build_batch_matrix};

    let order = MonomialOrder::GradedReverseLexicographic;
    let instance = random_mq_instance(20, 0, 2147483647, order);
    let variables = std::array::from_fn(|i| instance.variables[i].as_str());
    let system: Vec<MultivariatePolynomial<20, Zp2147483647>> = instance
        .system
        .iter()
        .map(|p| MultivariatePolynomial::parse(p, variables).unwrap())
        .collect();
    let basis = MonicBasis::new(&system, order);
    let pairs = [CriticalPair::new(&system, 0, 1, order)];
    let options = F4Options::conventional();
    let full = build_batch_matrix(
        &basis,
        &pairs,
        order,
        &options,
        &mut ReducerCache::new(options.reduction.reducer_cache),
    )
    .unwrap();
    let demand = full.matrix.nonzeros();
    assert!(demand > 4);
    for limit in [1, demand / 2, demand - 1] {
        let capped = options.clone().with_live_entries::<Zp2147483647>(limit);
        let error = build_batch_matrix(
            &basis,
            &pairs,
            order,
            &capped,
            &mut ReducerCache::new(capped.reduction.reducer_cache),
        )
        .unwrap_err();
        assert_eq!(
            error,
            F4Error::TooManyNonzeros {
                nonzeros: demand,
                limit
            }
        );
        let byte_limit = limit * F4Options::bytes_per_entry::<Zp2147483647>();
        let capped = options
            .clone()
            .configured(|o| o.limits.max_live_bytes = byte_limit);
        let error = build_batch_matrix(
            &basis,
            &pairs,
            order,
            &capped,
            &mut ReducerCache::new(capped.reduction.reducer_cache),
        )
        .unwrap_err();
        assert_eq!(
            error,
            F4Error::TooManyLiveBytes {
                bytes: demand * F4Options::bytes_per_entry::<Zp2147483647>(),
                limit: byte_limit
            }
        );
    }
}

/// MQ10 from the published ladder, the development row the crossover exists for, crosses at four
/// workers at both of its fields and keeps the signature engine below that.
#[cfg(feature = "external-runners")]
#[test]
fn test_mq10_crosses_at_four_workers_at_both_fields() {
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    fn mq10<F: FiniteField>(modulus: u64) {
        let instance = crate::grobner::external::corpus::instance("mq-random-10", modulus, GREVLEX)
            .expect("ladder row");
        let names: [&str; 10] = std::array::from_fn(|i| instance.variables[i].as_str());
        let system: Vec<MultivariatePolynomial<10, F>> = instance
            .system
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, names).expect("parses"))
            .collect();
        for count in [1, 2, 3, 4, 8, 16] {
            let options = F4Options::conventional().configured(|o| {
                o.parallel.forward = ParallelForward::Forced { workers: count };
                o.parallel.symbolic = if count == 1 {
                    ParallelSymbolic::Serial
                } else {
                    ParallelSymbolic::Auto { max_workers: count }
                };
            });
            let report = signature_route(&system, GREVLEX, &options).expect("graded");
            assert!(report.features.infinity_witness.is_some());
            let crossed = report.route == SignatureRoute::Shipping(ShippingReason::WorkerCrossover);
            assert_eq!(
                crossed,
                count >= SIGNATURE_CROSSOVER_WORKERS,
                "{count} workers, {:?}",
                report.features
            );
        }
    }
    mq10::<Zp32003>(32003);
    mq10::<Zp2147483647>(2147483647);
}
