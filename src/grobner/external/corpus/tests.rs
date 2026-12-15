use super::{
    ceilings, corroboration, corroboration_for, dense_mq_instance, dense_mq_point, dense_mq_shaped,
    instance, ladder, manifest, CorpusEntry, Corroboration, Rung, ALTERNATE_CHARACTERISTIC,
    KOALABEAR_CHARACTERISTIC, REFERENCE_CHARACTERISTIC, SMALL_PRIME_CHARACTERISTIC,
    WIDE_64_CHARACTERISTIC,
};
use crate::{
    fields::Zp2147483647,
    grobner::{
        benchmark_systems::{cyclic, katsura},
        external::Task,
        transform::satisfies,
    },
    MonomialOrder, MultivariatePolynomial, One, Zero,
};
use std::collections::BTreeSet;

type F = Zp2147483647;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// `["x1", ..., "xN"]`, which is what `parse` wants and what every engine's files use.
fn names<const N: usize>() -> [&'static str; N] {
    // Sixteen is enough for every rung in the ladder; a wider one must extend this rather
    // than silently truncate, which `copy_from_slice` enforces by panicking.
    const ALL: [&str; 16] = [
        "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
        "x15", "x16",
    ];
    let mut out = [""; N];
    out.copy_from_slice(&ALL[..N]);
    out
}

/// Parse a set of generator strings over the reference field, canonicalized by Zeebra's own
/// renderer so the comparison is between polynomials rather than between two spellings of one.
fn parse_set<const N: usize>(generators: &[&str]) -> BTreeSet<String> {
    let names = names::<N>();
    generators
        .iter()
        .map(|text| {
            let polynomial: MultivariatePolynomial<N, F> =
                MultivariatePolynomial::parse(text, names).expect("parses");
            crate::grobner::differential::polynomial_to_string(&polynomial, &names, GREVLEX)
        })
        .collect()
}

/// `katsura::<6>` is msolve's distributed `kat6`, generator for generator.
///
/// **Resolves the Katsura indexing hazard empirically.** The literature's "Katsura-n" has
/// n + 1 variables, so a name can mean either number; msolve's own `input_files/kat6-31.ms`
/// declares six variables and is this system, which fixes msolve as naming by variable count
/// and agreeing with Zeebra's const-generic parameter. Generator *order* differs — msolve puts
/// the linear equation first and Zeebra last — so the comparison is between sets, which is
/// right: a generating set is a set.
#[test]
fn test_katsura_6_is_msolves_kat6() {
    // Verbatim from msolve 0.11.0 `input_files/kat6-31.ms`, variables x1..x6.
    let msolve = [
        "x1+2*x2+2*x3+2*x4+2*x5+2*x6-1",
        "x1^2+2*x2^2+2*x3^2+2*x4^2+2*x5^2+2*x6^2-x1",
        "2*x1*x2+2*x2*x3+2*x3*x4+2*x4*x5+2*x5*x6-x2",
        "x2^2+2*x1*x3+2*x2*x4+2*x3*x5+2*x4*x6-x3",
        "2*x2*x3+2*x1*x4+2*x2*x5+2*x3*x6-x4",
        "x3^2+2*x2*x4+2*x1*x5+2*x2*x6-x5",
    ];
    let theirs = parse_set::<6>(&msolve);

    let built = instance("katsura-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
    let ours: BTreeSet<String> = built.system.iter().cloned().collect();

    assert_eq!(built.variable_count(), 6, "named by variable count");
    assert_eq!(
        ours, theirs,
        "katsura::<6> is not msolve's kat6, so the indexing conventions differ"
    );
}

/// `cyclic::<5>` is msolve's distributed `cyclic5`, and is the **affine** form.
///
/// **Resolves the affine-versus-homogenized hazard empirically.** The homogenized cyclic
/// system replaces `x1⋯xn − 1` with `x1⋯xn − h^n` in one more variable and is
/// positive-dimensional, so the two are different problems with different costs and benchmark
/// tables rarely say which they used. msolve's own file closes with `x1*x2*x3*x4*x5-1`, so the
/// corpus is affine and says so.
#[test]
fn test_cyclic_5_is_msolves_cyclic5_and_is_affine() {
    // Verbatim from msolve 0.11.0 `input_files/cyclic5-16.ms`, variables x1..x5.
    let msolve = [
        "x1+x2+x3+x4+x5",
        "x1*x2+x1*x5+x2*x3+x3*x4+x4*x5",
        "x1*x2*x3+x1*x2*x5+x1*x4*x5+x2*x3*x4+x3*x4*x5",
        "x1*x2*x3*x4+x1*x2*x3*x5+x1*x2*x4*x5+x1*x3*x4*x5+x2*x3*x4*x5",
        "x1*x2*x3*x4*x5-1",
    ];
    let theirs = parse_set::<5>(&msolve);

    let built = instance("cyclic-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
    let ours: BTreeSet<String> = built.system.iter().cloned().collect();

    assert_eq!(built.variable_count(), 5);
    assert_eq!(
        ours, theirs,
        "cyclic::<5> is not msolve's cyclic5, so one of them is homogenized"
    );
    // The affine closure is what makes it zero-dimensional, so it is asserted directly rather
    // than left to the set comparison above.
    assert!(
        built
            .system
            .iter()
            .any(|g| g.contains("-1") || g.ends_with("+2147483646")),
        "the affine closing equation is absent: {:?}",
        built.system
    );
}

/// Every ladder entry builds, has a distinct digest, and the generated families are named by
/// their variable count.
///
/// The naming rule is what closes the Katsura hazard, so it is asserted rather than trusted.
#[test]
fn test_every_ladder_entry_builds_and_the_generated_families_are_named_by_variable_count() {
    let mut digests: BTreeSet<String> = BTreeSet::new();
    for entry in ladder() {
        let built = instance(entry.name, REFERENCE_CHARACTERISTIC, GREVLEX)
            .unwrap_or_else(|| panic!("{} is in the ladder but not buildable", entry.name));
        assert_eq!(built.family, entry.family);
        assert!(
            digests.insert(built.digest()),
            "{} collides with another entry's digest",
            entry.name
        );

        let expected: usize = entry
            .name
            .rsplit('-')
            .next()
            .expect("a trailing number")
            .parse()
            .expect("a trailing number");
        assert_eq!(
            built.variable_count(),
            expected,
            "{} is not named by its variable count",
            entry.name
        );
    }
}

/// Every **coefficient** numeral in `generator`, with exponents and variable indices skipped.
///
/// A digit run is a coefficient only where it does not continue an identifier (`x10`) and is
/// not an exponent (`x1^2`), so the preceding character decides it.
fn coefficient_numerals(generator: &str) -> Vec<u64> {
    let bytes: Vec<char> = generator.chars().collect();
    let mut out = Vec::new();
    let mut index = 0;
    while index < bytes.len() {
        if !bytes[index].is_ascii_digit() {
            index += 1;
            continue;
        }
        let start = index;
        while index < bytes.len() && bytes[index].is_ascii_digit() {
            index += 1;
        }
        let continues_identifier =
            start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == '_');
        let is_exponent = start > 0 && bytes[start - 1] == '^';
        if continues_identifier || is_exponent {
            continue;
        }
        out.push(
            bytes[start..index]
                .iter()
                .collect::<String>()
                .parse()
                .expect("a digit run"),
        );
    }
    out
}

/// Every coefficient an instance renders is a residue of the characteristic it declares.
///
/// The defect #425 names: generation was over the compile-time reference field whatever
/// `characteristic` said, so `katsura-4` at 32003 rendered `−1` as `2147483646` and handed
/// every engine a different ideal from the one its `FieldSpec` claimed. Coefficients are
/// rendered as residues, so "is a residue of the declared prime" is exactly the property the
/// text must have.
#[test]
fn test_every_rendered_coefficient_is_a_residue_of_the_declared_characteristic() {
    for name in ["katsura-4", "cyclic-5", "mq-planted-6", "mq-random-6"] {
        for characteristic in [
            REFERENCE_CHARACTERISTIC,
            ALTERNATE_CHARACTERISTIC,
            32003,
            101,
        ] {
            let Some(built) = instance(name, characteristic, GREVLEX) else {
                continue;
            };
            assert_eq!(
                built.field.characteristic, characteristic,
                "{} declared a characteristic it was not asked for",
                name
            );
            for generator in &built.system {
                for numeral in coefficient_numerals(generator) {
                    assert!(
                        numeral < characteristic,
                        "{} at {} renders {} in {:?}, which is not a residue",
                        name,
                        characteristic,
                        numeral,
                        generator
                    );
                }
            }
        }
    }
}

/// The characteristic is a parameter of generation: two compiled primes render differently.
///
/// The observable half of #425. Katsura's `−1` is `p − 1`, so the two renderings cannot
/// coincide, and a generator that ignored the argument would make them identical.
#[test]
fn test_the_characteristic_changes_the_rendered_generators() {
    let reference = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let alternate = instance("katsura-4", ALTERNATE_CHARACTERISTIC, GREVLEX).expect("builds");
    assert_ne!(
        reference.system, alternate.system,
        "the generators are identical at two primes, so the field is only a label"
    );
    assert_ne!(reference.digest(), alternate.digest());
}

/// A characteristic with no compiled field makes a const-generic family refuse, not mislabel.
///
/// `None` is already [`instance`]'s idiom for a size nobody compiled, and a prime nobody
/// compiled is the same kind of absence. The dispositions in the corpus differ for
/// stated reasons, so each is pinned: const-generic families refuse, the runtime-field MQ
/// generator accepts any prime.
#[test]
fn test_an_uncompiled_characteristic_is_refused_rather_than_mislabeled() {
    for name in ["katsura-4", "cyclic-5", "mq-planted-6"] {
        assert!(
            instance(name, 101, GREVLEX).is_none(),
            "{} claims to be buildable over an uncompiled prime",
            name
        );
    }
    assert!(
        instance("mq-random-6", 101, GREVLEX).is_some(),
        "the random MQ generator reduces at run time, so every prime is available to it"
    );
}

/// Every compiled characteristic builds every ladder rung.
///
/// Pins [`GENERATED_CHARACTERISTICS`] against the dispatch itself: the list is what a caller
/// reads and the match is what runs, and a prime in one and not the other is the drift this
/// catches.
#[test]
fn test_every_compiled_characteristic_builds_every_rung() {
    for characteristic in super::GENERATED_CHARACTERISTICS {
        for entry in ladder() {
            assert!(
                instance(entry.name, characteristic, GREVLEX).is_some(),
                "{} does not build at {}, which GENERATED_CHARACTERISTICS lists",
                entry.name,
                characteristic
            );
        }
    }
}

/// The digest changes with the monomial order and with the characteristic.
///
/// Both change the answer, so both must be part of the problem's identity — otherwise a figure
/// taken under grevlex could be compared with one taken under lex.
#[test]
fn test_the_digest_separates_orders_and_characteristics() {
    let grevlex = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let lex = instance(
        "katsura-5",
        REFERENCE_CHARACTERISTIC,
        MonomialOrder::Lexicographic,
    )
    .expect("builds");
    assert_ne!(grevlex.digest(), lex.digest());

    // A **compiled** second prime, so the difference is in the generated coefficients and not
    // only in the `FieldSpec` line of the canonical form.
    let other_field = instance("katsura-5", ALTERNATE_CHARACTERISTIC, GREVLEX).expect("builds");
    assert_ne!(grevlex.digest(), other_field.digest());
}

/// The ladder spans all three difficulties in each family, rather than one size repeated.
///
/// A family represented only by instances every engine times out on measures nothing, and one
/// represented only by millisecond instances measures startup cost.
#[test]
fn test_the_ladder_spans_its_difficulties() {
    for family in ["katsura", "cyclic", "mq-random", "mq-planted"] {
        let rungs: BTreeSet<Rung> = ladder()
            .into_iter()
            .filter(|entry| entry.family == family)
            .map(|entry| entry.rung)
            .collect();
        assert!(
            rungs.contains(&Rung::Easy) && rungs.contains(&Rung::Intermediate),
            "{} has only {:?}",
            family,
            rungs
        );
    }
    assert!(
        ladder().iter().any(|entry| entry.rung == Rung::Challenging),
        "the ladder has no challenging rung, so nothing exercises StoppedByLimit"
    );
}

/// The trailing number of a generated rung's name, which is its variable count.
fn width(name: &str) -> u64 {
    name.rsplit('-')
        .next()
        .expect("a trailing number")
        .parse()
        .expect("a trailing number")
}

/// Katsura's quotient dimension is `2^(N-1)` at every rung on the ladder.
///
/// **The cheapest external-correctness check the crate has, and it was unimplemented until
/// #424.** `dim_F(R/I)` does not depend on the machine, the library or the clock, so a
/// generator that drifted — an off-by-one in the window, a sign — would move it where no timing
/// would notice. Eight consecutive exact powers of two, `N = 4 … 11`, is the evidence; it is
/// recorded as **measured** and not cited, because `classical-benchmarks.md` §9 located no
/// primary source for the closed form.
#[test]
fn test_katsuras_quotient_dimension_is_two_to_the_n_minus_one() {
    let katsura: Vec<CorpusEntry> = ladder()
        .into_iter()
        .filter(|entry| entry.family == "katsura")
        .collect();
    assert_eq!(katsura.len(), 8, "N = 4 ..= 11");
    for entry in katsura {
        let n = width(entry.name);
        assert_eq!(
            entry.quotient_dimension,
            Some(1u64 << (n - 1)),
            "{} should have D = 2^{}",
            entry.name,
            n - 1
        );
        assert!(entry.zero_dimensional, "{} is zero-dimensional", entry.name);
    }
}

/// Cyclic's quotient dimensions are the **published** solution counts, rung for rung.
///
/// 70 at `n = 5` and 156 at `n = 6` (Björck–Fröberg), **924 at `n = 7`** (Backelin–Fröberg,
/// proved exactly), and **34940 at `n = 10`** from Steel's page, which states it verbatim as
/// the dimension of the quotient as a vector space. The table is written out rather than
/// derived, because there is no closed form — which is exactly why it is worth asserting.
#[test]
fn test_the_cyclic_quotient_dimensions_are_the_published_counts() {
    let published: &[(&str, Option<u64>)] = &[
        // Positive-dimensional: no finite quotient, so absent rather than zero.
        ("cyclic-4", None),
        ("cyclic-5", Some(70)),
        ("cyclic-6", Some(156)),
        ("cyclic-7", Some(924)),
        ("cyclic-8", None),
        ("cyclic-9", None),
        ("cyclic-10", Some(34940)),
    ];
    let rungs: Vec<CorpusEntry> = ladder()
        .into_iter()
        .filter(|entry| entry.family == "cyclic")
        .collect();
    assert_eq!(rungs.len(), published.len(), "n = 4 ..= 10");
    for (name, expected) in published {
        let entry = rungs
            .iter()
            .find(|entry| entry.name == *name)
            .unwrap_or_else(|| panic!("{} is not in the ladder", name));
        assert_eq!(
            entry.quotient_dimension, *expected,
            "{}'s quotient dimension disagrees with the published count",
            name
        );
    }
}

/// A cyclic rung is zero-dimensional exactly where `n` is **squarefree**.
///
/// **Backelin's theorem**, as arithmetic rather than as a per-rung assertion: if `d² | n` for
/// some `d ≥ 2` there are infinitely many cyclic `n`-roots, so the ideal is positive-dimensional.
/// That is what makes `cyclic-4`, `cyclic-8` and `cyclic-9` positive-dimensional *for a
/// published reason* rather than as three local observations — and it is checkable without
/// computing a basis, which matters because `cyclic-9` is the rung Zeebra cannot reach.
///
/// The converse direction is the published counts of
/// `test_the_cyclic_quotient_dimensions_are_the_published_counts`, not a theorem quoted here.
#[test]
fn test_a_cyclic_rung_is_zero_dimensional_exactly_where_n_is_squarefree() {
    fn squarefree(n: u64) -> bool {
        (2..)
            .take_while(|d| d * d <= n)
            .all(|d| !n.is_multiple_of(d * d))
    }
    // The premise, so a broken predicate cannot make the test vacuous.
    assert_eq!(
        (4..=10).filter(|n| !squarefree(*n)).collect::<Vec<u64>>(),
        vec![4, 8, 9]
    );

    for entry in ladder().into_iter().filter(|e| e.family == "cyclic") {
        let n = width(entry.name);
        assert_eq!(
            entry.zero_dimensional,
            squarefree(n),
            "cyclic-{} is recorded {}-dimensional, against Backelin's theorem",
            n,
            if entry.zero_dimensional {
                "zero"
            } else {
                "positive"
            }
        );
        assert_eq!(
            entry.quotient_dimension.is_some(),
            entry.zero_dimensional,
            "{}'s dimension and its class disagree",
            entry.name
        );
    }
}

/// Planted MQ's quotient dimension is `2^N`, which is a fact about the construction.
///
/// Two roots per coordinate pair, so the count is exact rather than published — and asserting
/// it catches a `planted` that stopped planting, which the known-solution check alone would
/// not: a system with *more* solutions still vanishes at the planted point.
#[test]
fn test_planted_mqs_quotient_dimension_is_two_to_the_n() {
    for entry in ladder().into_iter().filter(|e| e.family == "mq-planted") {
        let n = width(entry.name);
        assert_eq!(
            entry.quotient_dimension,
            Some(1u64 << n),
            "{} should have D = 2^{}",
            entry.name,
            n
        );
    }
}

/// Every recorded quotient dimension is the one Zeebra computes, on the rungs it can reach.
///
/// The other half of the check: the tests above compare the record against the *literature*,
/// and this compares it against the *code*, so a transcription error in the table cannot hide
/// behind a formula that was also written from the table. Restricted to rungs whose basis is
/// sub-second so the suite stays runnable; the heavier ones are covered by
/// `test_the_upper_rungs_quotient_dimensions_are_computed`, which is `#[ignore]`d.
#[test]
fn test_every_cheap_rungs_recorded_quotient_dimension_is_computed() {
    for name in [
        "katsura-4",
        "katsura-5",
        "katsura-6",
        "cyclic-5",
        "mq-planted-6",
    ] {
        check_recorded_dimension(name);
    }
}

/// The upper rungs' recorded quotient dimensions, computed.
///
/// `#[ignore]`d for cost, not for doubt: `katsura-11`'s grevlex basis alone is about 280 s and
/// `cyclic-8`'s about 21 s on the development machine, which is more than a test suite should
/// spend. Run with `cargo test --release -- --ignored`. `cyclic-9` and `cyclic-10` are absent
/// because Zeebra does not reach them at all — that is the ceiling, and the module header
/// records it.
#[test]
#[ignore = "minutes of F4; run with --ignored to check the upper rungs' dimensions"]
fn test_the_upper_rungs_quotient_dimensions_are_computed() {
    for name in [
        "katsura-7",
        "katsura-8",
        "katsura-9",
        "katsura-10",
        "katsura-11",
        "cyclic-6",
        "cyclic-7",
        "cyclic-8",
    ] {
        check_recorded_dimension(name);
    }
}

/// Where Zeebra's own ceiling falls on the Cyclic ladder **over GF(2)**, and the stage that
/// sets it.
///
/// #427's fourth task. Reported as a printed table as well as asserted, because the point of
/// the rung is the comparison against Steel's published Krull dimension of 4 at `cyclic-10`,
/// and a refusal is the result if the rung is out of reach.
///
/// `#[ignore]`d for cost. Run with `cargo test --release -- --ignored`.
#[test]
#[ignore = "minutes of F4 over GF(2); run with --ignored"]
fn test_where_zeebras_cyclic_ladder_stops_over_gf2() {
    use crate::fields::Zp2;
    use crate::grobner::{f4_with_options, fglm::krull_dimension, F4Options, StopKind};

    fn basis<const N: usize>(name: &str) -> Result<(usize, Option<usize>), (StopKind, String)> {
        let built = instance(name, super::BINARY_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let parsed: Vec<MultivariatePolynomial<N, Zp2>> = built
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
            .collect();
        match f4_with_options(&parsed, GREVLEX, &F4Options::default()) {
            Ok((basis, _)) => {
                let dimension = krull_dimension(&basis, GREVLEX);
                Ok((basis.len(), dimension))
            }
            Err(e) => Err((e.stop_kind(), format!("{e:?}"))),
        }
    }

    for (name, outcome) in [
        ("cyclic-5", basis::<5>("cyclic-5")),
        ("cyclic-6", basis::<6>("cyclic-6")),
        ("cyclic-7", basis::<7>("cyclic-7")),
        ("cyclic-8", basis::<8>("cyclic-8")),
        ("cyclic-9", basis::<9>("cyclic-9")),
        ("cyclic-10", basis::<10>("cyclic-10")),
    ] {
        match outcome {
            Ok((elements, dimension)) => {
                println!("{name} over GF(2): {elements} elements, Krull dimension {dimension:?}")
            }
            Err((kind, detail)) => println!("{name} over GF(2): refused, {kind:?}, {detail}"),
        }
    }

    // The rungs the corpus publishes invariants for are reachable here, which is what makes
    // those invariants Zeebra's own rather than only the comparands'.
    assert_eq!(basis::<6>("cyclic-6").expect("reachable").1, Some(2));
    assert_eq!(basis::<7>("cyclic-7").expect("reachable").1, Some(0));
}

/// The ceiling is `cyclic-10`, it is set by the **basis** stage, and the stop is a
/// **resource** one.
///
/// #424's deliverable, as a test rather than as a figure in a document. Three things are
/// asserted, and the third is what makes it a ceiling rather than an anecdote:
///
/// 1. Every Katsura rung up to `katsura-11` completes at the default budget, and so does
///    `cyclic-9`, with its 1344-element basis. `cyclic-9` was the ceiling until `e803a021`
///    (#1381) raised the default live allowance from 32 000 000 entries to 187 500 000; it peaks
///    at 131 011 215 (`docs/research/f4-live-budget.md`, #1186), so it now fits (#2135).
/// 2. `cyclic-10` does **not** complete.
/// 3. It stops at [`StopKind::Resource`], not [`StopKind::Time`]. A wall-clock stop is a fact
///    about one machine under one load and would make the ceiling depend on how busy the box
///    was; an entry-count stop crosses at the same counter on any machine, which is what lets
///    this be written down. `F4Options`' own documentation draws the same distinction, and the
///    budget is `F4Options::default()` throughout.
///
/// `#[ignore]`d for cost: `cyclic-9`'s basis alone is minutes. Run with
/// `cargo test --release -- --ignored`.
#[test]
#[ignore = "minutes of F4; this is the measured ceiling, run with --ignored"]
fn test_the_ceiling_is_cyclic_10_and_the_basis_stage_sets_it() {
    use crate::grobner::{f4_with_options, F4Options, StopKind};

    fn basis<const N: usize>(name: &str) -> Result<usize, (StopKind, String)> {
        let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let parsed: Vec<MultivariatePolynomial<N, F>> = built
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
            .collect();
        let started = std::time::Instant::now();
        let outcome = match f4_with_options(&parsed, GREVLEX, &F4Options::default()) {
            Ok((basis, _)) => Ok(basis.len()),
            Err(e) => Err((e.stop_kind(), format!("{e:?}"))),
        };
        println!("{name}: {outcome:?} in {:.1?}", started.elapsed());
        outcome
    }

    // Reachable, including the rung four above the old Katsura ceiling and the old Cyclic one.
    assert!(basis::<8>("katsura-8").is_ok());
    assert!(basis::<9>("katsura-9").is_ok());
    assert!(basis::<10>("katsura-10").is_ok());
    assert!(basis::<11>("katsura-11").is_ok(), "katsura-11 is reachable");
    assert!(basis::<7>("cyclic-7").is_ok());
    assert!(
        basis::<8>("cyclic-8").is_ok(),
        "positive-dimensional, but a basis exists"
    );
    assert_eq!(
        basis::<9>("cyclic-9").expect("cyclic-9 is reachable at the default budget"),
        1344,
        "positive-dimensional, and the basis size is exact"
    );

    // The ceiling, and the kind of bound that sets it.
    match basis::<10>("cyclic-10") {
        Ok(elements) => panic!(
            "cyclic-10 now completes with {elements} elements — the ceiling moved, which is a \
             result and needs the ladder and the write-up updated, not this assertion relaxed"
        ),
        Err((kind, detail)) => assert_eq!(
            kind,
            StopKind::Resource,
            "cyclic-10 stopped on a {kind:?} bound ({detail}), so the ceiling would depend on \
             how busy the machine was"
        ),
    }
}

/// Compute `dim_F(R/I)` for `name` at the reference prime and compare it with the ladder's.
///
/// Parses the rung's **own rendered text**, so what is checked is the problem every engine is
/// handed rather than this module's in-memory polynomials.
fn check_recorded_dimension(name: &str) {
    use crate::grobner::{classify_ideal, f4, fglm::QuotientBasis, IdealClass};

    fn computed<const N: usize>(built: &super::Instance) -> (IdealClass, Option<u64>) {
        let parsed: Vec<MultivariatePolynomial<N, F>> = built
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
            .collect();
        // A crossed limit is a real outcome, but not on these rungs: every caller names a
        // rung Zeebra reaches, so a stop here is a regression and should say so loudly.
        let basis = f4(&parsed, GREVLEX)
            .unwrap_or_else(|e| panic!("F4 stopped on a rung that should be reachable: {e:?}"));
        let class = classify_ideal(&basis, GREVLEX);
        // Generous, and bounded: `cyclic-10`'s 34940 is the largest the ladder records.
        let dimension = QuotientBasis::new(&basis, GREVLEX, 1 << 20)
            .ok()
            .map(|quotient| quotient.dimension() as u64);
        (class, dimension)
    }

    let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
    let entry = ladder()
        .into_iter()
        .find(|entry| entry.name == name)
        .expect("in the ladder");
    let (class, dimension) = match built.variable_count() {
        4 => computed::<4>(&built),
        5 => computed::<5>(&built),
        6 => computed::<6>(&built),
        7 => computed::<7>(&built),
        8 => computed::<8>(&built),
        9 => computed::<9>(&built),
        10 => computed::<10>(&built),
        11 => computed::<11>(&built),
        other => panic!(
            "{} has width {}, which this check does not compile",
            name, other
        ),
    };
    assert_eq!(
        class.is_finite_dimensional(),
        entry.zero_dimensional,
        "{}'s computed class disagrees with its recorded one",
        name
    );
    assert_eq!(
        dimension, entry.quotient_dimension,
        "{}'s computed quotient dimension disagrees with the ladder's record",
        name
    );
}

/// `cyclic-4` is recorded as positive-dimensional, which is a fact about the ideal.
///
/// A square system is not zero-dimensional merely for being square, and a task needing a
/// finite quotient does not apply here — which is an `Unsupported`-shaped fact, not a failure
/// of whichever engine was asked.
#[test]
fn test_cyclic_4_is_recorded_as_positive_dimensional() {
    let entry = ladder()
        .into_iter()
        .find(|entry| entry.name == "cyclic-4")
        .expect("in the ladder");
    assert!(!entry.zero_dimensional);
    assert!(
        ladder()
            .iter()
            .filter(|entry| entry.family == "cyclic")
            .any(|entry| entry.zero_dimensional),
        "the cyclic family must also carry a zero-dimensional rung"
    );
    // `LexBasisByConversion` is the task this excludes, and the corpus document says so.
    assert_eq!(Task::LexBasisByConversion.tag(), "lex-basis-by-conversion");
}

/// Every identifier in every rung's generators is a **declared** variable.
///
/// Not a hypothetical. msolve's reader (`iofiles.c:57-62`) has no `else` branch for an
/// identifier it does not recognise, so a generator naming an undeclared variable has that
/// factor **silently dropped**: `x*z-1` with only `x,y` declared reads as `x-1`, msolve exits
/// 0, and reports `#invalid equations 0`. The result is a well-formed answer to a *different*
/// ideal, with nothing anywhere to indicate it.
///
/// This corpus renders its variable list from the same `Instance`, so it is not at risk by
/// construction — which is exactly why the property is worth asserting rather than assuming.
/// Same family as the `x1`/`x10` collision above: a malformed render that produces a
/// well-formed different problem.
#[test]
fn test_every_identifier_in_every_rung_is_a_declared_variable() {
    for entry in ladder() {
        let built = instance(entry.name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let declared: BTreeSet<&str> = built.variables.iter().map(String::as_str).collect();
        for generator in &built.system {
            // Identifiers are maximal runs of letters, digits and underscores that start with
            // a letter; everything else in the syntax is an operator or a numeral.
            let mut identifier = String::new();
            for character in generator.chars().chain(std::iter::once('+')) {
                if character.is_ascii_alphanumeric() || character == '_' {
                    identifier.push(character);
                    continue;
                }
                if identifier
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic())
                {
                    assert!(
                        declared.contains(identifier.as_str()),
                        "{} names undeclared {:?} in {:?}; declared are {:?}",
                        entry.name,
                        identifier,
                        generator,
                        declared
                    );
                }
                identifier.clear();
            }
        }
    }
}

/// A rung with ten or more variables round-trips, so `x1` and `x10` are not confused.
///
/// A genuine hazard of a text interface rather than a hypothetical one: `x1*x10` contains `x1`
/// as a prefix twice, and a greedy tokenizer reads it as `x1 * x1 * 0` or drops the `0`. Every
/// engine in the comparison is handed these bytes, so a prefix collision here would be a
/// silently different ideal in every one of them. Checked as a set equality against the
/// library's own generators at the widest rung.
#[test]
fn test_a_wide_rung_round_trips_without_confusing_x1_and_x10() {
    let built = instance("mq-planted-14", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    assert!(
        built.variables.contains(&"x14".to_string()),
        "the premise: this rung has a two-digit variable"
    );
    assert!(
        built.system.iter().any(|g| g.contains("x1")),
        "and generators mentioning x1, whose name is a prefix of x14's"
    );

    let parsed: BTreeSet<String> = built
        .system
        .iter()
        .map(|text| {
            let polynomial: MultivariatePolynomial<14, F> =
                MultivariatePolynomial::parse(text, names::<14>()).expect("parses");
            crate::grobner::differential::polynomial_to_string(&polynomial, &names::<14>(), GREVLEX)
        })
        .collect();
    let point = super::planted_point::<14, F>();
    let direct: BTreeSet<String> = crate::grobner::benchmark_systems::planted::<14, F>(&point)
        .iter()
        .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<14>(), GREVLEX))
        .collect();
    assert_eq!(
        parsed, direct,
        "a fourteen-variable rung does not survive the text round trip"
    );
}

/// Every planted rung's known solution satisfies the system **as text**, after a round trip.
///
/// The `KnownSolution` evidence, and the reason it is strong for a cross-library corpus: an
/// engine whose parser read the text differently will not vanish at the point, and that is
/// detectable without the engine computing a basis. Checking it after re-parsing the rendered
/// generators is what makes it a statement about the bytes every engine is handed, rather than
/// about the polynomials this crate holds in memory.
#[test]
fn test_every_planted_rungs_known_solution_satisfies_the_rendered_text() {
    fn check<const N: usize>(name: &str) {
        let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("in the ladder");
        let parsed: Vec<MultivariatePolynomial<N, F>> = built
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
            .collect();
        let point = super::planted_point::<N, F>();
        assert!(
            satisfies(&parsed, &point),
            "{}'s planted point does not satisfy its own rendered system",
            name
        );
    }
    check::<6>("mq-planted-6");
    check::<10>("mq-planted-10");
    check::<14>("mq-planted-14");
}

/// A planted rung's point is **not** a solution of a different rung's system.
///
/// Guards the check above being vacuous. A system that vanished everywhere, or a point of all
/// zeros against a system with no constant term, would satisfy the test without the
/// construction meaning anything.
#[test]
fn test_a_planted_point_is_specific_to_its_own_system() {
    let six = instance("mq-planted-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let parsed: Vec<MultivariatePolynomial<6, F>> = six
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
        .collect();

    let mut wrong = super::planted_point::<6, F>();
    wrong[0] += F::one();
    assert!(
        !satisfies(&parsed, &wrong),
        "a perturbed point still satisfies the system, so the check proves nothing"
    );

    let zeros = [F::zero(); 6];
    assert!(
        !satisfies(&parsed, &zeros),
        "the all-zero point satisfies the system, so it has no constant terms"
    );
}

/// Every family licenses a timing and records external evidence.
#[test]
fn test_every_family_licenses_a_timing_and_records_corroboration() {
    for entry in ladder() {
        assert!(
            entry.equivalence.licenses_timing(),
            "{} should license a timing",
            entry.name
        );
        assert!(
            entry.equivalence.is_corroborated(),
            "{} has a live oracle",
            entry.name
        );
    }

    // The two field facts the table above rests on. `const` assertions rather than runtime
    // ones because both are compile-time constants, so a change to either prime should fail
    // the build rather than wait for this test to be run.
    const {
        assert!(
            KOALABEAR_CHARACTERISTIC < REFERENCE_CHARACTERISTIC,
            "KoalaBear must sit below the comparands' ceiling for a system over it to be \
             comparable at all"
        )
    };
    const {
        assert!(
            WIDE_64_CHARACTERISTIC > REFERENCE_CHARACTERISTIC,
            "the wide field's weaker corroboration rests on its prime being above the \
             four-way band"
        )
    };
}

/// The corroboration bands follow from the engine ceilings, not from prose.
///
/// The capability boundary as arithmetic, checked at each real field Zeebra uses. A corrected
/// ceiling then corrects every statement depending on it, which is the point of deriving this
/// rather than writing it down. The error being guarded is the one that reached a draft of the
/// report: asserting that *no* engine reaches `2^64 - 353` when Groebner.jl does, which
/// confuses representability with corroboration.
#[test]
fn test_the_corroboration_bands_follow_from_the_engine_ceilings() {
    // Four-way: every engine reaches it.
    assert_eq!(
        corroboration(KOALABEAR_CHARACTERISTIC),
        Corroboration::FourWay
    );
    assert_eq!(
        corroboration(REFERENCE_CHARACTERISTIC),
        Corroboration::FourWay
    );
    assert_eq!(corroboration(ceilings::MSOLVE - 1), Corroboration::FourWay);

    // Two-way: Groebner.jl and Sagebrush, neither checkable against a third.
    assert_eq!(corroboration(ceilings::MSOLVE), Corroboration::TwoWay);
    assert_eq!(corroboration(1 << 40), Corroboration::TwoWay);
    assert_eq!(
        corroboration(ceilings::SAGEBRUSH - 1),
        Corroboration::TwoWay
    );

    // Sole engine: Groebner.jl alone. Goldilocks and 2^64 - 353 are both here.
    assert_eq!(
        corroboration(ceilings::SAGEBRUSH),
        Corroboration::SoleEngine
    );
    assert_eq!(
        corroboration(WIDE_64_CHARACTERISTIC),
        Corroboration::SoleEngine
    );
    assert_eq!(
        corroboration(0xFFFF_FFFF_0000_0001),
        Corroboration::SoleEngine,
        "Goldilocks"
    );

    // Triangulable only where at least two external engines reach the field.
    assert!(corroboration(REFERENCE_CHARACTERISTIC).can_triangulate());
    assert!(corroboration(1 << 40).can_triangulate());
    assert!(!corroboration(WIDE_64_CHARACTERISTIC).can_triangulate());

    assert_eq!(corroboration(REFERENCE_CHARACTERISTIC).engines(), 4);
    assert_eq!(corroboration(WIDE_64_CHARACTERISTIC).engines(), 1);
}

/// Corroboration is **task-specific**, and only the basis task is wide.
///
/// The case that matters most for #263: the conversion stage is where Zeebra's only measured
/// cross-library deficit lies, and it has **two** external engines below `2^31` and **none**
/// above. Reading a basis band as a conversion band would overstate what can check a future
/// conversion row at 2^64 - 353 by four engines to zero.
///
/// The roster this pins, each from the engine's own `supports`:
///
/// | task | engines | why the others are out |
/// |---|---|---|
/// | basis | all four | — |
/// | conversion | Singular, Sagebrush | msolve has **no lex order**; Groebner.jl 0.10.11 has **no FGLM** |
/// | eliminant | msolve, Singular | neither Sagebrush nor Groebner.jl has the task at all |
#[test]
fn test_corroboration_is_task_specific_and_only_the_basis_is_wide() {
    // Below 2^31 every engine does a basis; only two do a conversion.
    assert_eq!(
        corroboration_for(Task::ReducedGrobnerBasis, REFERENCE_CHARACTERISTIC),
        Corroboration::FourWay
    );
    assert_eq!(
        corroboration_for(Task::LexBasisByConversion, REFERENCE_CHARACTERISTIC),
        Corroboration::TwoWay,
        "Singular and Sagebrush convert; msolve has no lex order and Groebner.jl no FGLM"
    );

    // Above 2^31 a basis keeps two engines; a conversion has none at all. Sagebrush's FGLM cap
    // is `2^31`, an eighth of its basis bound, and Singular stops there too.
    assert_eq!(
        corroboration_for(Task::ReducedGrobnerBasis, 1 << 40),
        Corroboration::TwoWay
    );
    assert_eq!(
        corroboration_for(Task::LexBasisByConversion, 1 << 40),
        Corroboration::None,
        "no external engine converts above 2^31"
    );
    assert!(!corroboration_for(Task::LexBasisByConversion, 1 << 40).can_triangulate());

    // At 2^64 - 353 the basis is sole-engine and the conversion has nothing — which is a
    // stronger statement than the band alone, and the reason the two are separate functions.
    assert_eq!(
        corroboration_for(Task::ReducedGrobnerBasis, WIDE_64_CHARACTERISTIC),
        Corroboration::SoleEngine
    );
    assert_eq!(
        corroboration_for(Task::LexBasisByConversion, WIDE_64_CHARACTERISTIC),
        Corroboration::None
    );

    // The eliminant collapses earlier still: msolve's bound is below a tenth of its basis one,
    // and the corpus reference prime is already above it — leaving Singular alone.
    const {
        assert!(
            ceilings::MSOLVE_ELIMINANT < ceilings::MSOLVE,
            "the eliminant collapse rests on msolve's two bounds differing"
        )
    };
    assert_eq!(
        corroboration_for(Task::UnivariateEliminant, REFERENCE_CHARACTERISTIC),
        Corroboration::SoleEngine,
        "msolve is out above its eliminant bound and only Singular has the task"
    );

    // Nothing offers the solution tasks at any field — the unanimous gap #263 reports.
    for task in [Task::OneFiniteFieldSolution, Task::AllFiniteFieldSolutions] {
        assert_eq!(
            corroboration_for(task, REFERENCE_CHARACTERISTIC),
            Corroboration::None,
            "{} should have no comparand at any field",
            task.tag()
        );
    }
}

/// Wide planted rungs freeze their field, digest, dimension and live oracle provenance.
#[test]
fn test_wide_planted_rungs_have_frozen_live_oracle_provenance() {
    let wide: Vec<_> = ladder()
        .into_iter()
        .filter(|entry| entry.family == "mq-planted-wide")
        .collect();
    assert_eq!(wide.len(), 3);
    for (entry, n) in wide.iter().zip([6, 10, 14]) {
        assert_eq!(entry.name, format!("mq-planted-wide-{n}"));
        assert_eq!(entry.quotient_dimension, Some(1 << n));
        assert!(matches!(
            entry.equivalence,
            super::Equivalence::LiveOracle {
                tool: "Groebner.jl"
            }
        ));
        assert_eq!(entry.digests.len(), 1);
        let built = instance(entry.name, WIDE_64_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_eq!(built.field.characteristic, WIDE_64_CHARACTERISTIC);
        assert_eq!(built.variable_count(), n);
        assert_eq!(
            entry.digest_at(WIDE_64_CHARACTERISTIC),
            Some(built.digest().as_str())
        );
        assert_eq!(entry.digest_at(REFERENCE_CHARACTERISTIC), None);
        use crate::grobner::external::{ExternalSolver, ZeebraSolver};
        assert_eq!(
            ZeebraSolver::new().supports(&built, Task::ReducedGrobnerBasis),
            crate::grobner::external::Support::Yes
        );
    }
    assert!(super::PUBLISHED_CHARACTERISTICS.contains(&WIDE_64_CHARACTERISTIC));
}

/// The newer wide-field adapters support these rungs, so Julia is not the sole comparand.
#[test]
fn test_wide_planted_rungs_have_multiple_current_external_comparands() {
    use crate::grobner::external::{
        ExternalSolver, GrobxSolver, GroebnerRsSolver, SylvesterSolver,
    };
    let scratch =
        std::env::temp_dir().join(format!("wide-planted-capabilities-{}", std::process::id()));
    let rust = GroebnerRsSolver::new("not-invoked", scratch.join("rust")).expect("scratch");
    let grobx = GrobxSolver::new(
        "not-invoked",
        scratch.join("grobx"),
        super::super::grobx::Mode::Raw,
    )
    .expect("scratch");
    let sylvester = SylvesterSolver::new(
        "not-invoked",
        scratch.join("sylvester"),
        super::super::sylvester::Mode::Raw,
    )
    .expect("scratch");
    for n in [6, 10, 14] {
        let built = instance(
            &format!("mq-planted-wide-{n}"),
            WIDE_64_CHARACTERISTIC,
            GREVLEX,
        )
        .expect("builds");
        assert!(rust
            .supports(&built, Task::ReducedGrobnerBasis)
            .is_supported());
        assert!(grobx
            .supports(&built, Task::ReducedGrobnerBasis)
            .is_supported());
        assert!(!sylvester
            .supports(&built, Task::ReducedGrobnerBasis)
            .is_supported());
    }
    std::fs::remove_dir_all(scratch).expect("remove scratch");
}

/// Every wide planted system vanishes at its declared nonzero planted point.
#[test]
fn test_wide_planted_systems_contain_the_declared_solution() {
    fn check<const N: usize>() {
        type Wide = crate::fields::PrimeFieldElement64<WIDE_64_CHARACTERISTIC>;
        let built = instance(
            &format!("mq-planted-wide-{N}"),
            WIDE_64_CHARACTERISTIC,
            GREVLEX,
        )
        .expect("builds");
        let parsed: Vec<MultivariatePolynomial<N, Wide>> = built
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<N>()).expect("parses"))
            .collect();
        assert!(satisfies(&parsed, &super::planted_point::<N, Wide>()));
        assert!(!satisfies(&parsed, &[Wide::zero(); N]));
        let requested_narrow = instance(&built.name, REFERENCE_CHARACTERISTIC, GREVLEX)
            .expect("fixed-field family builds");
        assert_eq!(requested_narrow, built);
    }
    check::<6>();
    check::<10>();
    check::<14>();
}

/// All four wide-field engines return identical complete reduced bases on every wide rung.
#[test]
#[ignore = "requires provisioned Groebner.jl; run under the benchmark lock"]
fn test_wide_planted_live_groebner_jl_agrees_on_complete_bases() {
    use crate::{
        grobner::external::{ExternalSolver, GroebnerJlSolver, Limits, ZeebraSolver},
        util::Json,
    };
    let scratch = std::env::temp_dir().join(format!("wide-planted-live-{}", std::process::id()));
    let mut julia = GroebnerJlSolver::from_env(&scratch).expect("provisioned Julia");
    let version = julia.probe_version().expect("Julia version");
    let mut rust = crate::grobner::external::GroebnerRsSolver::from_env(scratch.join("rust"))
        .expect("Rust driver");
    let rust_version = rust.probe_version().expect("Rust driver version");
    let mut grobx = crate::grobner::external::GrobxSolver::from_env(
        scratch.join("grobx"),
        super::super::grobx::Mode::Raw,
    )
    .expect("grobx driver");
    let grobx_version = grobx.probe_version().expect("grobx driver version");
    let limits = Limits::wall(std::time::Duration::from_secs(60))
        .with_workers(1)
        .with_max_rss_bytes(2 * 1024 * 1024 * 1024);
    // Very short native children may exit before Supervisor samples RSS; the driver snapshots
    // are retained, but an optional supervisor RSS cap cannot be asserted for those processes.
    let native_limits = Limits::wall(std::time::Duration::from_secs(60)).with_workers(1);
    let mut artifacts = Vec::new();
    for entry in ladder()
        .into_iter()
        .filter(|entry| entry.family == "mq-planted-wide")
    {
        let built = instance(entry.name, WIDE_64_CHARACTERISTIC, GREVLEX).expect("builds");
        let ours = ZeebraSolver::new().run(&built, Task::ReducedGrobnerBasis, &limits);
        let theirs = julia.run(&built, Task::ReducedGrobnerBasis, &limits);
        let ours = ours.status.answer().expect("Zeebra basis completes");
        let theirs = theirs.status.answer().expect("Groebner.jl basis completes");
        let our_basis = ours.basis.as_ref().expect("complete Zeebra basis");
        let their_basis = theirs.basis.as_ref().expect("complete Julia basis");
        super::super::contract::generators_agree(our_basis, their_basis, WIDE_64_CHARACTERISTIC)
            .expect("every coefficient of the complete reduced bases agrees");
        assert_eq!(
            theirs.invariants.quotient_dimension,
            entry.quotient_dimension.map(|d| d as usize)
        );
        assert!(ours.invariants.agree(&theirs.invariants).is_empty());
        let rust_report = rust.run(&built, Task::ReducedGrobnerBasis, &native_limits);
        let grobx_report = grobx.run(&built, Task::ReducedGrobnerBasis, &native_limits);
        let rust_basis = rust_report
            .status
            .answer()
            .expect("Rust driver completes")
            .basis
            .as_ref()
            .expect("complete Rust basis");
        let grobx_basis = grobx_report
            .status
            .answer()
            .expect("grobx completes")
            .basis
            .as_ref()
            .expect("complete grobx basis");
        for basis in [rust_basis, grobx_basis] {
            super::super::contract::generators_agree(our_basis, basis, WIDE_64_CHARACTERISTIC)
                .expect("complete reduced basis agrees with Zeebra");
        }
        artifacts.push(Json::object([
            ("problem", Json::string(entry.name)),
            (
                "groebner_rs_basis",
                Json::Array(rust_basis.iter().map(Json::string).collect()),
            ),
            (
                "grobx_basis",
                Json::Array(grobx_basis.iter().map(Json::string).collect()),
            ),
            ("input_digest", Json::string(built.digest())),
            (
                "input",
                Json::Array(built.system.iter().map(Json::string).collect()),
            ),
            (
                "zeebra_basis",
                Json::Array(our_basis.iter().map(Json::string).collect()),
            ),
            (
                "groebner_jl_basis",
                Json::Array(their_basis.iter().map(Json::string).collect()),
            ),
        ]));
    }
    fn retained_outputs(path: &std::path::Path, root: &std::path::Path) -> Vec<Json> {
        let mut entries: Vec<_> = std::fs::read_dir(path)
            .expect("scratch directory")
            .map(|entry| entry.expect("scratch entry").path())
            .collect();
        entries.sort();
        let mut outputs = Vec::new();
        for path in entries {
            if path.is_dir() {
                outputs.extend(retained_outputs(&path, root));
            } else if matches!(
                path.extension().and_then(|ext| ext.to_str()),
                Some("json" | "out")
            ) {
                outputs.push(Json::object([
                    (
                        "path",
                        Json::string(
                            path.strip_prefix(root)
                                .expect("relative artifact")
                                .to_string_lossy(),
                        ),
                    ),
                    (
                        "content",
                        Json::string(std::fs::read_to_string(&path).expect("text artifact")),
                    ),
                ]));
            }
        }
        outputs
    }
    let driver_artifacts = retained_outputs(&scratch, &scratch);
    println!("{}", Json::object([
        ("driver_artifacts", Json::Array(driver_artifacts)),
        ("limits", Json::string("60 s per child, one worker; Julia 2 GiB RSS cap; native drivers have no optional RSS cap because they can exit before the supervisor's first sample")),
        ("verification", Json::string("complete monic reduced bases agree coefficient for coefficient; separate verification run, no timing claim")),
        ("julia_version", Json::string(format!("{version:?}"))),
        ("groebner_rs_version", Json::string(format!("{rust_version:?}"))),
        ("grobx_version", Json::string(format!("{grobx_version:?}"))),
        ("attempts", Json::Array(artifacts)),
    ]).to_json());
    std::fs::remove_dir_all(scratch).expect("remove scratch");
}

/// The five public families each record timing evidence.
#[test]
fn test_the_corpus_covers_five_families_each_with_recorded_evidence() {
    let families: BTreeSet<&str> = ladder().iter().map(|entry| entry.family).collect();
    assert_eq!(
        families,
        BTreeSet::from([
            "cyclic",
            "katsura",
            "mq-planted",
            "mq-planted-wide",
            "mq-random"
        ]),
    );
    // Each kind of evidence is actually exercised, so none of the vocabulary is dead.
    let kinds: BTreeSet<&str> = ladder()
        .iter()
        .map(|entry| entry.equivalence.tag())
        .collect();
    for expected in ["comparand-file", "known-solution", "live-oracle"] {
        assert!(kinds.contains(expected), "no family uses {}", expected);
    }
    // `no-comparand` is deliberately unused by the ladder: it is for Zeebra's 254/255-bit
    // fields, where no surveyed engine reaches, and no rung sits at one of those.
    assert!(
        !kinds.contains("no-comparand"),
        "a ladder rung claims no comparand; check it is not really a sole-comparand row"
    );
}

/// A dense planted MQ row has 2n generators, each carrying every nonconstant monomial of degree
/// at most two with a nonzero coefficient, and every generator vanishes at the seed's point.
#[test]
fn test_a_dense_planted_mq_row_is_full_and_vanishes_at_its_point() {
    use crate::{fields::Zp31, FiniteField};
    let row = dense_mq_instance(5, 7, 31, GREVLEX, true);
    assert_eq!(row.variable_count(), 5);
    assert_eq!(row.system.len(), 10, "m = 2n");
    let point: [Zp31; 5] = {
        let drawn = dense_mq_point(5, 7, 31);
        std::array::from_fn(|i| Zp31::new(drawn[i]))
    };
    let parsed: Vec<MultivariatePolynomial<5, Zp31>> = row
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<5>()).expect("parses"))
        .collect();
    for p in &parsed {
        let nonconstant = p
            .terms()
            .keys()
            .filter(|m| m.exponents().iter().sum::<u32>() > 0)
            .count();
        assert_eq!(nonconstant, 20, "every x_i and x_i x_j (i <= j): 5 + 15");
    }
    assert!(satisfies(&parsed, &point), "the planted point is a zero");
    assert!(row
        .transformation
        .as_deref()
        .unwrap_or_default()
        .contains("seed 7"));
}

/// A dense MQ row is a function of its seed: the same seed reproduces its digest, a different
/// seed or the unplanted variant does not, and the unplanted variant misses the planted point.
#[test]
fn test_a_dense_mq_row_is_determined_by_its_seed_and_variant() {
    use crate::{fields::Zp31, FiniteField};
    let once = dense_mq_instance(4, 3, 31, GREVLEX, true);
    let twice = dense_mq_instance(4, 3, 31, GREVLEX, true);
    let other = dense_mq_instance(4, 4, 31, GREVLEX, true);
    let unplanted = dense_mq_instance(4, 3, 31, GREVLEX, false);
    assert_eq!(once.digest(), twice.digest());
    assert_ne!(once.digest(), other.digest());
    assert_ne!(once.digest(), unplanted.digest());
    assert_eq!(unplanted.family, "mq-dense-unplanted");
    let point: [Zp31; 4] = {
        let drawn = dense_mq_point(4, 3, 31);
        std::array::from_fn(|i| Zp31::new(drawn[i]))
    };
    let parsed: Vec<MultivariatePolynomial<4, Zp31>> = unplanted
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<4>()).expect("parses"))
        .collect();
    assert!(!satisfies(&parsed, &point));
}

/// #945's rows keep their exact text: these digests were taken before the shaped generator
/// existed, and every study that names `mq-dense-N-sS` depends on them.
#[test]
fn test_dense_mq_digests_are_pinned() {
    assert_eq!(
        dense_mq_instance(5, 7, 31, GREVLEX, true).digest(),
        "2e9c6040aac20726685e933848175a3db80aa8872efe24f912cf19758b0f9076"
    );
    assert_eq!(
        dense_mq_instance(4, 3, 32003, GREVLEX, false).digest(),
        "54bb718396095d5342e8c505cc1a66a1fd5e0d0c20ace033bdb5002bad2fe273"
    );
}

/// At `m = 2n` and full density the shaped generator is #945's row, name and provenance
/// included.
#[test]
fn test_the_shaped_generator_at_2n_and_full_density_is_the_dense_row() {
    for planted in [true, false] {
        let dense = dense_mq_instance(6, 11, 31, GREVLEX, planted);
        let shaped = dense_mq_shaped(6, 12, 1000, 11, 31, GREVLEX, planted);
        assert_eq!(shaped.digest(), dense.digest());
        assert_eq!(shaped.name, dense.name);
        assert_eq!(shaped.family, dense.family);
        assert_eq!(shaped.transformation, dense.transformation);
    }
}

/// A shaped row has `m` generators, a planted one vanishes at the seed's point, and rows that
/// differ only in `m` share their leading generators, so an `m/n` sweep is nested.
#[test]
fn test_a_shaped_dense_row_has_m_generators_and_nests_in_m() {
    use crate::{fields::Zp31, FiniteField};
    let point: [Zp31; 6] = {
        let drawn = dense_mq_point(6, 5, 31);
        std::array::from_fn(|i| Zp31::new(drawn[i]))
    };
    for density in [1000, 500] {
        let narrow = dense_mq_shaped(6, 9, density, 5, 31, GREVLEX, true);
        let wide = dense_mq_shaped(6, 18, density, 5, 31, GREVLEX, true);
        assert_eq!(narrow.system.len(), 9);
        assert_eq!(wide.system.len(), 18);
        assert_eq!(narrow.system[..], wide.system[..9], "density {density}");
        assert_ne!(narrow.name, wide.name);
        let parsed: Vec<MultivariatePolynomial<6, Zp31>> = wide
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
            .collect();
        assert!(satisfies(&parsed, &point), "density {density}");
    }
}

/// At half density about half the nonconstant monomials survive, every generator stays
/// quadratic, and the density is part of the row's name.
#[test]
fn test_a_half_density_row_keeps_about_half_its_terms() {
    use crate::fields::Zp31;
    let row = dense_mq_shaped(8, 16, 500, 2, 31, GREVLEX, true);
    let parsed: Vec<MultivariatePolynomial<8, Zp31>> = row
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<8>()).expect("parses"))
        .collect();
    let full = 8 + 8 * 9 / 2;
    let mut kept = 0;
    for p in &parsed {
        let degrees: Vec<u32> = p
            .terms()
            .keys()
            .map(|m| m.exponents().iter().sum::<u32>())
            .collect();
        assert_eq!(degrees.iter().max(), Some(&2), "still quadratic");
        kept += degrees.iter().filter(|&&d| d > 0).count();
    }
    let share = kept as f64 / (16 * full) as f64;
    assert!((0.4..0.6).contains(&share), "kept {share}");
    assert!(row.name.contains("d500"), "{}", row.name);
}

/// #1731: a dense planted row over a 64-bit prime vanishes at its seed's point.
#[test]
fn test_a_dense_planted_row_over_a_64_bit_prime_vanishes_at_its_point() {
    use crate::{fields::PrimeFieldElement64, FiniteField};
    fn check<const P: u64>() {
        let row = dense_mq_instance(4, 9, P, GREVLEX, true);
        let drawn = dense_mq_point(4, 9, P);
        let point: [PrimeFieldElement64<P>; 4] =
            std::array::from_fn(|i| PrimeFieldElement64::<P>::new(drawn[i]));
        let parsed: Vec<MultivariatePolynomial<4, PrimeFieldElement64<P>>> = row
            .system
            .iter()
            .map(|text| MultivariatePolynomial::parse(text, names::<4>()).expect("parses"))
            .collect();
        assert_eq!(parsed.len(), 8);
        assert!(
            satisfies(&parsed, &point),
            "the planted point is a zero at {P}"
        );
    }
    check::<18446744069414584321>();
    check::<18446744073709551557>();
}

/// #1731: over GF(2) a half-density planted row is a uniform random quadratic system through
/// its point, and it still vanishes there.
#[test]
fn test_a_half_density_row_over_gf2_vanishes_at_its_point() {
    use crate::{fields::Zp2, FiniteField};
    let row = dense_mq_shaped(8, 16, 500, 3, 2, GREVLEX, true);
    let drawn = dense_mq_point(8, 3, 2);
    let point: [Zp2; 8] = std::array::from_fn(|i| Zp2::new(drawn[i]));
    let parsed: Vec<MultivariatePolynomial<8, Zp2>> = row
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<8>()).expect("parses"))
        .collect();
    assert_eq!(parsed.len(), 16);
    assert!(satisfies(&parsed, &point), "the planted point is a zero");
    let distinct: std::collections::BTreeSet<&String> = row.system.iter().collect();
    assert!(
        distinct.len() > 8,
        "the generators are not one repeated polynomial"
    );
}

/// #1731: at full density GF(2) has one coefficient choice, so every generator would be the
/// same polynomial up to its constant; the row is refused.
#[test]
#[should_panic(expected = "full density")]
fn test_a_full_density_row_over_gf2_is_refused() {
    dense_mq_instance(6, 1, 2, GREVLEX, true);
}

/// A random MQ rung is reproducible from its name alone, and is genuinely quadratic.
///
/// The seed is part of the dispatcher, so two calls agree; and the generated system has to be
/// degree two or it is not an MQ instance, which cancellation could in principle undo.
#[test]
fn test_a_random_mq_rung_is_reproducible_and_quadratic() {
    let once = instance("mq-random-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let twice = instance("mq-random-6", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    assert_eq!(once.digest(), twice.digest(), "the seed is not pinned");
    assert_eq!(once.variable_count(), 6);
    assert_eq!(once.system.len(), 6, "square, which is what MQ means here");

    let parsed: Vec<MultivariatePolynomial<6, F>> = once
        .system
        .iter()
        .map(|text| MultivariatePolynomial::parse(text, names::<6>()).expect("parses"))
        .collect();
    let degree = parsed
        .iter()
        .flat_map(|p| p.terms().keys())
        .map(|m| m.exponents().iter().sum::<u32>())
        .max()
        .expect("a nonzero system");
    assert_eq!(degree, 2, "a random MQ rung must be quadratic, not linear");

    // The transformation records the seed, so a reader can reproduce it outside this module.
    assert!(
        once.transformation
            .as_deref()
            .unwrap_or_default()
            .contains("seed 6"),
        "{:?}",
        once.transformation
    );
}

/// Every ladder entry's frozen digest is the digest the generator actually produces.
///
/// The pin. A failure here means the generated system changed, which means every figure ever
/// taken against the old digest is a figure about a different problem — so this test failing
/// is the point of the `digest` field, and the fix is to decide whether the change was
/// intended before updating the constant.
#[test]
fn test_the_manifest_is_frozen() {
    let mut drift: Vec<String> = Vec::new();
    for characteristic in super::PUBLISHED_CHARACTERISTICS {
        for entry in ladder() {
            if entry.digest_at(characteristic).is_none() {
                continue;
            }
            let built = instance(entry.name, characteristic, GREVLEX).expect("builds");
            let frozen = entry.digest_at(built.field.characteristic);
            // A rung the corpus does not publish at this characteristic has nothing to drift
            // from. `test_the_publication_matrix_is_frozen` is what stops a digest being
            // dropped and silently reread as "not published here".
            if frozen.is_none() {
                continue;
            }
            if frozen != Some(built.digest().as_str()) {
                // Collected rather than asserted one at a time: a generator change moves every
                // rung at once, and a reader fixing it needs the whole list.
                drift.push(format!(
                    "  {} at {}: frozen {:?}, built {}",
                    entry.name,
                    built.field.characteristic,
                    frozen,
                    built.digest()
                ));
            }
        }
    }
    assert!(
        drift.is_empty(),
        "generated systems no longer match their frozen digests:\n{}",
        drift.join("\n")
    );
}

/// Which rungs are published at which characteristic, asserted per family.
///
/// The gate [`PUBLISHED_CHARACTERISTICS`] records, now that publication is per rung: a figure
/// may be quoted at a characteristic only where that rung's identity is pinned there. Written
/// as an explicit matrix rather than derived, because the two failures it has to catch are
/// opposites — a rung with a digest at a field the corpus does not publish is an identity
/// nothing checks, and a *dropped* digest would otherwise read as the honest statement "not
/// published here" and silently retire a published row.
#[test]
fn test_the_publication_matrix_is_frozen() {
    for entry in ladder() {
        let expected: BTreeSet<u64> = match entry.family {
            // Cyclic alone is published in characteristic two: its invariants there are
            // measured, where Katsura's and planted MQ's are not the generic ones at all.
            "cyclic" => [
                super::BINARY_CHARACTERISTIC,
                SMALL_PRIME_CHARACTERISTIC,
                REFERENCE_CHARACTERISTIC,
            ]
            .into_iter()
            .collect(),
            "mq-planted-wide" => [WIDE_64_CHARACTERISTIC].into_iter().collect(),
            "katsura" | "mq-random" | "mq-planted" => {
                [SMALL_PRIME_CHARACTERISTIC, REFERENCE_CHARACTERISTIC]
                    .into_iter()
                    .collect()
            }
            other => panic!("{} has no recorded publication policy", other),
        };
        let frozen: BTreeSet<u64> = entry.digests.iter().map(|(field, _)| *field).collect();
        assert_eq!(
            frozen, expected,
            "{} is not published where its family says it is",
            entry.name
        );

        // And every field it is published at is one it genuinely builds over, so a digest
        // cannot pin an instance that does not exist.
        for (field, _) in entry.digests {
            let built = instance(entry.name, *field, GREVLEX)
                .unwrap_or_else(|| panic!("{} does not build at {}", entry.name, field));
            assert_eq!(
                built.field.characteristic, *field,
                "{}'s digest at {} pins an instance declaring another field",
                entry.name, field
            );
        }
    }
}

/// Characteristic two is published for Cyclic and generated-only for every other family.
#[test]
fn test_characteristic_two_is_published_for_cyclic_alone() {
    for entry in ladder() {
        let published = entry.digest_at(super::BINARY_CHARACTERISTIC).is_some();
        assert_eq!(
            published,
            entry.family == "cyclic",
            "{} is published at GF(2): {}",
            entry.name,
            published
        );
        // Generated-but-not-published is still a buildable instance for every const-generic
        // family, which is what makes the middle tier honest rather than absent.
        if entry.family != "poseidon" && entry.family != "anemoi" {
            assert!(
                instance(entry.name, super::BINARY_CHARACTERISTIC, GREVLEX).is_some(),
                "{} does not build at GF(2)",
                entry.name
            );
        }
    }
}

/// Characteristic two moves Cyclic's invariants, so the corpus records them per characteristic.
#[test]
fn test_the_cyclic_invariants_degenerate_in_characteristic_two() {
    let at = |name: &str| {
        ladder()
            .into_iter()
            .find(|entry| entry.name == name)
            .expect("in the ladder")
    };

    // cyclic-6: zero-dimensional with D = 156 generically, Krull dimension 2 at GF(2).
    let six = at("cyclic-6");
    assert!(six.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
    assert_eq!(
        six.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
        Some(156)
    );
    assert!(!six.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
    assert_eq!(
        six.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
        None
    );
    assert_eq!(
        super::degeneracy("cyclic-6", super::BINARY_CHARACTERISTIC)
            .expect("recorded")
            .krull_dimension,
        2
    );

    // cyclic-7: still zero-dimensional, but 728 rather than the proved 924.
    let seven = at("cyclic-7");
    assert_eq!(
        seven.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
        Some(924)
    );
    assert!(seven.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
    assert_eq!(
        seven.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
        Some(728)
    );

    // cyclic-5 is not degenerate, which is why it has no entry.
    assert!(super::degeneracy("cyclic-5", super::BINARY_CHARACTERISTIC).is_none());
    assert_eq!(
        at("cyclic-5").quotient_dimension_at(super::BINARY_CHARACTERISTIC),
        Some(70)
    );
}

/// `cyclic-10`'s recorded Krull dimension at GF(2) is **Steel's published 4**, and at the
/// reference prime the same rung is zero-dimensional with his other published value, 34940.
///
/// The one externally published number on Steel's page about an ideal Zeebra generates, and the
/// reason #427 existed. Asserted as a *record* here; the measurement that produced it is in
/// `docs/research/classical-benchmarks.md` §10.5.
#[test]
fn test_cyclic_10_carries_steels_published_dimension_at_each_characteristic() {
    let ten = ladder()
        .into_iter()
        .find(|entry| entry.name == "cyclic-10")
        .expect("in the ladder");

    // GF(2): a Krull dimension, and positive — so there is no finite quotient to count.
    assert_eq!(
        super::degeneracy("cyclic-10", super::BINARY_CHARACTERISTIC)
            .expect("recorded")
            .krull_dimension,
        4,
        "Steel's GF(2) note states the ideal has dimension 4"
    );
    assert!(!ten.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
    assert_eq!(
        ten.quotient_dimension_at(super::BINARY_CHARACTERISTIC),
        None,
        "a positive-dimensional ideal has no finite quotient dimension"
    );

    // The reference prime: zero-dimensional, with the vector-space dimension Steel states for
    // GF(32003). The two published numbers are different quantities about the same rung.
    assert!(ten.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
    assert_eq!(
        ten.quotient_dimension_at(REFERENCE_CHARACTERISTIC),
        Some(34940)
    );
}

/// Backelin's squarefree criterion predicts the dimension class only away from characteristic
/// two, where `cyclic-6` is squarefree and positive-dimensional all the same.
#[test]
fn test_backelins_criterion_does_not_survive_the_reduction_mod_two() {
    let six = ladder()
        .into_iter()
        .find(|entry| entry.name == "cyclic-6")
        .expect("in the ladder");
    // 6 = 2 * 3 is squarefree, so the theorem predicts zero-dimensional — and does, generically.
    assert!(six.zero_dimensional_at(REFERENCE_CHARACTERISTIC));
    assert!(six.zero_dimensional_at(SMALL_PRIME_CHARACTERISTIC));
    // At GF(2) it is not, so the criterion is a characteristic-zero statement.
    assert!(!six.zero_dimensional_at(super::BINARY_CHARACTERISTIC));
}

/// No published row adjoins the field equations, so every row names Steel's ideal.
#[test]
fn test_no_published_row_carries_a_field_equation_transformation() {
    for characteristic in super::PUBLISHED_CHARACTERISTICS {
        for entry in ladder() {
            if entry.digest_at(characteristic).is_none() {
                continue;
            }
            let built = instance(entry.name, characteristic, GREVLEX).expect("builds");
            if entry.digest_at(built.field.characteristic).is_none() {
                continue;
            }
            let transformation = built.transformation.unwrap_or_default();
            assert!(
                !transformation.contains("field equation"),
                "{} at {} adjoins the field equations, which is a different ideal",
                entry.name,
                characteristic
            );
        }
    }
}

/// `GF(32003)` is a published characteristic, and its rungs are a different ideal.
///
/// The corpus-identity half of #426: a small-prime row is not the same problem measured under
/// another parameter, it is another problem — which is why it needs its own frozen digest and
/// why `speedup_over` refuses to compare the two.
#[test]
fn test_the_small_prime_is_a_second_published_identity() {
    assert!(super::PUBLISHED_CHARACTERISTICS.contains(&SMALL_PRIME_CHARACTERISTIC));
    for name in ["katsura-6", "cyclic-6", "mq-planted-10", "mq-random-10"] {
        let small = instance(name, SMALL_PRIME_CHARACTERISTIC, GREVLEX).expect("builds");
        let reference = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_eq!(small.field.characteristic, SMALL_PRIME_CHARACTERISTIC);
        assert_ne!(
            small.digest(),
            reference.digest(),
            "{} has one identity at two fields, so the digest is not field-sensitive",
            name
        );
        let entry = ladder()
            .into_iter()
            .find(|entry| entry.name == name)
            .expect("in the ladder");
        assert_eq!(
            entry.digest_at(SMALL_PRIME_CHARACTERISTIC),
            Some(small.digest().as_str())
        );
    }
}

/// A narrower field does **not** narrow a sparse entry, which is why the small-prime rows are
/// not faster.
///
/// The measured result #426 expected to be a difference and is not: `GF(32003)` and
/// `GF(2^31 − 1)` are within noise for every engine on the one rung clear of every process floor
/// (`docs/research/cross-library-corpus.md` §4b-i). This is the mechanism for Zeebra's half of
/// it. What F4 allocates and streams is a `SparseRow` entry, `(usize, F)`, and the `usize`
/// forces 8-byte alignment — so a `u32` field is spent entirely on padding and the entry costs
/// the same bytes either way. The entry budget admits the same count, the elimination moves the
/// same bytes, and only a multiply got cheaper.
#[test]
fn test_a_narrow_field_does_not_narrow_a_sparse_entry() {
    use crate::fields::{PrimeFieldElement64, Zp32003};
    assert_eq!(std::mem::size_of::<Zp32003>(), 4);
    assert_eq!(
        std::mem::size_of::<PrimeFieldElement64<REFERENCE_CHARACTERISTIC>>(),
        8
    );
    assert_eq!(
        std::mem::size_of::<(usize, Zp32003)>(),
        std::mem::size_of::<(usize, PrimeFieldElement64<REFERENCE_CHARACTERISTIC>)>(),
        "a narrow field would make the small-prime rows cheaper only if it narrowed the entry"
    );
    assert_eq!(std::mem::size_of::<(usize, Zp32003)>(), 16);
}

/// Characteristic two is four-way for a basis and one-way for the eliminant, msolve having a
/// floor on that task alone.
#[test]
fn test_characteristic_two_keeps_the_basis_roster_and_loses_msolves_eliminant() {
    // Every engine's basis bound is an upper one, so all four reach GF(2) — verified by running
    // each of them on `cyclic-5` over GF(2), where all four agree on a 20-element basis.
    assert_eq!(
        corroboration_for(Task::ReducedGrobnerBasis, super::BINARY_CHARACTERISTIC),
        Corroboration::FourWay,
        "no engine has a lower bound on the basis task"
    );
    // The eliminant loses msolve to its floor, leaving Singular alone and nothing to
    // triangulate against.
    assert_eq!(
        corroboration_for(Task::UnivariateEliminant, super::BINARY_CHARACTERISTIC),
        Corroboration::SoleEngine,
        "msolve's adapter declines eliminants at GF(2)"
    );
    assert!(
        !corroboration_for(Task::UnivariateEliminant, super::BINARY_CHARACTERISTIC)
            .can_triangulate()
    );
    // Conversion is unaffected: Singular and Sagebrush both have upper bounds only.
    assert_eq!(
        corroboration_for(Task::LexBasisByConversion, super::BINARY_CHARACTERISTIC),
        Corroboration::TwoWay
    );
}

/// msolve's eliminant floor is declared, and sits below the small prime but above GF(2).
#[test]
fn test_msolves_eliminant_has_a_floor_as_well_as_a_ceiling() {
    use crate::grobner::external::msolve::{
        MAX_CHARACTERISTIC_ELIMINANT, MIN_CHARACTERISTIC, MIN_CHARACTERISTIC_ELIMINANT,
    };
    const {
        assert!(
            MIN_CHARACTERISTIC_ELIMINANT > MIN_CHARACTERISTIC
                && MIN_CHARACTERISTIC_ELIMINANT < MAX_CHARACTERISTIC_ELIMINANT,
            "the eliminant is bounded on both sides, strictly inside the basis path's range"
        )
    };
    const {
        assert!(
            super::BINARY_CHARACTERISTIC < MIN_CHARACTERISTIC_ELIMINANT
                && SMALL_PRIME_CHARACTERISTIC >= MIN_CHARACTERISTIC_ELIMINANT,
            "GF(2) is below the floor and 32003 above it, which is the whole of the \
             difference between the two published small characteristics for this task"
        )
    };
}

/// `GF(32003)` is what adds msolve to the eliminant task.
///
/// The measurement argument for #426, stated as arithmetic over the engine ceilings rather than
/// as prose. msolve's eliminant stops below `1515531529` and the reference prime is above it, so
/// at `2^31 − 1` the eliminant has one external engine and nothing to triangulate it. At `32003`
/// it has two. Only Singular and msolve have the task at all, so two is its maximum.
#[test]
fn test_the_small_prime_adds_msolve_to_the_eliminant_task() {
    const {
        assert!(
            SMALL_PRIME_CHARACTERISTIC < ceilings::MSOLVE_ELIMINANT
                && REFERENCE_CHARACTERISTIC > ceilings::MSOLVE_ELIMINANT,
            "the whole eliminant argument rests on the two primes straddling msolve's bound"
        )
    };
    assert_eq!(
        corroboration_for(Task::UnivariateEliminant, REFERENCE_CHARACTERISTIC),
        Corroboration::SoleEngine,
        "msolve is out above its eliminant bound, and only Singular else has the task"
    );
    assert_eq!(
        corroboration_for(Task::UnivariateEliminant, SMALL_PRIME_CHARACTERISTIC),
        Corroboration::TwoWay,
        "at 32003 msolve's sparse-FGLM is available, so the eliminant gains a second opinion"
    );
    assert!(
        corroboration_for(Task::UnivariateEliminant, SMALL_PRIME_CHARACTERISTIC).can_triangulate()
    );
    // The basis task is unaffected: it was already four-way at the reference prime.
    assert_eq!(
        corroboration_for(Task::ReducedGrobnerBasis, SMALL_PRIME_CHARACTERISTIC),
        Corroboration::FourWay
    );
}

/// The conversion task's **comparands** are Singular and Sagebrush — not msolve, not Groebner.jl.
///
/// A correction with teeth, because #426 was filed believing `GF(32003)` would add msolve here.
/// It does not: msolve has **no lex order at all** (`-g` is grevlex only, `-e` is a two-block
/// degrevlex elimination order, and the parametrization is not a basis), so `msolve.rs`
/// refuses the task by name before any field is looked at. Sagebrush is the opposite error —
/// `corpus.rs` recorded it as having no FGLM route when `fglm.rs` has one, capped at `2^31`,
/// and the board holds fourteen completed Sagebrush conversion rows. The two mistakes cancelled
/// in the *count*, which is why neither was caught by a corroboration assertion.
#[test]
fn test_the_conversion_comparands_are_singular_and_sagebrush() {
    let converts = |characteristic: u64| -> Vec<&'static str> {
        super::ENGINES
            .iter()
            .copied()
            .filter(|engine| {
                super::ceiling_for(engine, Task::LexBasisByConversion)
                    .is_some_and(|ceiling| characteristic < ceiling)
            })
            .collect()
    };
    assert_eq!(
        converts(SMALL_PRIME_CHARACTERISTIC),
        vec!["singular", "sagebrush"]
    );
    assert_eq!(
        converts(REFERENCE_CHARACTERISTIC),
        vec!["singular", "sagebrush"]
    );
    for (engine, why) in [
        ("msolve", "no lex order at any field"),
        ("groebner.jl", "no FGLM in 0.10.11"),
    ] {
        assert!(
            super::ceiling_for(engine, Task::LexBasisByConversion).is_none(),
            "{} has {}; this is a missing task, not a ceiling",
            engine,
            why
        );
    }
    // Above Sagebrush's FGLM cap nothing converts, which is why a conversion row there has
    // no comparand rather than one.
    assert!(
        converts(1 << 40).is_empty(),
        "Sagebrush's FGLM cap is 2^31, an eighth of its basis bound, and Singular stops there"
    );
}

/// The manifest is line-oriented ASCII, one line per rung per identity, with its digest.
///
/// The row count is the sum over rungs of how many identities each has — two for a family whose
/// field varies and one for a single-field row — which is exactly `digests.len()` summed, so the
/// manifest and the frozen table cannot disagree about how many problems the corpus holds.
#[test]
fn test_the_manifest_lists_every_rung_with_its_digest() {
    let text = manifest();
    assert!(text.starts_with("# zeebra cross-library corpus"));
    let rows: Vec<&str> = text
        .lines()
        .filter(|line| !line.starts_with('#'))
        .filter(|line| !line.is_empty())
        .collect();
    let identities: usize = ladder().iter().map(|entry| entry.digests.len()).sum();
    assert_eq!(rows.len(), identities);
    let mut digests: BTreeSet<&str> = BTreeSet::new();
    for row in &rows {
        let columns: Vec<&str> = row.split(' ').collect();
        assert_eq!(columns.len(), 8, "{}", row);
        // The characteristic column, which is what makes a two-identity rung legible.
        assert!(columns[6].parse::<u64>().is_ok(), "{}", row);
        assert_eq!(columns[7].len(), 64, "a full sha256 digest: {}", row);
        assert!(columns[7].chars().all(|c| c.is_ascii_hexdigit()));
        assert!(digests.insert(columns[7]), "a repeated digest: {}", row);
    }
    // Sorted, so the file is diffable across runs.
    let mut sorted = rows.clone();
    sorted.sort();
    assert_eq!(rows, sorted);
}

/// The generated systems are the ones `benchmark_systems` defines, not a copy.
///
/// Guards the corpus becoming a second definition that drifts: the text is rendered from the
/// library's own generators, and this checks the round trip back through the parser.
#[test]
fn test_the_corpus_text_round_trips_to_the_library_system() {
    let built = instance("cyclic-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let parsed: BTreeSet<String> = built
        .system
        .iter()
        .map(|text| {
            let polynomial: MultivariatePolynomial<5, F> =
                MultivariatePolynomial::parse(text, names::<5>()).expect("parses");
            // The renderer and not `Debug`: a term map's iteration order is not canonical,
            // so two equal polynomials can format differently.
            crate::grobner::differential::polynomial_to_string(&polynomial, &names::<5>(), GREVLEX)
        })
        .collect();
    let direct: BTreeSet<String> = cyclic::<5, F>()
        .iter()
        .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<5>(), GREVLEX))
        .collect();
    assert_eq!(parsed, direct);

    let built = instance("katsura-5", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
    let parsed: BTreeSet<String> = built
        .system
        .iter()
        .map(|text| {
            let polynomial: MultivariatePolynomial<5, F> =
                MultivariatePolynomial::parse(text, names::<5>()).expect("parses");
            // The renderer and not `Debug`: a term map's iteration order is not canonical,
            // so two equal polynomials can format differently.
            crate::grobner::differential::polynomial_to_string(&polynomial, &names::<5>(), GREVLEX)
        })
        .collect();
    let direct: BTreeSet<String> = katsura::<5, F>()
        .iter()
        .map(|p| crate::grobner::differential::polynomial_to_string(p, &names::<5>(), GREVLEX))
        .collect();
    assert_eq!(parsed, direct);
}
