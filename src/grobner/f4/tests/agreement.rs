use super::*;

/// F4 returns a reduced Gröbner basis for every system in the corpus, under every order.
#[test]
fn test_f4_returns_a_reduced_grobner_basis() {
    for order in ALL_ORDERS {
        for strings in corpus() {
            let context = format!("{:?} under {}", strings, order.name());
            assert_is_reduced_grobner_basis(&system(&strings), order, &context);
        }
    }
}

/// F4 and Buchberger agree exactly, as sequences, on the whole corpus under every order.
#[test]
fn test_f4_agrees_with_buchberger() {
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            assert_eq!(
                f4(&f, order).expect("within limits"),
                buchberger(&f, order),
                "{:?} under {}",
                strings,
                order.name()
            );
        }
    }
}

/// And with the naive textbook reference, on the systems it can finish.
#[test]
fn test_f4_agrees_with_the_naive_reference() {
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            assert_eq!(
                f4(&f, order).expect("within limits"),
                buchberger_reference(&f, order),
                "{:?} under {}",
                strings,
                order.name()
            );
        }
    }
}

/// The benchmark families agree with Buchberger, including at four and five variables.
#[test]
fn test_f4_agrees_with_buchberger_on_the_benchmark_families() {
    for order in ALL_ORDERS {
        assert_eq!(
            f4(&cyclic::<3, F>(), order).expect("within limits"),
            buchberger(&cyclic::<3, F>(), order),
            "cyclic-3 under {}",
            order.name()
        );
        assert_eq!(
            f4(&cyclic::<4, F>(), order).expect("within limits"),
            buchberger(&cyclic::<4, F>(), order),
            "cyclic-4 under {}",
            order.name()
        );
        assert_eq!(
            f4(&katsura::<3, F>(), order).expect("within limits"),
            buchberger(&katsura::<3, F>(), order),
            "katsura-3 under {}",
            order.name()
        );
        assert_eq!(
            f4(&katsura::<4, F>(), order).expect("within limits"),
            buchberger(&katsura::<4, F>(), order),
            "katsura-4 under {}",
            order.name()
        );
    }

    // katsura-5 under the graded orders only: lex is slow enough in a debug build to dominate the
    // suite, and `test_f4_on_larger_systems` covers it in release.
    for order in [
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        assert_eq!(
            f4(&katsura::<5, F>(), order).expect("within limits"),
            buchberger(&katsura::<5, F>(), order),
            "katsura-5 under {}",
            order.name()
        );
    }
}

/// Agreement on larger instances, which a debug build is too slow to run in the default suite.
///
/// Run with `cargo test --release -- --ignored test_f4_on_larger_systems`.
#[test]
#[ignore] // Slow: katsura-5 under lex and katsura-6 take minutes in a debug build.
fn test_f4_on_larger_systems() {
    type G = Zp2147483647;

    assert_eq!(
        f4(&katsura::<5, G>(), MonomialOrder::Lexicographic).expect("within limits"),
        buchberger(&katsura::<5, G>(), MonomialOrder::Lexicographic),
        "katsura-5 under lex"
    );

    for order in [
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        assert_eq!(
            f4(&katsura::<6, G>(), order).expect("within limits"),
            buchberger(&katsura::<6, G>(), order),
            "katsura-6 under {}",
            order.name()
        );
        assert_eq!(
            f4(&cyclic::<5, G>(), order).expect("within limits"),
            buchberger(&cyclic::<5, G>(), order),
            "cyclic-5 under {}",
            order.name()
        );
    }

    let point: Vec<G> = [3u64, 5, 7, 11, 13, 17]
        .iter()
        .map(|v| G::new(*v))
        .collect();
    for order in ALL_ORDERS {
        assert_eq!(
            f4(&planted::<6, G>(&point), order).expect("within limits"),
            buchberger(&planted::<6, G>(&point), order),
            "planted-6 under {}",
            order.name()
        );
    }
}

/// A basis committed from Groebner.jl, so the suite does not rely only on Zeebra's own engines.
///
/// ```julia
/// julia> using Groebner, AbstractAlgebra
/// julia> R, (x, y, z) = polynomial_ring(GF(13), ["x", "y", "z"], internal_ordering=:lex)
/// julia> groebner([x + y + z, x*y + x*z + y*z, x*y*z - 1])
/// 3-element Vector{...}:
///  x + y + z
///  y^2 + y*z + z^2
///  z^3 + 12
/// ```
#[test]
fn test_f4_agrees_with_an_external_reference_basis() {
    let order = MonomialOrder::Lexicographic;
    let f = system(&["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"]);
    let expected = system(&["x + y + z", "y^2 + y*z + z^2", "z^3 - 1"]);
    assert_eq!(f4(&f, order).expect("within limits"), expected);
}

/// The zero ideal has an empty basis, however it is spelled.
#[test]
fn test_zero_ideal() {
    let zero = MultivariatePolynomial::<3, F>::zero();
    for order in ALL_ORDERS {
        assert!(f4::<3, F>(&[], order).expect("within limits").is_empty());
        assert!(f4(std::slice::from_ref(&zero), order)
            .expect("within limits")
            .is_empty());
        assert!(f4(&[zero.clone(), zero.clone()], order)
            .expect("within limits")
            .is_empty());
    }
}

/// Zero generators mixed with real ones make no difference.
#[test]
fn test_zero_generators_are_ignored() {
    let zero = MultivariatePolynomial::<3, F>::zero();
    for order in ALL_ORDERS {
        let without = f4(&[parse("x + y"), parse("y^2 - 1")], order).expect("within limits");
        let with = f4(
            &[parse("x + y"), zero.clone(), parse("y^2 - 1"), zero.clone()],
            order,
        )
        .expect("within limits");
        assert_eq!(with, without, "{}", order.name());
    }
}

/// An inconsistent system generates the whole ring, whose reduced basis is {1}.
#[test]
fn test_inconsistent_systems() {
    for order in ALL_ORDERS {
        for strings in [
            vec!["x", "x - 1"],
            vec!["x + y", "x + y - 1"],
            vec!["1"],
            vec!["x^2 + 1", "x^2 + 2"],
        ] {
            let basis = f4(&system(&strings), order).expect("within limits");
            assert_eq!(basis.len(), 1, "{:?} under {}", strings, order.name());
            assert!(
                basis[0].is_one(),
                "{:?} under {}: got {}",
                strings,
                order.name(),
                basis[0]
            );
        }
    }
}

/// The basis is a function of the ideal, not of how the generators were given or how often.
#[test]
fn test_result_is_canonical() {
    for order in ALL_ORDERS {
        let f = system(&["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"]);
        let first = f4(&f, order).expect("within limits");

        for _ in 0..8 {
            assert_eq!(
                f4(&f, order).expect("within limits"),
                first,
                "{}: repeated runs disagree",
                order.name()
            );
        }

        // Permuting the generators.
        let permuted = [f[2].clone(), f[0].clone(), f[1].clone()];
        assert_eq!(
            f4(&permuted, order).expect("within limits"),
            first,
            "{}: generator order changed the result",
            order.name()
        );

        // Duplicating one, and scaling another by a unit.
        let padded = [
            f[0].clone(),
            f[0].clone(),
            f[1].scale(&F::new(5)),
            f[2].clone(),
        ];
        assert_eq!(
            f4(&padded, order).expect("within limits"),
            first,
            "{}: duplicates or scalars changed the result",
            order.name()
        );
    }
}

/// The batch size changes the matrices but not the answer, down to one pair per batch.
#[test]
fn test_batch_size_does_not_change_the_answer() {
    for order in ALL_ORDERS {
        for strings in corpus() {
            let f = system(&strings);
            let expected = buchberger(&f, order);

            for limit in [None, Some(1), Some(2), Some(5), Some(1000)] {
                let options = F4Options {
                    pairs: F4Pairs {
                        max_pairs_per_batch: limit,
                        ..F4Pairs::default()
                    },
                    ..F4Options::conventional()
                };
                let (basis, statistics) =
                    f4_with_options(&f, order, &options).expect("within limits");
                assert_eq!(
                    basis,
                    expected,
                    "{:?} under {} with batch limit {:?}",
                    strings,
                    order.name(),
                    limit
                );
                if let Some(limit) = limit {
                    assert!(
                        statistics.max_pairs_per_batch <= limit,
                        "{:?}: a batch of {} exceeded the limit of {}",
                        strings,
                        statistics.max_pairs_per_batch,
                        limit
                    );
                }
            }
        }
    }
}

/// Batching really does mean fewer matrices and far fewer wasted ones, which is F4's premise.
///
/// On katsura-5 under grevlex, one pair per batch costs 49 matrices of which 39 produce nothing;
/// batching costs 6, of which 2 produce nothing. What it does *not* reliably do is make the
/// matrices larger: a single-pair batch still drags in every reducer multiple its two rows need,
/// so the row counts are comparable and under grlex the batched matrices are marginally smaller.
/// The saving is in the number of eliminations, not their size.
#[test]
fn test_batching_reduces_the_number_of_matrices() {
    let order = MonomialOrder::GradedReverseLexicographic;
    let f = katsura::<5, F>();

    let one_at_a_time = f4_with_options(
        &f,
        order,
        &F4Options {
            pairs: F4Pairs {
                max_pairs_per_batch: Some(1),
                ..F4Pairs::default()
            },
            ..F4Options::conventional()
        },
    )
    .expect("within limits")
    .1;
    let batched = f4_with_options(&f, order, &F4Options::conventional())
        .expect("within limits")
        .1;

    assert!(
        batched.batches < one_at_a_time.batches,
        "batching did not reduce the matrix count: {} against {}",
        batched.batches,
        one_at_a_time.batches
    );
    assert!(
        batched.max_pairs_per_batch > 1,
        "no batch held more than one pair"
    );
    assert!(
        batched.empty_batches < one_at_a_time.empty_batches,
        "batching did not absorb the wasted reductions: {} against {}",
        batched.empty_batches,
        one_at_a_time.empty_batches
    );
    // The same answer either way, which is the point of being allowed to choose.
    assert_eq!(
        f4_with_options(&f, order, &F4Options::conventional())
            .unwrap()
            .0,
        buchberger(&f, order)
    );
}

/// Several fields, including ones small enough for coefficients to collide.
#[test]
fn test_f4_over_several_fields() {
    fn check<G: FiniteField>(name: &str) {
        let vars = ["x", "y", "z"];
        for order in ALL_ORDERS {
            for strings in [
                vec!["x + y + z", "x*y + x*z + y*z", "x*y*z - 1"],
                vec!["x^2 - y", "x*y - 1"],
                vec!["x*z - y^2", "x^3 - z^2"],
            ] {
                let f: Vec<MultivariatePolynomial<3, G>> = strings
                    .iter()
                    .map(|s| MultivariatePolynomial::parse(s, vars).unwrap())
                    .collect();
                assert_eq!(
                    f4(&f, order).expect("within limits"),
                    buchberger(&f, order),
                    "{:?} over {} under {}",
                    strings,
                    name,
                    order.name()
                );
            }
        }
    }

    check::<Zp7>("GF(7)");
    check::<Zp13>("GF(13)");
    check::<Zp541>("GF(541)");
    check::<Zp2147483647>("GF(2^31 - 1)");
}

/// F4 and Buchberger agree on randomly generated small systems, over four characteristics.
///
/// The deterministic corpus above is hand-picked, and hand-picked examples are chosen by whoever
/// already understands the algorithm — which is exactly the wrong selection criterion for finding
/// the combinations of cancellation and leading-monomial coincidence that break it. Random systems
/// are not cleverer, only less biased.
///
/// Characteristic two and three are included because they make coefficients collide constantly:
/// over GF(2) every nonzero coefficient is one, so cancellations that a large field would never
/// produce happen in almost every reduction. Seeded, so a failure is reproducible.
#[test]
fn test_f4_agrees_with_buchberger_on_random_systems() {
    use rand::{prelude::StdRng, Rng, SeedableRng};

    fn check<G: FiniteField>(name: &str, seed: u64, systems: usize) {
        let mut rng = StdRng::seed_from_u64(seed);
        let mut nontrivial = 0;

        for case in 0..systems {
            // Two or three sparse generators of degree at most two in three variables. Kept small
            // because Buchberger is the oracle and has to finish.
            let count = 2 + (case % 2);
            let f: Vec<MultivariatePolynomial<3, G>> = (0..count)
                .map(|_| {
                    let terms: Vec<(crate::Monomial<3>, G)> = (0..3)
                        .map(|_| {
                            let mut exponents = [0u32; 3];
                            exponents[rng.gen_range(0..3)] += 1;
                            if rng.gen_bool(0.6) {
                                exponents[rng.gen_range(0..3)] += 1;
                            }
                            // A zero coefficient would just drop the term, which is fine, but a
                            // nonzero one keeps the generator interesting.
                            let mut coefficient = G::random(&mut rng);
                            if coefficient.is_zero() {
                                coefficient = G::ONE;
                            }
                            (crate::Monomial::new(&exponents), coefficient)
                        })
                        .collect();
                    MultivariatePolynomial::new(&terms)
                })
                .collect();

            if f.iter().all(|p| p.is_zero()) {
                continue;
            }
            nontrivial += 1;

            for order in ALL_ORDERS {
                assert_eq!(
                    f4(&f, order).expect("within limits"),
                    buchberger(&f, order),
                    "{} case {} under {}: {:?}",
                    name,
                    case,
                    order.name(),
                    f.iter().map(|p| p.to_string()).collect::<Vec<_>>()
                );
            }
        }

        // Guard against the generator silently producing nothing worth comparing, which would
        // make this test pass vacuously.
        assert!(
            nontrivial >= systems / 2,
            "{}: only {} of {} systems were nonzero",
            name,
            nontrivial,
            systems
        );
    }

    check::<PrimeFieldElement64<2>>("GF(2)", 1, 120);
    check::<PrimeFieldElement64<3>>("GF(3)", 2, 120);
    check::<Zp7>("GF(7)", 3, 120);
    check::<Zp2147483647>("GF(2^31 - 1)", 4, 120);
}

/// grevlex gives a different and smaller basis than grlex, as it should.
#[test]
fn test_f4_distinguishes_the_graded_orders() {
    let f = system(&["x*z - y^2", "x^3 - z^2"]);
    let grlex = f4(&f, MonomialOrder::GradedLexicographic).expect("within limits");
    let grevlex = f4(&f, MonomialOrder::GradedReverseLexicographic).expect("within limits");

    assert_ne!(grlex, grevlex);
    assert_eq!(grlex.len(), 5, "grlex basis size changed");
    assert_eq!(grevlex.len(), 2, "grevlex basis size changed");
}

/// The planted solution survives: solving the F4 basis recovers the point it was built around.
#[test]
fn test_f4_basis_retains_the_planted_solution() {
    type G = Zp541;
    let point: Vec<G> = [3u64, 5, 7, 11].iter().map(|v| G::new(*v)).collect();
    let f = planted::<4, G>(&point);

    for order in ALL_ORDERS {
        let basis = f4(&f, order).expect("within limits");
        for p in &basis {
            assert!(
                p.eval(&point).is_zero(),
                "{}: {} does not vanish at the planted point",
                order.name(),
                p
            );
        }
    }
}
