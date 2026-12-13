use crate::{
    fields::Zp2147483647 as F,
    grobner::{benchmark_systems::katsura, f4},
    test_support::hash_spread::assert_spreads_like_a_uniform_hash,
    Monomial, MonomialOrder, MonomialSet, MultivariatePolynomial,
};

/// Real monomial keys at the scale the maps see them: the supports of katsura-4 and katsura-5
/// Gröbner bases under all three orders, together with the supports of the pairwise products of
/// each basis — which is what a multiply accumulator is keyed by, and where the keys stop being
/// a few dozen.
fn real_support() -> Vec<Monomial<5>> {
    let orders = [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ];
    let mut support: Vec<Monomial<5>> = Vec::new();
    for order in orders {
        // katsura-4 embedded in five variables, which is itself a shape the crate meets: a
        // term rarely uses every variable, so trailing zero exponents are the common case.
        let four = f4::<4, F>(&katsura::<4, F>(), order).expect("within limits");
        let embedded: Vec<MultivariatePolynomial<5, F>> = four
            .iter()
            .map(|polynomial| {
                let terms: Vec<(Monomial<5>, F)> = polynomial
                    .terms()
                    .iter()
                    .map(|(monomial, coefficient)| {
                        let mut exponents = [0u32; 5];
                        exponents[..4].copy_from_slice(monomial.exponents());
                        (Monomial::<5>::new(&exponents), *coefficient)
                    })
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect();
        let five = f4::<5, F>(&katsura::<5, F>(), order).expect("within limits");
        for basis in [embedded, five] {
            for (i, left) in basis.iter().enumerate() {
                support.extend(left.terms().keys().copied());
                for right in &basis[i..] {
                    support.extend((left * right).terms().keys().copied());
                }
            }
        }
    }
    support.sort();
    support.dedup();
    support
}

/// On the support of real Gröbner bases the hash collides on nothing, spreads over buckets as a
/// uniform hash would, and leaves no deep bucket — and the set holding them keeps every key.
#[test]
fn test_no_collisions_on_a_real_support() {
    let support = real_support();
    assert!(
        support.len() > 100,
        "expected a nontrivial support, got {}",
        support.len()
    );

    let distinct: MonomialSet<5> = support.iter().copied().collect();
    assert_eq!(distinct.len(), support.len(), "the set lost a key");

    assert_spreads_like_a_uniform_hash(&support, "katsura-4 and katsura-5 bases");
}
