//! #1967. Exact split on reduced grevlex bases, outside the dispatcher.
use zeebra::{
    fields::Zp65537 as F,
    grobner::fglm::{
        fglm_to_lex_with_options, ConversionRoute, ConversionStrategy, FglmOptions, FglmStatistics,
    },
    util::sha256_hex,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const LEX: MonomialOrder = MonomialOrder::Lexicographic;
type Poly<const N: usize> = MultivariatePolynomial<N, F>;

// Require a reduced source basis. Never detach the projection variable.
fn isolated<const N: usize>(basis: &[Poly<N>]) -> Vec<(usize, usize)> {
    let mut uses = [0; N];
    let supports: Vec<_> = basis
        .iter()
        .map(|p| {
            (0..N)
                .filter(|&i| p.terms().keys().any(|m| m.exponents()[i] != 0))
                .inspect(|&i| uses[i] += 1)
                .collect::<Vec<_>>()
        })
        .collect();
    supports
        .iter()
        .enumerate()
        .filter_map(|(index, s)| match s.as_slice() {
            &[i] if i + 1 < N && uses[i] == 1 && basis[index].degree() > 1 => Some((index, i)),
            _ => None,
        })
        .collect()
}

// A zero relation keeps the const-generic ring and the last variable in place.
// Abort the probe on failure. No second allowance for a fallback.
fn split<const N: usize>(
    basis: &[Poly<N>],
    options: &FglmOptions,
) -> Option<(Vec<Poly<N>>, FglmStatistics)> {
    let factors = isolated(basis);
    if factors.is_empty() {
        return None;
    }
    let mut core = basis.to_vec();
    for &(j, i) in &factors {
        core[j] = Poly::new(&[(Monomial::univariate(i, 1), F::new(1))]);
    }
    let (mut out, stats) =
        fglm_to_lex_with_options(&core, GREVLEX, options).expect("core conversion");
    for (j, _) in factors {
        let slot = out
            .iter_mut()
            .find(|p| **p == core[j])
            .expect("zero relation");
        *slot = basis[j].clone();
    }
    out.sort_by(|a, b| LEX.cmp(&b.leading_monomial(LEX), &a.leading_monomial(LEX)));
    Some((out, stats))
}

fn chain<const N: usize>(first: usize, d: u32) -> Vec<Poly<N>> {
    let x = Monomial::univariate;
    let one = F::new(1);
    let mut rows: Vec<_> = (first..N - 1)
        .map(|i| Poly::new(&[(x(i, d), one), (x(i + 1, 1), -one)]))
        .collect();
    rows.push(Poly::new(&[
        (x(N - 1, d), one),
        (x(first, 1), -one),
        (Monomial::one(), -one),
    ]));
    rows
}

// Separate cost census. The split itself never builds the full set.
fn census<const N: usize>(name: &str, basis: &[Poly<N>], dimension: usize) {
    let mut options = FglmOptions::recommended();
    options.max_quotient_dimension = dimension;
    let algebra = zeebra::grobner::fglm::QuotientAlgebra::new(basis, GREVLEX, &options).unwrap();
    assert_eq!(algebra.dimension(), dimension);
    let cells: Vec<_> = (0..N)
        .map(|i| {
            let op = algebra.operator(i);
            op.stored_cells() + op.standard_columns()
        })
        .collect();
    let entries: Vec<_> = (0..N)
        .map(|i| {
            let op = algebra.operator(i);
            op.stored_entries() + op.standard_columns()
        })
        .collect();
    println!(
        r#"{{"census":"{name}","dimension":{dimension},"cells":{cells:?},"entries":{entries:?},"isolated":{}}}"#,
        isolated(basis).len()
    );
}

fn check(name: &str, basis: &[Poly<5>], dimension: usize, expected: usize) {
    let mut options = FglmOptions::recommended();
    census(name, basis, dimension);
    let (out, s) = split(basis, &options).unwrap();
    assert_eq!(s.quotient_dimension, expected);
    if expected >= 128 {
        assert_eq!(s.conversion_route, ConversionRoute::Wiedemann);
    }
    if dimension <= options.max_quotient_dimension {
        options.conversion_strategy = ConversionStrategy::Classical;
        let (reference, full) = fglm_to_lex_with_options(basis, GREVLEX, &options).unwrap();
        assert_eq!(full.quotient_dimension, dimension);
        assert_eq!(out, reference);
    }
    println!(
        r#"{{"row":"{name}","dimension":{dimension},"core":{expected},"route":"{:?}","operators":{},"entries":{},"cells":{},"products":{},"span_cells":{},"basis_m33":"{}"}}"#,
        s.conversion_route,
        s.operators_built,
        s.operator_entries,
        s.memory.operator_cells,
        s.wiedemann_products,
        s.memory.span_cells,
        basis_m33(&out, 65537)
    );
}

fn main() {
    for d in [2, 3, 4, 5, 6, 10] {
        for (name, c) in [("wdns", 1), ("wdnr", 0)] {
            let mut rows = chain::<5>(1, d);
            let y = Monomial::univariate(0, 2);
            let mut terms = vec![(y, F::new(1))];
            if c != 0 {
                terms.push((Monomial::one(), -F::new(c)));
            }
            rows.insert(0, Poly::new(&terms));
            let core = (d as usize).pow(4);
            check(&format!("{name}-4-{d}"), &rows, 2 * core, core);
            // An occurrence in a tail blocks the split, even with unchanged leaders.
            rows[1] = Poly::new(&[
                (Monomial::univariate(1, d), F::new(1)),
                (Monomial::univariate(0, 1), -F::new(1)),
            ]);
            assert!(isolated(&rows).is_empty());
        }
    }
    let powers: Vec<Poly<5>> = (0..5)
        .map(|i| {
            Poly::new(&[
                (Monomial::univariate(i, 5), F::new(1)),
                (Monomial::one(), -F::new(i as u64 + 2)),
            ])
        })
        .collect();
    check("powers", &powers, 3125, 5);
    // A linear factor saves no dimension. The projection variable must stay.
    let linear = Poly::<2>::new(&[(Monomial::univariate(0, 1), F::new(1))]);
    let projection = Poly::<2>::new(&[(Monomial::univariate(1, 2), F::new(1))]);
    assert!(isolated(&[linear, projection]).is_empty());
    let wd = chain::<4>(0, 8);
    assert!(isolated(&wd).is_empty());
    census("wd-4-8", &wd, 4096);
    let cyclic = zeebra::grobner::f4(
        &zeebra::grobner::benchmark_systems::cyclic::<7, F>(),
        GREVLEX,
    )
    .unwrap();
    assert!(isolated(&cyclic).is_empty());
    census("cyclic-7", &cyclic, 924);
}
