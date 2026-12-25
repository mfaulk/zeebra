//! Syzygies of a generating set, and lifting an ideal member to its cofactors (#2357).
//!
//! The crate has no free-module type, so an element `(a_0, …, a_{r−1})` of `R^r`, with
//! `R = k[x_1, …, x_N]`, is written as the polynomial `Σ a_i·e_i` in `k[e, x]`: one **tag
//! variable** per position. Adding every product `e_i·e_j` to an ideal of such polynomials makes
//! its part linear in the tags exactly the `R`-submodule they generate, and the two-block order
//! with the tags first, lexicographic, and `x` after them under grevlex is the
//! position-over-term module order. One F4 run then gives a module Gröbner basis
//! (`docs/research/syzygy-module-encoding.md` compares this with a `ModuleElement` type).
//!
//! For generators `g_1, …, g_m` the rows `(g_i, 0, …, 1, …, 0)` of `R^{1+m}` carry each generator
//! beside its own position. With position 0 ranked highest, the basis elements whose position 0 is
//! zero generate the syzygy module ([`syzygies`]), and reducing `(f, 0, …, 0)` leaves the negated
//! cofactors of `f` in positions `1..=m` when `f` is in the ideal ([`lift`]).
//!
//! Stable Rust cannot name the width `N + m + 1`, and `m` is a run-time value, so the caller names
//! a width `M` that leaves at least `m + 1` tags, and a shortfall is a typed error. Every F4 run is
//! under the caller's [`F4Options`], so a budget stops it with a typed [`F4Error`].

use std::fmt::{Display, Formatter};

use crate::{
    grobner::{f4_with_options, F4Error, F4Options},
    poly::{DivisionRoute, PreparedDivisors},
    BlockOrder, BlockOrderKind, FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

/// Why [`lift`], [`syzygies`] or [`submodule_contains`] returned no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SyzygyError {
    /// An F4 run stopped: a budget in the given [`F4Options`], or an invalid option.
    F4(F4Error),
    /// The working ring of `M` variables leaves fewer tag variables than the module has positions.
    TooFewTagVariables {
        /// The number of variables `N` of the polynomial ring.
        variables: usize,
        /// The positions to tag: one more than the number of generators for [`lift`] and
        /// [`syzygies`], the rank of the free module for [`submodule_contains`].
        positions: usize,
        /// The width `M` given; `variables + positions` is the least that serves.
        working_variables: usize,
    },
    /// [`submodule_contains`] was given vectors of different lengths.
    ComponentCount {
        /// The length of the first vector, taken as the rank of the free module.
        expected: usize,
        /// The differing length found.
        found: usize,
    },
}

impl From<F4Error> for SyzygyError {
    fn from(error: F4Error) -> Self {
        Self::F4(error)
    }
}

impl Display for SyzygyError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::F4(error) => write!(f, "F4 stopped: {}", error),
            Self::TooFewTagVariables {
                variables,
                positions,
                working_variables,
            } => write!(
                f,
                "{} positions over {} variables need a working ring of {} variables, and {} were given",
                positions,
                variables,
                variables + positions,
                working_variables
            ),
            Self::ComponentCount { expected, found } => write!(
                f,
                "a vector of {} components in a module of rank {}",
                found, expected
            ),
        }
    }
}

impl std::error::Error for SyzygyError {}

/// The cofactors of `f` on the generators: `c` with `Σ c_i · generators[i] == f`, or `None` when
/// `f` is not in the ideal they span.
///
/// This is Singular's `lift` for one polynomial. The cofactors are one valid choice, not a
/// canonical one: any two differ by a syzygy of the generators ([`syzygies`]). `M` is the width
/// of the working ring and must be at least `N + generators.len() + 1`; a larger `M` only costs
/// wider monomials. The identity is checked on return in debug builds.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{lift, F4Options}, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let generators = [parse("x*y-1"), parse("y^2-1")];
/// // x - y is in the ideal, though no generator's leading term divides a term of it.
/// let f = parse("x-y");
/// let cofactors = lift::<2, 5, _>(&generators, &f, &F4Options::default()).unwrap().unwrap();
/// let combination = &cofactors[0] * &generators[0] + &cofactors[1] * &generators[1];
/// assert_eq!(combination, f);
/// assert_eq!(lift::<2, 5, _>(&generators, &parse("x"), &F4Options::default()).unwrap(), None);
/// ```
///
/// # Errors
/// [`SyzygyError::TooFewTagVariables`] if `M < N + generators.len() + 1`, and
/// [`SyzygyError::F4`] if a budget in `options` stops the basis computation.
pub fn lift<const N: usize, const M: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    f: &MultivariatePolynomial<N, F>,
    options: &F4Options,
) -> Result<Option<Vec<MultivariatePolynomial<N, F>>>, SyzygyError> {
    let module = ModuleBasis::<N, M, F>::new(&graph(generators), generators.len() + 1, options)?;
    let mut target = vec![MultivariatePolynomial::zero(); generators.len() + 1];
    target[0] = f.clone();
    let mut remainder = module.reduce(&target);
    if !remainder[0].is_zero() {
        return Ok(None);
    }
    let cofactors: Vec<_> = remainder.drain(1..).map(|r| -r).collect();
    debug_assert!(
        combination(&cofactors, generators) == *f,
        "the cofactors do not combine to f"
    );
    Ok(Some(cofactors))
}

/// Generators of the syzygy module of `generators`: vectors `s` with
/// `Σ s_i · generators[i] == 0`, such that every such vector is a combination of those returned
/// with polynomial coefficients.
///
/// This is Singular's `syz`. The vectors returned are the reduced Gröbner basis of the syzygy
/// module under the position-over-term order (first position highest, grevlex within a position),
/// which is a generating set and in general not a minimal one. A zero generator contributes the
/// unit vector at its position, and no generators have no syzygies. `M` is the width of the
/// working ring and must be at least `N + generators.len() + 1`. The identity is checked on return
/// in debug builds.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{syzygies, F4Options}, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// // The only relations between x and y are the multiples of y·x − x·y = 0.
/// let module = syzygies::<2, 5, _>(&[parse("x"), parse("y")], &F4Options::default()).unwrap();
/// assert_eq!(module, vec![vec![parse("y"), parse("-x")]]);
/// ```
///
/// # Errors
/// [`SyzygyError::TooFewTagVariables`] if `M < N + generators.len() + 1`, and
/// [`SyzygyError::F4`] if a budget in `options` stops the basis computation.
pub fn syzygies<const N: usize, const M: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<Vec<Vec<MultivariatePolynomial<N, F>>>, SyzygyError> {
    let module = ModuleBasis::<N, M, F>::new(&graph(generators), generators.len() + 1, options)?;
    let syzygies: Vec<Vec<_>> = module
        .vectors()
        .into_iter()
        .filter(|v| v[0].is_zero())
        .map(|mut v| v.split_off(1))
        .collect();
    debug_assert!(
        syzygies
            .iter()
            .all(|s| combination(s, generators).is_zero()),
        "a vector returned is not a syzygy"
    );
    Ok(syzygies)
}

/// Whether `element` is in the submodule of the free module `R^r` that `module` generates:
/// whether it is a combination of those vectors with polynomial coefficients.
///
/// The rank `r` is `element.len()`, and every vector of `module` has that many components. `M` is
/// the width of the working ring and must be at least `N + r`. Two generating sets span the same
/// module exactly when each vector of either is in the module of the other, which is how a
/// syzygy module is compared with another system's.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{submodule_contains, F4Options}, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let module = [vec![parse("y"), parse("-x")]];
/// let options = F4Options::default();
/// let multiple = [parse("x*y+y"), parse("-x^2-x")];
/// assert!(submodule_contains::<2, 4, _>(&module, &multiple, &options).unwrap());
/// assert!(!submodule_contains::<2, 4, _>(&module, &[parse("1"), parse("0")], &options).unwrap());
/// ```
///
/// # Errors
/// [`SyzygyError::ComponentCount`] if a vector of `module` has another length than `element`,
/// [`SyzygyError::TooFewTagVariables`] if `M < N + element.len()`, and [`SyzygyError::F4`] if a
/// budget in `options` stops the basis computation.
pub fn submodule_contains<const N: usize, const M: usize, F: FiniteField>(
    module: &[Vec<MultivariatePolynomial<N, F>>],
    element: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
) -> Result<bool, SyzygyError> {
    let rank = element.len();
    if let Some(vector) = module.iter().find(|vector| vector.len() != rank) {
        return Err(SyzygyError::ComponentCount {
            expected: rank,
            found: vector.len(),
        });
    }
    let basis = ModuleBasis::<N, M, F>::new(module, rank, options)?;
    Ok(basis.reduce(element).iter().all(|c| c.is_zero()))
}

/// The rows `(g_i, 0, …, 1, …, 0)` of `R^{1+m}`: each generator beside its own position.
fn graph<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
) -> Vec<Vec<MultivariatePolynomial<N, F>>> {
    generators
        .iter()
        .enumerate()
        .map(|(i, g)| {
            let mut row = vec![MultivariatePolynomial::zero(); generators.len() + 1];
            row[0] = g.clone();
            row[i + 1] = MultivariatePolynomial::one();
            row
        })
        .collect()
}

/// `Σ coefficients[i] · generators[i]`.
fn combination<const N: usize, F: FiniteField>(
    coefficients: &[MultivariatePolynomial<N, F>],
    generators: &[MultivariatePolynomial<N, F>],
) -> MultivariatePolynomial<N, F> {
    coefficients
        .iter()
        .zip(generators)
        .fold(MultivariatePolynomial::zero(), |sum, (c, g)| sum + c * g)
}

/// A Gröbner basis of a submodule of `R^rank` under position-over-term, held in the tag encoding:
/// position `i` is the variable `i` of the working ring, and `x` is its last `N` variables.
struct ModuleBasis<const N: usize, const M: usize, F: FiniteField> {
    rank: usize,
    order: MonomialOrder,
    /// The reduced basis of the encoding ideal: the module's basis, linear in the tags, and the
    /// products of two tags.
    basis: Vec<MultivariatePolynomial<M, F>>,
}

impl<const N: usize, const M: usize, F: FiniteField> ModuleBasis<N, M, F> {
    fn new(
        generators: &[Vec<MultivariatePolynomial<N, F>>],
        rank: usize,
        options: &F4Options,
    ) -> Result<Self, SyzygyError> {
        if M < N + rank {
            return Err(SyzygyError::TooFewTagVariables {
                variables: N,
                positions: rank,
                working_variables: M,
            });
        }
        let tags = M - N;
        // With no `x` or no tag there is one block, and lex on the tags alone ranks positions.
        let order = BlockOrder::checked(
            M,
            tags,
            BlockOrderKind::Lexicographic,
            BlockOrderKind::GradedReverseLexicographic,
        )
        .map_or(MonomialOrder::Lexicographic, MonomialOrder::Block);
        let mut encoded: Vec<MultivariatePolynomial<M, F>> =
            generators.iter().map(|vector| encode(vector)).collect();
        for i in 0..rank {
            for j in i..rank {
                let mut exponents = [0u32; M];
                exponents[i] += 1;
                exponents[j] += 1;
                encoded.push(MultivariatePolynomial::new(&[(
                    Monomial::new(&exponents),
                    F::one(),
                )]));
            }
        }
        let (basis, _) = f4_with_options(&encoded, order, options)?;
        Ok(Self { rank, order, basis })
    }

    /// The basis as vectors: its elements linear in the tags.
    fn vectors(&self) -> Vec<Vec<MultivariatePolynomial<N, F>>> {
        self.basis
            .iter()
            .filter(|p| tag_degree::<N, M, F>(p) == 1)
            .map(|p| decode(p, self.rank))
            .collect()
    }

    /// The normal form of `vector` by the basis: zero exactly on the module's elements.
    fn reduce(&self, vector: &[MultivariatePolynomial<N, F>]) -> Vec<MultivariatePolynomial<N, F>> {
        let divisors = PreparedDivisors::new(&self.basis, self.order);
        let remainder = divisors.normal_form(&encode(vector), DivisionRoute::default());
        decode(&remainder, self.rank)
    }
}

/// The degree in the tags of a polynomial homogeneous in them.
fn tag_degree<const N: usize, const M: usize, F: FiniteField>(
    p: &MultivariatePolynomial<M, F>,
) -> u32 {
    p.terms()
        .keys()
        .next()
        .map_or(0, |m| m.exponents()[..M - N].iter().sum())
}

/// `Σ vector[i] · e_i` in the working ring.
fn encode<const N: usize, const M: usize, F: FiniteField>(
    vector: &[MultivariatePolynomial<N, F>],
) -> MultivariatePolynomial<M, F> {
    let tags = M - N;
    let terms: Vec<(Monomial<M>, F)> = vector
        .iter()
        .enumerate()
        .flat_map(|(position, component)| {
            component.terms().iter().map(move |(m, c)| {
                let mut exponents = [0u32; M];
                exponents[position] = 1;
                exponents[tags..].copy_from_slice(m.exponents());
                (Monomial::new(&exponents), *c)
            })
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// The vector of `R^rank` a polynomial linear in the tags stands for.
fn decode<const N: usize, const M: usize, F: FiniteField>(
    p: &MultivariatePolynomial<M, F>,
    rank: usize,
) -> Vec<MultivariatePolynomial<N, F>> {
    let tags = M - N;
    let mut components: Vec<Vec<(Monomial<N>, F)>> = vec![Vec::new(); rank];
    for (m, c) in p.terms().iter() {
        let position = m.exponents()[..tags]
            .iter()
            .position(|&e| e == 1)
            .expect("a module element is linear in the tags");
        components[position].push((Monomial::new(&m.exponents()[tags..]), *c));
    }
    components
        .iter()
        .map(|terms| MultivariatePolynomial::new(terms))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::Zp32003;

    type P2 = MultivariatePolynomial<2, Zp32003>;

    fn parse(text: &str) -> P2 {
        P2::parse(text, ["x", "y"]).unwrap()
    }

    fn vector(text: &str) -> Vec<P2> {
        text.split(", ").map(parse).collect()
    }

    #[test]
    fn test_a_vector_survives_the_tag_encoding() {
        let v = vector("x^2-y, 0, 3*x*y+1");
        let encoded = encode::<2, 6, Zp32003>(&v);
        let names = ["e0", "e1", "e2", "e3", "x", "y"];
        let expected = MultivariatePolynomial::parse("e0*x^2-e0*y+3*e2*x*y+e2", names).unwrap();
        assert_eq!(encoded, expected);
        assert_eq!(tag_degree::<2, 6, Zp32003>(&encoded), 1);
        assert_eq!(decode::<2, 6, Zp32003>(&encoded, 3), v);
        assert_eq!(
            decode::<2, 6, Zp32003>(&encode(&vector("0, 0")), 2),
            vector("0, 0")
        );
    }

    #[test]
    fn test_the_block_order_ranks_position_over_term() {
        let module = ModuleBasis::<2, 5, Zp32003>::new(&[], 3, &F4Options::default()).unwrap();
        let lead = |text: &str| {
            let p = encode::<2, 5, Zp32003>(&vector(text));
            decode::<2, 5, Zp32003>(&p.leading_term(module.order).into(), 3)
        };
        // Position 0 leads whatever the degrees, and grevlex decides within a position.
        assert_eq!(lead("1, x^5, y^7"), vector("1, 0, 0"));
        assert_eq!(lead("0, y, x^9"), vector("0, y, 0"));
        assert_eq!(lead("0, x*y+y^2+x^2, 0"), vector("0, x^2, 0"));
        assert!(module.vectors().is_empty());
    }

    #[test]
    fn test_a_module_basis_reduces_exactly_its_members_to_zero() {
        // The module spanned by (x, y) and (0, x^2) in R^2.
        let generators = [vector("x, y"), vector("0, x^2")];
        let module = ModuleBasis::<2, 4, Zp32003>::new(&generators, 2, &F4Options::default());
        let module = module.unwrap();
        assert_eq!(module.vectors(), vec![vector("x, y"), vector("0, x^2")]);
        let zero = vector("0, 0");
        // y*(x, y) - (0, x^2) is a member, and (0, y^2) alone is not.
        assert_eq!(module.reduce(&vector("x*y, y^2-x^2")), zero);
        assert_eq!(module.reduce(&vector("x*y, y^2")), vector("0, 0"));
        assert_eq!(module.reduce(&vector("0, y^2")), vector("0, y^2"));
        assert_eq!(module.reduce(&vector("x^2, 0")), vector("0, -x*y"));
    }
}
