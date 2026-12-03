//! Does a constraint system force a wire, once its inputs are fixed (#1368)? A circuit that does not
//! force its outputs is under-constrained. See `docs/guide/r1cs.md`, *Witness uniqueness*.
//!
//! Both questions take an [`Expansion`], so they serve R1CS, CCS and ACIR alike. Both rest on one
//! certificate: for a system `S` and a difference `d`, `1 ∈ ⟨S, 1 − t·d⟩` exactly when `d` vanishes
//! on every solution of `S` over the algebraic closure.

use std::fmt;

use rand::{CryptoRng, RngCore};

use crate::{
    grobner::{
        classify_ideal, f4_with_options, solve_one_with_options, F4Error, F4Options, IdealClass,
        SolveError, SolveOptions,
    },
    r1cs::Expansion,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// Random slices tried before a positive-dimensional question is left [`Uniqueness::Undecided`].
const SLICES: usize = 8;

/// What [`unique_at`] found about one wire.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Uniqueness<const N: usize, F: KnownOrder> {
    /// These inputs force the wire, over every extension of the field.
    Forced,
    /// These inputs force the wire over this field. Another value exists only over an extension.
    ForcedOverField,
    /// A solution with the same inputs and another value of the wire, as one value per variable of
    /// the expansion. It is checked against every polynomial of the expansion.
    Another([F; N]),
    /// Other values exist over the algebraic closure, in infinitely many solutions, and the random
    /// slices tried held none over this field. Neither a proof nor a counterexample.
    Undecided,
}

/// Why a uniqueness question got no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UniquenessError {
    /// A wire that is not a variable of the expansion.
    UnknownWire(u32),
    /// The expansion's capacity `N` is not its variable count, so some variables are padding.
    Padding {
        /// The variable count.
        variables: usize,
        /// `N`.
        capacity: usize,
    },
    /// [`unique_everywhere`]'s capacity `M` is below the variables it needs.
    Arity {
        /// Variables needed.
        needed: usize,
        /// `M`.
        capacity: usize,
    },
    /// The witness given is not a solution: this polynomial of the expansion is nonzero on it.
    NotASolution {
        /// The polynomial's index.
        polynomial: usize,
    },
    /// F4 stopped on a budget.
    F4(F4Error),
    /// The search for another solution stopped on a budget.
    Solve(SolveError),
}

impl From<F4Error> for UniquenessError {
    fn from(error: F4Error) -> Self {
        Self::F4(error)
    }
}

impl fmt::Display for UniquenessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "witness uniqueness: {self:?}")
    }
}

impl std::error::Error for UniquenessError {}

/// Whether `wire` can take another value while the wires in `inputs` keep theirs in `witness`, a
/// solution given as one value per variable of the expansion.
///
/// `M` must be `N + 1`: the certificate adds one variable.
///
/// # Errors
/// A [`UniquenessError`]. A crossed budget is an error, never an answer.
pub fn unique_at<const N: usize, const M: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    expansion: &Expansion<N, F>,
    inputs: &[u32],
    wire: u32,
    witness: &[F; N],
    options: &SolveOptions,
    rng: &mut R,
) -> Result<Uniqueness<N, F>, UniquenessError> {
    const { assert!(M == N + 1, "M must be N + 1: the variables and t") };
    let variables = expansion.variable_to_wire.len();
    if variables != N {
        return Err(UniquenessError::Padding {
            variables,
            capacity: N,
        });
    }
    let failing = |point: &[F; N]| {
        let polynomials = &expansion.polynomials;
        polynomials.iter().position(|p| !p.eval(point).is_zero())
    };
    if let Some(polynomial) = failing(witness) {
        return Err(UniquenessError::NotASolution { polynomial });
    }
    let output = variable_of(expansion, wire)?;
    let mut system: Vec<MultivariatePolynomial<M, F>> = expansion
        .polynomials
        .iter()
        .map(|p| rename(p, |i| i))
        .collect();
    for &input in inputs {
        let i = variable_of(expansion, input)?;
        system.push(pinned(i, witness[i]));
    }
    system.push(differs(pinned(output, witness[output]), N));

    let (basis, _) = f4_with_options(&system, ORDER, &options.f4)?;
    match classify_ideal(&basis, ORDER) {
        IdealClass::Unit => return Ok(Uniqueness::Forced),
        IdealClass::ZeroDimensional => {
            let found = solve(&basis, options, rng)?;
            return Ok(found.map_or(Uniqueness::ForcedOverField, Uniqueness::Another));
        }
        IdealClass::PositiveDimensional => {}
    }
    for _ in 0..SLICES {
        let mut slice = basis.clone();
        // Each pin makes one more variable a pure power, so this ends within `M` rounds.
        while let Some(free) = free_variable(&slice) {
            slice.push(pinned(free, F::random(rng)));
            slice = f4_with_options(&slice, ORDER, &options.f4)?.0;
        }
        if classify_ideal(&slice, ORDER) == IdealClass::Unit {
            continue;
        }
        if let Some(point) = solve(&slice, options, rng)? {
            return Ok(Uniqueness::Another(point));
        }
    }
    Ok(Uniqueness::Undecided)
}

/// Whether the wires in `inputs` force `wire` at every input, over every extension of the field.
///
/// `true` is a proof. `false` means two solutions over the algebraic closure agree on the inputs and
/// differ on `wire`; they need not lie in this field.
///
/// The question takes two copies of the system that share the inputs, and one variable more, so `M`
/// must be at least `2·variables − inputs + 1`. Extra capacity is harmless.
///
/// # Errors
/// A [`UniquenessError`]. A crossed budget is an error, never an answer.
pub fn unique_everywhere<const N: usize, const M: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    inputs: &[u32],
    wire: u32,
    options: &F4Options,
) -> Result<bool, UniquenessError> {
    let variables = expansion.variable_to_wire.len();
    let mut shared = vec![false; variables];
    for &input in inputs {
        shared[variable_of(expansion, input)?] = true;
    }
    let output = variable_of(expansion, wire)?;
    // Where each variable of the second copy goes.
    let mut next = variables;
    let second: Vec<usize> = (0..variables)
        .map(|i| {
            if shared[i] {
                i
            } else {
                next += 1;
                next - 1
            }
        })
        .collect();
    if next >= M {
        return Err(UniquenessError::Arity {
            needed: next + 1,
            capacity: M,
        });
    }
    let polynomials = &expansion.polynomials;
    let mut system: Vec<MultivariatePolynomial<M, F>> =
        polynomials.iter().map(|p| rename(p, |i| i)).collect();
    system.extend(polynomials.iter().map(|p| rename(p, |i| second[i])));
    let difference = variable::<M, F>(output) - variable::<M, F>(second[output]);
    system.push(differs(difference, next));
    let (basis, _) = f4_with_options(&system, ORDER, options)?;
    Ok(classify_ideal(&basis, ORDER) == IdealClass::Unit)
}

fn variable_of<const N: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    wire: u32,
) -> Result<usize, UniquenessError> {
    let wires = &expansion.variable_to_wire;
    let found = wires.iter().position(|w| *w == wire);
    found.ok_or(UniquenessError::UnknownWire(wire))
}

fn variable<const M: usize, F: FiniteField>(index: usize) -> MultivariatePolynomial<M, F> {
    MultivariatePolynomial::new(&[(Monomial::univariate(index, 1), F::one())])
}

/// `x_index − value`.
fn pinned<const M: usize, F: FiniteField>(index: usize, value: F) -> MultivariatePolynomial<M, F> {
    variable::<M, F>(index) - MultivariatePolynomial::new(&[(Monomial::one(), value)])
}

/// `1 − t·difference`, with `t` the variable `t`.
fn differs<const M: usize, F: FiniteField>(
    difference: MultivariatePolynomial<M, F>,
    t: usize,
) -> MultivariatePolynomial<M, F> {
    MultivariatePolynomial::one() - variable::<M, F>(t) * difference
}

/// The polynomial in `M` variables with variable `i` renamed to `to(i)`.
fn rename<const N: usize, const M: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    to: impl Fn(usize) -> usize,
) -> MultivariatePolynomial<M, F> {
    let terms: Vec<(Monomial<M>, F)> = p
        .terms()
        .iter()
        .map(|(monomial, coefficient)| {
            let mut exponents = [0u32; M];
            for (i, &e) in monomial
                .exponents()
                .iter()
                .enumerate()
                .filter(|(_, e)| **e > 0)
            {
                exponents[to(i)] = e;
            }
            (Monomial::new(&exponents), *coefficient)
        })
        .collect();
    MultivariatePolynomial::new(&terms)
}

/// The first variable with no pure power among a basis's leading monomials, unless the ideal is the
/// unit ideal.
fn free_variable<const M: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<M, F>],
) -> Option<usize> {
    if classify_ideal(basis, ORDER) != IdealClass::PositiveDimensional {
        return None;
    }
    let leading: Vec<Monomial<M>> = basis.iter().map(|p| p.leading_monomial(ORDER)).collect();
    (0..M).find(|&i| {
        let pure = |m: &Monomial<M>| u64::from(m.exponents()[i]) == m.degree();
        !leading.iter().any(pure)
    })
}

/// One point over `F` of a zero-dimensional system, without its last coordinate, `t`.
fn solve<const N: usize, const M: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<M, F>],
    options: &SolveOptions,
    rng: &mut R,
) -> Result<Option<[F; N]>, UniquenessError> {
    let (point, _) =
        solve_one_with_options(system, rng, options).map_err(UniquenessError::Solve)?;
    Ok(point.map(|point| std::array::from_fn(|i| point[i])))
}
