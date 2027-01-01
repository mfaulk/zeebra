//! Does a constraint system force a wire, once its inputs are fixed (#1368)? A circuit that does not
//! force its outputs is under-constrained. See `docs/guide/r1cs.md`, *Witness uniqueness*.
//!
//! Both questions take an [`Expansion`], so they serve R1CS, CCS and ACIR alike. Both rest on one
//! certificate: for a system `S` and a difference `d`, `1 ∈ ⟨S, 1 − t·d⟩` exactly when `d` vanishes
//! on every solution of `S` over the algebraic closure. Before it, [`forced_wires`] propagates what
//! the inputs force by two rules that need no basis (#2745).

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
    let known = propagate(expansion, &known_variables(expansion, inputs)?);
    if known[output] {
        return Ok(Uniqueness::Forced);
    }
    let mut system: Vec<MultivariatePolynomial<M, F>> = expansion
        .polynomials
        .iter()
        .map(|p| rename(p, |i| i))
        .collect();
    // A forced variable takes its witness value in every solution that shares the inputs.
    for i in (0..N).filter(|&i| known[i]) {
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
    let inputs = known_variables(expansion, inputs)?;
    let output = variable_of(expansion, wire)?;
    let needed = 2 * variables - inputs.iter().filter(|k| **k).count() + 1;
    if needed > M {
        return Err(UniquenessError::Arity {
            needed,
            capacity: M,
        });
    }
    // Two solutions that agree on the inputs agree on everything the inputs force.
    let shared = propagate(expansion, &inputs);
    if shared[output] {
        return Ok(true);
    }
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
    let polynomials = &expansion.polynomials;
    let mut system: Vec<MultivariatePolynomial<M, F>> =
        polynomials.iter().map(|p| rename(p, |i| i)).collect();
    system.extend(polynomials.iter().map(|p| rename(p, |i| second[i])));
    let difference = variable::<M, F>(output) - variable::<M, F>(second[output]);
    system.push(differs(difference, next));
    let (basis, _) = f4_with_options(&system, ORDER, options)?;
    Ok(classify_ideal(&basis, ORDER) == IdealClass::Unit)
}

/// The wires that `inputs` force by two rules that need no Gröbner basis, the inputs included, in
/// increasing order. Each rule is a proof over every extension of the field:
///
/// - a polynomial `c·w + g` with `c` a nonzero constant, `w` not in `g` and every variable of `g`
///   forced, forces `w`;
/// - a polynomial whose unforced terms are `c·2^(e_i)·b_i`, with distinct `e_i`, each `b_i` with
///   its own `b_i² − b_i`, and `Σ 2^(e_i)` below the characteristic, forces every `b_i`: the bits
///   are 0 or 1, and that sum of distinct bit patterns cannot wrap.
///
/// A wire left out may still be forced; [`unique_at`] and [`unique_everywhere`] decide that.
///
/// # Errors
/// [`UniquenessError::UnknownWire`] for an input that is not a variable of the expansion.
pub fn forced_wires<const N: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    inputs: &[u32],
) -> Result<Vec<u32>, UniquenessError> {
    let known = propagate(expansion, &known_variables(expansion, inputs)?);
    // The zip leaves the padding out.
    let wires = expansion.variable_to_wire.iter().zip(known);
    let mut forced: Vec<u32> = wires.filter(|(_, k)| *k).map(|(w, _)| *w).collect();
    forced.sort_unstable();
    Ok(forced)
}

fn known_variables<const N: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    inputs: &[u32],
) -> Result<Vec<bool>, UniquenessError> {
    // An entry for every variable of the capacity: a polynomial that reads padding indexes here.
    let mut known = vec![false; N];
    for &input in inputs {
        known[variable_of(expansion, input)?] = true;
    }
    Ok(known)
}

/// [`forced_wires`] on variables: `known` grown to a fixed point.
fn propagate<const N: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    known: &[bool],
) -> Vec<bool> {
    let mut known = known.to_vec();
    let bits: Vec<bool> = (0..known.len())
        .map(|i| {
            expansion
                .polynomials
                .iter()
                .any(|p| is_bit_constraint(p, i))
        })
        .collect();
    let powers = powers_of_two::<F>();
    let mut changed = true;
    while changed {
        changed = false;
        for p in &expansion.polynomials {
            for i in newly_forced(p, &known, &bits, &powers) {
                known[i] = true;
                changed = true;
            }
        }
    }
    known
}

/// Whether `p` is a nonzero multiple of `x_i² − x_i`.
fn is_bit_constraint<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    i: usize,
) -> bool {
    let terms = p.terms();
    let square = terms.get(&Monomial::univariate(i, 2));
    let linear = terms.get(&Monomial::univariate(i, 1));
    terms.len() == 2 && matches!((square, linear), (Some(a), Some(b)) if *a == -*b)
}

/// `2^e` for every `e` below the characteristic's bit length: no larger power fits a sum that
/// cannot wrap.
fn powers_of_two<F: KnownOrder>() -> Vec<F> {
    let limbs = F::characteristic_limbs();
    let top = limbs.last().map_or(0, |l| 64 - l.leading_zeros() as usize);
    let length = 64 * limbs.len().saturating_sub(1) + top;
    std::iter::successors(Some(F::one()), |x| Some(*x + *x))
        .take(length)
        .collect()
}

/// The unforced variables one polynomial forces, by either rule of [`forced_wires`].
fn newly_forced<const N: usize, F: KnownOrder>(
    p: &MultivariatePolynomial<N, F>,
    known: &[bool],
    bits: &[bool],
    powers: &[F],
) -> Vec<usize> {
    // The unforced terms, each of which must be one unforced variable to the first power.
    let mut linear: Vec<(usize, F)> = vec![];
    for (monomial, coefficient) in p.terms().iter() {
        let mut unknown = monomial
            .exponents()
            .iter()
            .enumerate()
            .filter(|(i, e)| **e > 0 && !known[*i]);
        let Some((i, &e)) = unknown.next() else {
            continue;
        };
        if e != 1 || monomial.degree() != 1 || unknown.next().is_some() {
            return vec![];
        }
        linear.push((i, *coefficient));
    }
    match linear[..] {
        [] => vec![],
        [(i, _)] => vec![i],
        _ if linear.iter().all(|(i, _)| bits[*i]) && cannot_wrap(&linear, powers) => {
            linear.iter().map(|(i, _)| *i).collect()
        }
        _ => vec![],
    }
}

/// Whether the coefficients are `c·2^(e_i)` with distinct `e_i` and `Σ 2^(e_i)` below the
/// characteristic.
fn cannot_wrap<F: KnownOrder>(linear: &[(usize, F)], powers: &[F]) -> bool {
    // Whichever coefficient is `c` itself has `e = 0`; try each.
    linear.iter().any(|(_, base)| {
        let inverse = base.inverse();
        let exponents: Option<Vec<usize>> = linear
            .iter()
            .map(|(_, a)| powers.iter().position(|p| *p == *a * inverse))
            .collect();
        let Some(mut exponents) = exponents else {
            return false;
        };
        exponents.sort_unstable();
        exponents.dedup();
        if exponents.len() != linear.len() {
            return false;
        }
        // The sum of distinct powers is the bit mask of its exponents.
        let limbs = F::characteristic_limbs();
        let mut mask = vec![0u64; limbs.len()];
        for e in exponents {
            mask[e / 64] |= 1 << (e % 64);
        }
        mask.iter().rev().cmp(limbs.iter().rev()).is_lt()
    })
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
