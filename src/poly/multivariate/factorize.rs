//! Factoring a multivariate polynomial over a finite field into irreducibles.
//!
//! The squarefree decomposition reduces the problem to a squarefree `g`. One variable `x` is made
//! the main one and `g` is split into the part every factor of which has a nonzero derivative in
//! `x`, and the rest, which is factored with another main variable. The first part is separable
//! as a polynomial in `x`, so there are points `a` for the other variables where its leading
//! coefficient does not vanish and `g(x, a)` is squarefree. At such a point the univariate image
//! is factored and its factors are lifted, by Hensel's lemma, to factors over the power series
//! ring in `y - a`, where `y` stands for every variable but `x` at once and the series are graded
//! by total degree. A true factor is the product of a subset of the lifted factors, cut off at
//! the total degree of `g` in `y`, so the subsets are tried in order of size and each candidate is
//! accepted only if it divides exactly.
//!
//! Two variables are the case of one `y`. More variables take the same path: the grading by total
//! degree lifts in all of them together, which is a dense lifting.
//!
//! That is [`FactorizeRoute::UnivariateImage`], the reference. The default,
//! [`FactorizeRoute::BivariateImage`], differs in two places. It takes no squarefree
//! decomposition when an image in some variable keeps its degree and is squarefree, which shows
//! the factors that variable occurs in to be distinct and separable. And with three or more
//! variables it first factors the image in `x` and one other variable, by the same lifting and
//! subset search, and lifts the products of the univariate factors that the bivariate factors
//! group together; that is the `bivariate` module.
//!
//! A small field can have no such point. The polynomial is then factored over an extension of the
//! field, which has more points, and the factors found there are multiplied back into factors
//! over the field; that is the `extension` module.
//!
//! # References
//! * Modern Computer Algebra by von zur Gathen and Gerhard, 15.4–15.6 (Hensel lifting and factor
//!   combination)
//! * Algorithms for Computer Algebra by Geddes, Czapor and Labahn, 6.8 and 8.7

mod bivariate;
mod extension;
mod linear;
mod powers;
mod sparse;

use rand::{CryptoRng, RngCore};

use crate::{
    poly::{
        multivariate::{
            monomial_hash::MonomialMap, sparse_multivariate_polynomial::SparseMultiPoly,
        },
        MonomialOrder,
    },
    FiniteField, KnownOrder, Monomial, Polynomial, UnivariatePolynomial,
};

/// How many good evaluation points are factored before one is chosen.
///
/// The point whose image has the fewest factors is lifted, and the degrees of the images at all
/// of them bound the degrees a true factor can have.
const GOOD_POINTS: usize = 3;

/// The irreducible factors of a multivariate polynomial, from
/// [`MultivariatePolynomial::factorize`](SparseMultiPoly::factorize).
///
/// The polynomial is `unit * ∏ factor^multiplicity`. Each factor is irreducible, is scaled so its
/// leading coefficient under [`MonomialOrder::Lexicographic`] is one, and is listed once. The
/// factors are in no specified order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultivariateFactorization<const N: usize, F: FiniteField> {
    unit: F,
    factors: Vec<(SparseMultiPoly<N, F>, u32)>,
}

impl<const N: usize, F: FiniteField> MultivariateFactorization<N, F> {
    /// The constant the product of the factors is multiplied by: the polynomial's leading
    /// coefficient under [`MonomialOrder::Lexicographic`].
    pub fn unit(&self) -> F {
        self.unit
    }

    /// The irreducible factors with their multiplicities.
    pub fn factors(&self) -> &[(SparseMultiPoly<N, F>, u32)] {
        &self.factors
    }

    /// The irreducible factors with their multiplicities, by value.
    pub fn into_factors(self) -> Vec<(SparseMultiPoly<N, F>, u32)> {
        self.factors
    }

    /// The polynomial that was factored: the unit times every factor raised to its multiplicity.
    pub fn expand(&self) -> SparseMultiPoly<N, F> {
        let mut product = SparseMultiPoly::from(self.unit);
        for (factor, multiplicity) in &self.factors {
            for _ in 0..*multiplicity {
                product = &product * factor;
            }
        }
        product
    }
}

/// The route a factorization takes, for [`FactorizeBudget::with_route`].
///
/// Both routes return the same factors.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FactorizeRoute {
    /// Take the squarefree decomposition, then lift every factor of a univariate image of each
    /// squarefree part in all the other variables together, and search the subsets of the lifted
    /// factors for the true factors. The reference the other route is checked against.
    UnivariateImage,

    /// The default. It differs from [`Self::UnivariateImage`] in two places.
    ///
    /// The squarefree decomposition, which takes multivariate GCDs, is skipped when an image of
    /// the polynomial in some variable keeps its degree and is squarefree: the factors that
    /// variable occurs in are then distinct and of multiplicity one.
    ///
    /// With three or more variables, the image in the main variable and one other is factored
    /// first, which groups the factors of the univariate image, and one product per group is
    /// lifted. The bivariate image of an irreducible polynomial is irreducible at most points,
    /// so the groups are usually the true factors: fewer factors are lifted, and the subset
    /// search over truncated multivariate products happens only where an image has more factors
    /// than the polynomial. The subset search on the bivariate image remains.
    #[default]
    BivariateImage,
}

/// How much work [`MultivariatePolynomial::factorize_with_budget`](SparseMultiPoly::factorize_with_budget)
/// may spend on the two searches whose length depends on the input, and the route it takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactorizeBudget {
    evaluation_points: u64,
    recombinations: u64,
    extension_degree: u32,
    route: FactorizeRoute,
    trial_filter: bool,
    sparse_points: bool,
    linear_recombination: bool,
    sparse_lifting: bool,
}

impl FactorizeBudget {
    /// The default number of evaluation points tried per main variable.
    pub const DEFAULT_EVALUATION_POINTS: u64 = 256;

    /// The default number of candidate factors built and trial-divided per squarefree part.
    pub const DEFAULT_RECOMBINATIONS: u64 = 100_000;

    /// The largest degree of an extension of the coefficient field a factorization can go
    /// through, and the default for [`Self::with_extension_degree`].
    pub const MAX_EXTENSION_DEGREE: u32 = extension::MAX_DEGREE as u32;

    /// The number of evaluation points tried per main variable, over the coefficient field and
    /// then over each extension of it, before [`MultivariateFactorizeError::FieldTooSmall`].
    ///
    /// When the field has no more points than this for the variables being evaluated, every one
    /// of them is tried and the refusal is exact. Otherwise the origin and then random points are
    /// tried.
    pub fn with_evaluation_points(mut self, evaluation_points: u64) -> Self {
        self.evaluation_points = evaluation_points;
        self
    }

    /// The number of candidate factors built and trial-divided for one squarefree part before
    /// [`MultivariateFactorizeError::RecombinationBudgetExceeded`].
    pub fn with_recombinations(mut self, recombinations: u64) -> Self {
        self.recombinations = recombinations;
        self
    }

    /// The largest degree `k` of an extension `GF(q^k)` of the coefficient field `GF(q)` that is
    /// tried when `GF(q)` has no usable evaluation point, and that
    /// [`MultivariatePolynomial::is_absolutely_irreducible`](SparseMultiPoly::is_absolutely_irreducible)
    /// may test over.
    ///
    /// Zero or one keeps the factorization inside the coefficient field. A value above
    /// [`Self::MAX_EXTENSION_DEGREE`] is taken as that.
    pub fn with_extension_degree(mut self, extension_degree: u32) -> Self {
        self.extension_degree = extension_degree.min(Self::MAX_EXTENSION_DEGREE);
        self
    }

    /// The route the factorization takes. [`FactorizeRoute::BivariateImage`] unless set.
    pub fn with_route(mut self, route: FactorizeRoute) -> Self {
        self.route = route;
        self
    }

    /// Whether the subset search tests a candidate at a random point before it divides by it,
    /// which is the default.
    ///
    /// A candidate that divides has an image that divides the image of the polynomial, so a
    /// candidate whose image does not is passed over without the exact division, and without
    /// being made primitive. The factors are the same either way and so is the count
    /// [`Self::with_recombinations`] limits; `false` is the search every candidate of which is
    /// divided, kept as the reference.
    pub fn with_trial_filter(mut self, trial_filter: bool) -> Self {
        self.trial_filter = trial_filter;
        self
    }

    /// Whether the factors of a bivariate image are found by linear algebra where a search over
    /// subsets of its lifted factors does not end quickly, which is the default.
    ///
    /// The search is given as many candidates as there are subsets of one and of two lifted
    /// factors. If it has not ended, the
    /// lifted factors are grouped into the irreducible factors by the kernel of a matrix of
    /// coefficients of their logarithmic derivatives, in time polynomial in their number, and
    /// the grouping is verified by multiplying it back. No candidate of that is counted against
    /// [`Self::with_recombinations`]. Where the kernel does not give a verified grouping, which
    /// a small characteristic can cause, the subsets are searched to the end, as they are with
    /// `false`, the reference. The factors are the same either way. It applies to
    /// [`FactorizeRoute::BivariateImage`] alone, to the bivariate image of a polynomial in three
    /// or more variables and to a polynomial in two.
    pub fn with_linear_recombination(mut self, linear_recombination: bool) -> Self {
        self.linear_recombination = linear_recombination;
        self
    }

    /// Whether a lift is taken at a sparse evaluation point where there is one, which is the
    /// default.
    ///
    /// The polynomial is translated so the point is the origin, and that fills a sparse
    /// polynomial in along every coordinate of the point that is not zero. So after the origin,
    /// points are tried that are nonzero only at the variables the leading and the constant
    /// coefficient in the main variable need, then with one more nonzero coordinate, and so on;
    /// the good point with the fewest is lifted at; and the main variable is the one whose first
    /// good point is the sparsest. The factors are the same either way. `false` is the origin
    /// and then points with every coordinate random, the image with the fewest factors, and the
    /// first main variable with a good point, kept as the reference. A field small enough to
    /// have all its points tried is not affected.
    pub fn with_sparse_points(mut self, sparse_points: bool) -> Self {
        self.sparse_points = sparse_points;
        self
    }

    /// Whether the factors are found by sparse interpolation from bivariate images where the
    /// lift at the sparsest good point would still fill the polynomial in, which is the default.
    ///
    /// The dense lift translates the polynomial to its evaluation point and carries every
    /// monomial up to the total degree in the coordinates that are not zero there. The sparse
    /// route instead adds the other variables one at a time: the factors in the variables so far
    /// give the monomials each coefficient may have, and the coefficients with one more variable
    /// are interpolated from factored bivariate images at powers of a random point (Zippel). The
    /// guess is verified by multiplying the factors back, and where it fails the dense lift runs
    /// as before. The factors are the same either way; `false` is the dense lift alone, kept as
    /// the reference. It applies to [`FactorizeRoute::BivariateImage`] alone, over a field large
    /// enough to sample, to a polynomial in three or more variables.
    pub fn with_sparse_lifting(mut self, sparse_lifting: bool) -> Self {
        self.sparse_lifting = sparse_lifting;
        self
    }

    /// The limit [`Self::with_evaluation_points`] set.
    pub fn evaluation_points(&self) -> u64 {
        self.evaluation_points
    }

    /// The limit [`Self::with_recombinations`] set.
    pub fn recombinations(&self) -> u64 {
        self.recombinations
    }

    /// The limit [`Self::with_extension_degree`] set.
    pub fn extension_degree(&self) -> u32 {
        self.extension_degree
    }

    /// The route [`Self::with_route`] set.
    pub fn route(&self) -> FactorizeRoute {
        self.route
    }

    /// The choice [`Self::with_trial_filter`] set.
    pub fn trial_filter(&self) -> bool {
        self.trial_filter
    }

    /// The choice [`Self::with_sparse_points`] set.
    pub fn sparse_points(&self) -> bool {
        self.sparse_points
    }

    /// The choice [`Self::with_linear_recombination`] set.
    pub fn linear_recombination(&self) -> bool {
        self.linear_recombination
    }

    /// The choice [`Self::with_sparse_lifting`] set.
    pub fn sparse_lifting(&self) -> bool {
        self.sparse_lifting
    }
}

impl Default for FactorizeBudget {
    fn default() -> Self {
        Self {
            evaluation_points: Self::DEFAULT_EVALUATION_POINTS,
            recombinations: Self::DEFAULT_RECOMBINATIONS,
            extension_degree: Self::MAX_EXTENSION_DEGREE,
            route: FactorizeRoute::default(),
            trial_filter: true,
            sparse_points: true,
            linear_recombination: true,
            sparse_lifting: true,
        }
    }
}

/// Why a multivariate factorization was not returned.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MultivariateFactorizeError {
    /// The zero polynomial has no factorization.
    Zero,

    /// No evaluation point was found at which the leading coefficient survives and the
    /// univariate image is squarefree, over the coefficient field or over any extension of it up
    /// to [`FactorizeBudget::with_extension_degree`].
    ///
    /// Such points are the complement of a hypersurface, and a small field can lie entirely
    /// inside it. Over GF(2), `(x + y)*(x + y + 1)*(x*y + 1)` loses its leading coefficient at
    /// zero and has a repeated root at one, in either variable; it factors through GF(4). With
    /// the default budget this is reported only for a polynomial of high degree over a small
    /// field, or when the budget for evaluation points is too small.
    FieldTooSmall {
        /// The order of the field the points were taken from, where it fits in a `u128`:
        /// the coefficient field from a factorization, and the last extension tried from
        /// [`MultivariatePolynomial::is_absolutely_irreducible`](SparseMultiPoly::is_absolutely_irreducible).
        order: Option<u128>,
        /// The number of points tried for the last main variable.
        points_tried: u64,
        /// Whether those were every point the field has for the variables being evaluated. When
        /// they were not, a larger [`FactorizeBudget::with_evaluation_points`] may still succeed.
        exhaustive: bool,
    },

    /// The search for the subsets of lifted factors that multiply to true factors ran past
    /// [`FactorizeBudget::with_recombinations`].
    ///
    /// The search is exponential in the number of univariate factors when the polynomial has far
    /// fewer factors than its univariate images do.
    RecombinationBudgetExceeded {
        /// The number of univariate factors that were lifted.
        univariate_factors: usize,
        /// The budget that was spent.
        budget: u64,
    },

    /// Absolute irreducibility depends on an extension of the coefficient field whose degree is
    /// above [`FactorizeBudget::with_extension_degree`].
    ///
    /// The degree is a prime that divides the total degree of the polynomial and its degree in
    /// every variable.
    ExtensionDegreeExceeded {
        /// The degree of the extension that would decide it.
        degree: u64,
        /// The limit in force.
        limit: u32,
    },

    /// The factors found do not divide back to the input. A defect in this module, reported in
    /// place of a wrong answer.
    VerificationFailed,
}

impl std::fmt::Display for MultivariateFactorizeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Zero => write!(f, "the zero polynomial has no factorization"),
            Self::FieldTooSmall {
                order,
                points_tried,
                exhaustive,
            } => write!(
                f,
                "no evaluation point with a squarefree image of full degree among the \
                 {points_tried} tried ({}) over the field of order {order:?}",
                if *exhaustive {
                    "all there are"
                } else {
                    "not all there are"
                }
            ),
            Self::RecombinationBudgetExceeded {
                univariate_factors,
                budget,
            } => write!(
                f,
                "recombining {univariate_factors} lifted factors needed more than the budget of \
                 {budget} candidates"
            ),
            Self::ExtensionDegreeExceeded { degree, limit } => write!(
                f,
                "absolute irreducibility depends on an extension of degree {degree}, above the \
                 limit of {limit}"
            ),
            Self::VerificationFailed => write!(
                f,
                "the factors found do not divide back to the input; this is a defect"
            ),
        }
    }
}

impl std::error::Error for MultivariateFactorizeError {}

impl<const N: usize, F: KnownOrder> SparseMultiPoly<N, F> {
    /// The irreducible factors of `self` over its coefficient field, with multiplicities.
    ///
    /// [`Self::factorize_with_budget`] with the default [`FactorizeBudget`].
    ///
    /// # Errors
    /// As [`Self::factorize_with_budget`].
    pub fn factorize<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
    ) -> Result<MultivariateFactorization<N, F>, MultivariateFactorizeError> {
        self.factorize_with_budget(&FactorizeBudget::default(), rng)
    }

    /// The irreducible factors of `self` over its coefficient field, with multiplicities, under a
    /// budget for the two input-dependent searches.
    ///
    /// Every characteristic is handled, including the one that divides a multiplicity. A nonzero
    /// constant factors into its unit and no factors. Every factor returned has been divided out
    /// of `self` exactly before the result is returned.
    ///
    /// Where the coefficient field `GF(q)` has no usable evaluation point, the polynomial is
    /// factored over `GF(q^k)` for `k = 2, 3, ...` up to
    /// [`FactorizeBudget::with_extension_degree`], and the factors over `GF(q)` are the products
    /// of the factors over `GF(q^k)` that the Frobenius map `c ↦ c^q` carries to each other.
    ///
    /// The rng drives the univariate factorizations and the choice of evaluation points.
    ///
    /// # Errors
    /// [`MultivariateFactorizeError::Zero`] for the zero polynomial,
    /// [`MultivariateFactorizeError::FieldTooSmall`] when no usable evaluation point was found,
    /// and [`MultivariateFactorizeError::RecombinationBudgetExceeded`] when the subset search ran
    /// past the budget.
    pub fn factorize_with_budget<R: RngCore + CryptoRng>(
        &self,
        budget: &FactorizeBudget,
        rng: &mut R,
    ) -> Result<MultivariateFactorization<N, F>, MultivariateFactorizeError> {
        if self.is_zero() {
            return Err(MultivariateFactorizeError::Zero);
        }
        let unit = self.leading_coefficient(MonomialOrder::Lexicographic);
        let mut factors = Vec::new();
        match budget.route {
            FactorizeRoute::UnivariateImage => factor_decomposed(self, budget, rng, &mut factors)?,
            FactorizeRoute::BivariateImage => factor_certified(self, budget, rng, &mut factors)?,
        }

        // The factors multiply back to the polynomial: a product is cheaper than the exact
        // divisions that would say the same (#2410).
        let factorization = MultivariateFactorization { unit, factors };
        if factorization.expand() != *self {
            return Err(MultivariateFactorizeError::VerificationFailed);
        }
        Ok(factorization)
    }

    /// Whether `self` is irreducible over the algebraic closure of its coefficient field.
    ///
    /// [`Self::is_absolutely_irreducible_with_budget`] with the default [`FactorizeBudget`].
    ///
    /// # Errors
    /// As [`Self::is_absolutely_irreducible_with_budget`].
    pub fn is_absolutely_irreducible<R: RngCore + CryptoRng>(
        &self,
        rng: &mut R,
    ) -> Result<bool, MultivariateFactorizeError> {
        self.is_absolutely_irreducible_with_budget(&FactorizeBudget::default(), rng)
    }

    /// Whether `self` is irreducible over the algebraic closure of its coefficient field, under a
    /// budget.
    ///
    /// Zero, a constant and a polynomial that is reducible over the coefficient field `GF(q)` are
    /// not. A polynomial irreducible over `GF(q)` is the product of `r` polynomials irreducible
    /// over the closure, which the Frobenius map permutes cyclically, so `r` divides the total
    /// degree and the degree in each variable, and the polynomial has `gcd(r, k)` factors over
    /// `GF(q^k)`. It also divides the degree of every irreducible factor over `GF(q)` of a
    /// squarefree univariate image at a point of `GF(q)`, and a few such images are factored
    /// first. When all those degrees have no common prime factor the answer is yes with no
    /// further work. Otherwise the polynomial is factored over `GF(q^k)` for one `k` divisible by
    /// each prime `l` that divides them all, the least multiple of `l` that has a usable
    /// evaluation point, and the answer is yes when every one of those factorizations has a
    /// single factor.
    ///
    /// # Errors
    /// As [`Self::factorize_with_budget`], except that the zero polynomial is `Ok(false)`;
    /// [`MultivariateFactorizeError::ExtensionDegreeExceeded`] when a prime that divides every
    /// one of those degrees is above [`FactorizeBudget::with_extension_degree`]; and
    /// [`MultivariateFactorizeError::FieldTooSmall`], with the order of the last extension tried,
    /// when no multiple of such a prime within that limit has a usable evaluation point.
    pub fn is_absolutely_irreducible_with_budget<R: RngCore + CryptoRng>(
        &self,
        budget: &FactorizeBudget,
        rng: &mut R,
    ) -> Result<bool, MultivariateFactorizeError> {
        if self.is_constant() {
            return Ok(false);
        }
        let factorization = self.factorize_with_budget(budget, rng)?;
        if !matches!(factorization.factors(), [(_, 1)]) {
            return Ok(false);
        }

        let mut common = self.degree();
        for i in 0..N {
            common = gcd(common, u64::from(self.degree_in(i)));
        }
        // An irreducible polynomial is no p-th power, and is coprime to its nonzero derivatives.
        let main_variables: Vec<usize> =
            (0..N).filter(|&i| !self.derivative(i).is_zero()).collect();
        let limit = budget.extension_degree;
        // The degrees of the factors of a few univariate images over GF(q) are multiples of the
        // number of absolutely irreducible factors too, and often leave no prime at all.
        let common =
            extension::conjugate_count_multiple(self, &main_variables, common, budget, rng);
        for prime in prime_factors(common) {
            if prime > u64::from(limit) {
                return Err(MultivariateFactorizeError::ExtensionDegreeExceeded {
                    degree: prime,
                    limit,
                });
            }
            let mut refusal = None;
            let mut factors = None;
            'degrees: for degree in (prime as usize..=limit as usize).step_by(prime as usize) {
                for &x in &main_variables {
                    match extension::factor_separable(self, x, degree, budget, rng) {
                        Ok(found) => {
                            factors = Some(found.over_extension);
                            break 'degrees;
                        }
                        Err(error @ MultivariateFactorizeError::FieldTooSmall { .. }) => {
                            refusal = Some(error);
                        }
                        Err(error) => return Err(error),
                    }
                }
            }
            match factors {
                Some(1) => {}
                Some(_) => return Ok(false),
                None => return Err(refusal.expect("a prime within the limit was tried")),
            }
        }
        Ok(true)
    }
}

/// The greatest common divisor of two integers.
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// The distinct prime factors of `n`, in increasing order, by trial division.
fn prime_factors(mut n: u64) -> Vec<u64> {
    let mut primes = Vec::new();
    let mut divisor = 2;
    while divisor * divisor <= n {
        if n.is_multiple_of(divisor) {
            primes.push(divisor);
            while n.is_multiple_of(divisor) {
                n /= divisor;
            }
        }
        divisor += 1;
    }
    if n > 1 {
        primes.push(n);
    }
    primes
}

type Poly<const N: usize, F> = SparseMultiPoly<N, F>;

/// `p` scaled so its leading coefficient under the lexicographic order is one.
fn lex_monic<const N: usize, F: FiniteField>(p: &Poly<N, F>) -> Poly<N, F> {
    let leading = p.leading_coefficient(MonomialOrder::Lexicographic);
    if leading.is_zero() || leading.is_one() {
        p.clone()
    } else {
        p.scale(&leading.inverse())
    }
}

/// Whether the characteristic is above `degree`, so that no exponent up to it vanishes in `F`.
fn characteristic_exceeds<F: KnownOrder>(degree: u32) -> bool {
    F::characteristic_u128().is_none_or(|characteristic| characteristic > u128::from(degree))
}

/// How many evaluation points per main variable [`separable_variable`] tries: the origin and
/// the sparse points of the first sizes (#2409).
const CERTIFICATE_POINTS: u64 = 12;

/// The irreducible factors of a nonzero `f`, normalized and with their multiplicities, appended
/// to `out`: the squarefree decomposition, and then the factors of each squarefree part.
fn factor_decomposed<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<(Poly<N, F>, u32)>,
) -> Result<(), MultivariateFactorizeError> {
    let decomposition = f
        .squarefree_decomposition()
        .map_err(|_| MultivariateFactorizeError::Zero)?;
    for (squarefree, multiplicity) in &decomposition {
        let mut irreducibles = Vec::new();
        factor_squarefree(squarefree, budget, rng, &mut irreducibles)?;
        out.extend(
            irreducibles
                .iter()
                .map(|factor| (lex_monic(factor), *multiplicity)),
        );
    }
    Ok(())
}

/// As [`factor_decomposed`], without the squarefree decomposition where an image shows it is not
/// needed.
///
/// When an image of `f` in a variable `x` keeps its degree and is squarefree, the factors of `f`
/// that `x` occurs in are distinct, of multiplicity one and separable in `x`. They are the
/// factors of the primitive part of `f` in `x`, and what is left is the content, in fewer
/// variables. A polynomial with a repeated factor in every variable has no such image and is
/// decomposed.
///
/// Where `GF(q)` has no such image the certificate is looked for over an extension, and the
/// certified part is factored over one (#2501): the squarefree decomposition's GCD can cost more
/// than everything else, and does not return on #2501's shape.
fn factor_certified<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<(Poly<N, F>, u32)>,
) -> Result<(), MultivariateFactorizeError> {
    let mut pending = f.clone();
    'certified: while !pending.is_constant() {
        // The variable, and the degree of the extension the certificate's point is in.
        let (x, mut degree) = match separable_variable(&pending, budget, rng) {
            Some(x) => (x, 1),
            None => match extension::separable_variable(&pending, budget, rng) {
                Some(found) => found,
                None => break,
            },
        };
        let content = pending.content(x);
        let primitive = pending
            .exact_div(&content)
            .expect("the content divides the polynomial");
        let found = loop {
            let found = if degree == 1 {
                factor_separable(&primitive, x, budget, rng)
            } else {
                extension::factor_separable(&primitive, x, degree, budget, rng)
                    .map(|found| found.factors)
            };
            match found {
                Ok(found) => break found,
                // No point the lifting could use, though one certified the polynomial. Over an
                // extension the next one is tried; otherwise, and failing those, the general
                // path, as before #2501.
                Err(MultivariateFactorizeError::FieldTooSmall { .. })
                    if 1 < degree && degree < budget.extension_degree as usize =>
                {
                    degree += 1;
                }
                Err(MultivariateFactorizeError::FieldTooSmall { .. }) => break 'certified,
                Err(error) => return Err(error),
            }
        };
        out.extend(found.iter().map(|factor| (lex_monic(factor), 1)));
        pending = content;
    }
    if pending.is_constant() {
        return Ok(());
    }
    let pending = powers::factor_powers(&pending, budget, rng, out);
    if pending.is_constant() {
        return Ok(());
    }
    factor_decomposed(&pending, budget, rng, out)
}

/// A variable `x` with a point at which the image of `f` in `x` keeps its degree and is
/// squarefree, among the first [`CERTIFICATE_POINTS`] points of each variable.
fn separable_variable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Option<usize> {
    let few = FactorizeBudget::default()
        .with_evaluation_points(budget.evaluation_points.min(CERTIFICATE_POINTS))
        .with_sparse_points(budget.sparse_points);
    // The number of nonzero coordinates of the first good point of `x`.
    let mut certificate = |x: usize| {
        let degree = f.degree_in(x) as usize;
        let derivative = f.derivative(x);
        let others: Vec<usize> = (0..N).filter(|&i| i != x && f.degree_in(i) > 0).collect();
        let mut points = Points::<N, F>::new(x, &others, &few).keeping(f);
        while let Some(point) = points.next(rng) {
            let at_point = image(f, x, &point);
            if !at_point.is_zero()
                && at_point.degree() as usize == degree
                && crate::gcd(&at_point, &image(&derivative, x, &point)).is_one()
            {
                return Some(others.iter().filter(|&&i| !point[i].is_zero()).count());
            }
        }
        None
    };
    if !budget.sparse_points {
        return main_variables(f)
            .into_iter()
            .find(|&x| certificate(x).is_some());
    }
    // The variable whose good point is the sparsest: that is the translation its lift pays for.
    main_variables(f)
        .into_iter()
        .filter_map(|x| certificate(x).map(|nonzero| (nonzero, x)))
        .min_by_key(|&(nonzero, _)| nonzero)
        .map(|(_, x)| x)
}

/// Whether an image at a point of an extension of `F` shows `a` and `b`, primitive in
/// `variable`, coprime, for [`SparseMultiPoly::gcd_extending`](super::SparseMultiPoly).
pub(super) fn coprime_over_extension<const N: usize, F: KnownOrder>(
    a: &Poly<N, F>,
    b: &Poly<N, F>,
    variable: usize,
) -> bool {
    extension::coprime_over_extension(a, b, variable)
}

/// The variables `f` has a nonzero derivative in, those with a constant leading coefficient
/// first and then by degree: the order in which a lift in them is cheaper.
fn main_variables<const N: usize, F: FiniteField>(f: &Poly<N, F>) -> Vec<usize> {
    let mut candidates: Vec<(bool, u32, usize)> = (0..N)
        .filter(|&i| !f.derivative(i).is_zero())
        .map(|i| {
            let leading_is_constant = f
                .coefficients_in(i)
                .last()
                .is_some_and(|leading| leading.is_constant());
            (!leading_is_constant, f.degree_in(i), i)
        })
        .collect();
    candidates.sort_unstable();
    candidates.into_iter().map(|(_, _, i)| i).collect()
}

/// The irreducible factors of a squarefree `g`, appended to `out` up to units.
fn factor_squarefree<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<Poly<N, F>>,
) -> Result<(), MultivariateFactorizeError> {
    let mut pending = g.clone();
    while !pending.is_constant() {
        // A squarefree polynomial is no p-th power, so some derivative is nonzero. A later
        // variable is reached only when an earlier one had no evaluation point.
        let candidates = main_variables(&pending);
        assert!(
            !candidates.is_empty(),
            "a squarefree polynomial has a nonzero derivative"
        );

        let mut refusal = None;
        let mut next = None;
        // The main variables that were refused, each with its separable and inseparable parts.
        let mut refused = Vec::new();
        for &x in &candidates {
            let degree = pending.degree_in(x);
            // The factors with a zero derivative in x. Above the characteristic those are the
            // ones free of x, which is the content.
            let inseparable = if characteristic_exceeds::<F>(degree) {
                pending.content(x)
            } else {
                pending.gcd_extending(&pending.derivative(x))
            };
            let separable = pending
                .exact_div(&inseparable)
                .expect("a GCD with the polynomial divides it");
            match factor_separable(&separable, x, budget, rng) {
                Ok(found) => {
                    out.extend(found);
                    next = Some(inseparable);
                    break;
                }
                Err(error @ MultivariateFactorizeError::FieldTooSmall { .. }) => {
                    refusal = Some(error);
                    refused.push((x, separable, inseparable));
                }
                Err(error) => return Err(error),
            }
        }
        if next.is_none() {
            // No main variable has a point in the field: the smallest extension that has one.
            'degrees: for degree in 2..=budget.extension_degree as usize {
                for (x, separable, inseparable) in &refused {
                    match extension::factor_separable(separable, *x, degree, budget, rng) {
                        Ok(found) => {
                            out.extend(found.factors);
                            next = Some(inseparable.clone());
                            break 'degrees;
                        }
                        Err(MultivariateFactorizeError::FieldTooSmall { .. }) => {}
                        Err(error) => return Err(error),
                    }
                }
            }
        }
        match next {
            Some(inseparable) => pending = inseparable,
            None => return Err(refusal.expect("every candidate either factored or refused")),
        }
    }
    Ok(())
}

/// The image of `p` as a polynomial in `x`, with every other variable at its entry of `point`.
/// `point[x]` must be one.
fn image<const N: usize, F: FiniteField>(
    p: &Poly<N, F>,
    x: usize,
    point: &[F; N],
) -> UnivariatePolynomial<F> {
    let mut coefficients = vec![F::zero(); p.degree_in(x) as usize + 1];
    for (monomial, coefficient) in p.terms().iter() {
        coefficients[monomial.exponents()[x] as usize] += *coefficient * monomial.eval(point);
    }
    UnivariatePolynomial::new(&coefficients)
}

/// `p` with `x_i + point[i]` in place of `x_i` for every variable in `others`, or
/// `x_i - point[i]` when `negate` is set.
fn translate<const N: usize, F: FiniteField>(
    p: &Poly<N, F>,
    others: &[usize],
    point: &[F; N],
    negate: bool,
) -> Poly<N, F> {
    if others.iter().all(|&i| point[i].is_zero()) {
        return p.clone();
    }
    let substitutions: [Poly<N, F>; N] = std::array::from_fn(|i| {
        let variable = Poly::from(Monomial::univariate(i, 1));
        if !others.contains(&i) {
            return variable;
        }
        let offset = if negate { point[i].neg() } else { point[i] };
        variable + Poly::from(offset)
    });
    p.compose(&substitutions)
}

/// The degree of a monomial in every variable but `x`.
fn grade<const N: usize>(monomial: &Monomial<N>, x: usize) -> usize {
    (monomial.degree() - u64::from(monomial.exponents()[x])) as usize
}

/// `p` split by [`grade`] into `len` parts, dropping what lies at or above `len`.
fn graded<const N: usize, F: FiniteField>(p: &Poly<N, F>, x: usize, len: usize) -> Vec<Poly<N, F>> {
    let mut parts: Vec<Vec<(Monomial<N>, F)>> = vec![Vec::new(); len];
    for (monomial, coefficient) in p.terms().iter() {
        let grade = grade(monomial, x);
        if grade < len {
            parts[grade].push((*monomial, *coefficient));
        }
    }
    parts.iter().map(|terms| Poly::new(terms)).collect()
}

/// The product of two graded series, cut off at the shorter length.
fn multiply_graded<const N: usize, F: FiniteField>(
    a: &[Poly<N, F>],
    b: &[Poly<N, F>],
) -> Vec<Poly<N, F>> {
    let len = a.len().min(b.len());
    (0..len)
        .map(|j| {
            let mut sum = Poly::zero();
            for i in 0..=j {
                if !a[i].is_zero() && !b[j - i].is_zero() {
                    sum += &a[i] * &b[j - i];
                }
            }
            sum
        })
        .collect()
}

/// The sums of the subsets of `degrees`, as a membership table up to their total.
fn subset_sums(degrees: &[usize]) -> Vec<bool> {
    let total: usize = degrees.iter().sum();
    let mut reachable = vec![false; total + 1];
    reachable[0] = true;
    for &degree in degrees {
        for sum in (degree..=total).rev() {
            if reachable[sum - degree] {
                reachable[sum] = true;
            }
        }
    }
    reachable
}

/// How many sets of each size are tried as the nonzero coordinates of a sparse point before
/// the sets one larger.
const SPARSE_TRIES: usize = 10;

/// The evaluation points tried for the variables in `others`, in order.
struct Points<const N: usize, F: KnownOrder> {
    others: Vec<usize>,
    x: usize,
    /// The number of points when every one of them is tried, and `None` when they are sampled.
    exhaustive: Option<u64>,
    limit: u64,
    tried: u64,
    /// Whether sampled points have few nonzero coordinates first.
    sparse: bool,
    /// The sets of coordinates the sparse points are nonzero at, in the order they are tried:
    /// see [`Self::keeping`].
    supports: Vec<Vec<usize>>,
    _field: std::marker::PhantomData<F>,
}

impl<const N: usize, F: KnownOrder> Points<N, F> {
    fn new(x: usize, others: &[usize], budget: &FactorizeBudget) -> Self {
        let all = F::order_u128()
            .and_then(|order| order.checked_pow(others.len() as u32))
            .and_then(|count| u64::try_from(count).ok())
            .filter(|&count| count <= budget.evaluation_points)
            // A field that cannot name its elements by index is sampled instead.
            .filter(|_| F::order_u128().is_some_and(|order| F::element_at(order - 1).is_some()));
        Self {
            others: others.to_vec(),
            x,
            exhaustive: all,
            limit: all.unwrap_or(budget.evaluation_points),
            tried: 0,
            sparse: budget.sparse_points,
            supports: Vec::new(),
            _field: std::marker::PhantomData,
        }
    }

    /// These points, for a lift of `g`: the sparse ones are nonzero at the variables of one term
    /// of the leading coefficient of `g` in `x`, and of one term of its constant coefficient.
    ///
    /// A point that is zero at a variable of every term of the leading coefficient loses the
    /// degree, and one that also loses the constant coefficient usually has a repeated root at
    /// zero, so no sparser point is worth an evaluation. The terms with the fewest variables are
    /// the ones chosen.
    fn keeping(mut self, g: &Poly<N, F>) -> Self {
        if !self.sparse || self.exhaustive.is_some() {
            return self;
        }
        let coefficients = g.coefficients_in(self.x);
        let (Some(constant), Some(leading)) = (coefficients.first(), coefficients.last()) else {
            return self;
        };
        let mut needed: Vec<usize> = Vec::new();
        for coefficient in [leading, constant] {
            let fewest = coefficient
                .terms()
                .keys()
                .map(|monomial| {
                    let missing: Vec<usize> = self
                        .others
                        .iter()
                        .copied()
                        .filter(|&i| monomial.exponents()[i] > 0 && !needed.contains(&i))
                        .collect();
                    missing
                })
                .min_by_key(Vec::len);
            needed.extend(fewest.unwrap_or_default());
        }
        // Every set of the other coordinates added to the needed ones, smallest first, a few
        // of each size. The origin has been tried when nothing is needed.
        let free: Vec<usize> = self
            .others
            .iter()
            .copied()
            .filter(|i| !needed.contains(i))
            .collect();
        if free.len() < 16 {
            for size in usize::from(needed.is_empty())..free.len() {
                let of_size = (0u32..1 << free.len())
                    .filter(|mask| mask.count_ones() as usize == size)
                    .take(SPARSE_TRIES);
                for mask in of_size {
                    let mut support = needed.clone();
                    support.extend(
                        (0..free.len())
                            .filter(|b| mask >> b & 1 == 1)
                            .map(|b| free[b]),
                    );
                    self.supports.push(support);
                }
            }
        }
        self
    }

    /// The next point, with one at `x` and zero at the variables that do not occur.
    fn next<R: RngCore + CryptoRng>(&mut self, rng: &mut R) -> Option<[F; N]> {
        if self.tried >= self.limit {
            return None;
        }
        let mut point = [F::zero(); N];
        point[self.x] = F::one();
        if self.exhaustive.is_some() {
            let order = F::order_u128().expect("an enumerated field has a u128 order");
            let mut index = u128::from(self.tried);
            for &i in &self.others {
                point[i] = F::element_at(index % order).expect("an index below the order");
                index /= order;
            }
        } else if self.tried > 0 {
            // The origin first, then the sets of nonzero coordinates in order of size, each
            // once, and then every coordinate: the translation to a point fills a sparse
            // polynomial in only along the coordinates that are not zero (#2409).
            let listed = usize::try_from(self.tried - 1)
                .ok()
                .and_then(|index| self.supports.get(index));
            match listed {
                Some(support) if self.sparse => {
                    for &i in support {
                        point[i] = F::random(rng);
                    }
                }
                _ => {
                    for &i in &self.others {
                        point[i] = F::random(rng);
                    }
                }
            }
        }
        self.tried += 1;
        Some(point)
    }

    fn refusal(&self) -> MultivariateFactorizeError {
        MultivariateFactorizeError::FieldTooSmall {
            order: F::order_u128(),
            points_tried: self.tried,
            exhaustive: self.exhaustive.is_some(),
        }
    }
}

/// A random point for the variables in `others`, with one at `x`, at which the subset search
/// tests its candidates.
fn filter_point<const N: usize, F: FiniteField, R: RngCore + CryptoRng>(
    x: usize,
    others: &[usize],
    rng: &mut R,
) -> [F; N] {
    let mut point = [F::zero(); N];
    point[x] = F::one();
    for &i in others {
        point[i] = F::random(rng);
    }
    point
}

/// The irreducible factors, up to units, of a squarefree `g` every factor of which has a nonzero
/// derivative in `x`.
///
/// Such a `g` is primitive and separable as a polynomial in `x`, which is what makes good
/// evaluation points exist over a large enough field.
fn factor_separable<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    g: &Poly<N, F>,
    x: usize,
    budget: &FactorizeBudget,
    rng: &mut R,
) -> Result<Vec<Poly<N, F>>, MultivariateFactorizeError> {
    let degree = g.degree_in(x) as usize;
    let others: Vec<usize> = (0..N).filter(|&i| i != x && g.degree_in(i) > 0).collect();

    if others.is_empty() {
        let mut point = [F::zero(); N];
        point[x] = F::one();
        return Ok(crate::factorize(&image(g, x, &point), rng)
            .iter()
            .map(|(factor, _)| Poly::from_univariate(x, factor))
            .collect());
    }
    // Primitive and of degree one in x.
    if degree == 1 {
        return Ok(vec![g.clone()]);
    }

    let derivative = g.derivative(x);
    let mut points = Points::<N, F>::new(x, &others, budget).keeping(g);
    let mut possible = vec![true; degree + 1];
    let mut best: Option<([F; N], Vec<UnivariatePolynomial<F>>)> = None;
    let mut good = 0;
    while good < GOOD_POINTS {
        let Some(point) = points.next(rng) else {
            break;
        };
        let at_point = image(g, x, &point);
        if at_point.is_zero() || at_point.degree() as usize != degree {
            continue;
        }
        if !crate::gcd(&at_point, &image(&derivative, x, &point)).is_one() {
            continue;
        }
        good += 1;
        let factors: Vec<UnivariatePolynomial<F>> = crate::factorize(&at_point, rng)
            .into_iter()
            .map(|(factor, _)| factor)
            .collect();
        let degrees: Vec<usize> = factors.iter().map(|f| f.degree() as usize).collect();
        for (slot, reachable) in possible.iter_mut().zip(subset_sums(&degrees)) {
            *slot &= reachable;
        }
        // A proper factor has a degree in x strictly between zero and the whole, and that degree
        // is a subset sum at every good point.
        if !possible[1..degree].contains(&true) {
            return Ok(vec![g.clone()]);
        }
        // The point with the fewest nonzero coordinates, and of those the one whose image has
        // the fewest factors: what the lift carries grows with the first far faster than with
        // the second.
        let cost = |point: &[F; N], factors: usize| {
            let nonzero = others.iter().filter(|&&i| !point[i].is_zero()).count();
            (if budget.sparse_points { nonzero } else { 0 }, factors)
        };
        if best
            .as_ref()
            .is_none_or(|(chosen, fewest)| cost(&point, factors.len()) < cost(chosen, fewest.len()))
        {
            best = Some((point, factors));
        }
    }
    let Some((point, mut univariate)) = best else {
        return Err(points.refusal());
    };

    let shifted = translate(g, &others, &point, false);
    // The translation fills the polynomial in along every coordinate of the point that is not
    // zero, and the dense lift carries all of that; where it is large, the sparse route first.
    if budget.sparse_lifting
        && budget.route == FactorizeRoute::BivariateImage
        && sparse::fills_in(g, &shifted)
    {
        if let Some(found) = sparse::factor(g, x, &others, budget, rng) {
            return Ok(found);
        }
    }
    let filter_at = budget.trial_filter.then(|| filter_point(x, &others, rng));
    let filter_at = filter_at.as_ref();
    if budget.route == FactorizeRoute::BivariateImage && others.len() >= 2 {
        univariate =
            bivariate::grouped_images(&shifted, x, &others, &univariate, budget, filter_at)?;
        let degrees: Vec<usize> = univariate.iter().map(|f| f.degree() as usize).collect();
        for (slot, reachable) in possible.iter_mut().zip(subset_sums(&degrees)) {
            *slot &= reachable;
        }
    }
    let mut lift = Lift::new(&shifted, x, &univariate);
    if budget.route == FactorizeRoute::BivariateImage
        && others.len() == 1
        && budget.linear_recombination
    {
        // The polynomial is its own bivariate image. A short search first; where it does not
        // end, the lifted factors are grouped by linear algebra and the groups lifted.
        let short = budget.with_recombinations(linear::short_search(budget, univariate.len()));
        match lift.recombine(&shifted, &possible, &short, filter_at) {
            Ok(found) => {
                return Ok(found
                    .iter()
                    .map(|factor| translate(factor, &others, &point, true))
                    .collect());
            }
            Err(MultivariateFactorizeError::RecombinationBudgetExceeded { .. }) => {
                if let Some(sets) = linear::groups(&shifted, x, others[0], &univariate) {
                    univariate = sets
                        .iter()
                        .map(|set| {
                            set.iter().fold(UnivariatePolynomial::one(), |product, &i| {
                                &product * &univariate[i]
                            })
                        })
                        .collect();
                    lift = Lift::new(&shifted, x, &univariate);
                }
            }
            Err(error) => return Err(error),
        }
    }
    let found = lift.recombine(&shifted, &possible, budget, filter_at)?;
    Ok(found
        .iter()
        .map(|factor| translate(factor, &others, &point, true))
        .collect())
}

/// The factors of the image at the origin, lifted to the total degree of the polynomial in the
/// other variables.
struct Lift<const N: usize, F: FiniteField> {
    x: usize,
    /// The leading coefficient in `x`, by grade.
    leading: Vec<Poly<N, F>>,
    leading_is_constant: bool,
    /// `factors[i][j]` is the grade-`j` part of the `i`-th factor, which is monic in `x`.
    factors: Vec<Vec<Poly<N, F>>>,
    /// The degree in `x` of each factor.
    degrees: Vec<usize>,
}

impl<const N: usize, F: FiniteField> Lift<N, F> {
    /// Lift the monic, pairwise coprime `univariate` factors of `g` at the origin.
    ///
    /// `g`'s leading coefficient in `x` must not vanish at the origin, and the product of
    /// `univariate` must be `g` at the origin divided by that leading coefficient's value there.
    fn new(g: &Poly<N, F>, x: usize, univariate: &[UnivariatePolynomial<F>]) -> Self {
        let len = g
            .terms()
            .keys()
            .map(|monomial| grade(monomial, x))
            .max()
            .unwrap_or(0)
            + 1;
        Self::to_grade(g, x, univariate, len)
    }

    /// [`new`](Self::new) with the lift carried to `len` grades, which may be more than the
    /// polynomial has: the factors are then series, and
    /// [`truncated_product`](Self::truncated_product) is not cut off at the polynomial's grade
    /// until the lift is [`truncated`](Self::truncated).
    fn to_grade(
        g: &Poly<N, F>,
        x: usize,
        univariate: &[UnivariatePolynomial<F>],
        len: usize,
    ) -> Self {
        let leading_coefficient = g
            .coefficients_in(x)
            .pop()
            .expect("a nonzero polynomial has a leading coefficient");
        let leading_is_constant = leading_coefficient.is_constant();
        let leading = graded(&leading_coefficient, x, len);
        let at_origin = leading[0].eval(&[F::zero(); N]);
        assert!(
            !at_origin.is_zero(),
            "the leading coefficient vanishes at the evaluation point"
        );
        let scale = at_origin.inverse();

        // The polynomial made monic in x, as a series: g times the inverse of its leading
        // coefficient.
        let g_graded = graded(g, x, len);
        let target: Vec<Poly<N, F>> = if leading_is_constant {
            g_graded.iter().map(|part| part.scale(&scale)).collect()
        } else {
            let mut inverse = vec![Poly::from(scale)];
            for j in 1..len {
                let mut sum = Poly::zero();
                for a in 1..=j {
                    if !leading[a].is_zero() && !inverse[j - a].is_zero() {
                        sum += &leading[a] * &inverse[j - a];
                    }
                }
                inverse.push(sum.scale(&scale.neg()));
            }
            multiply_graded(&g_graded, &inverse)
        };

        let count = univariate.len();
        let degrees: Vec<usize> = univariate.iter().map(|f| f.degree() as usize).collect();
        // The inverse of the product of the other factors, modulo each factor.
        let inverses: Vec<UnivariatePolynomial<F>> = (0..count)
            .map(|i| {
                let cofactor = univariate
                    .iter()
                    .enumerate()
                    .filter(|&(l, _)| l != i)
                    .fold(UnivariatePolynomial::one(), |product, (_, f)| &product * f);
                let (gcd, inverse, _) = crate::xgcd(&cofactor, &univariate[i]);
                assert!(gcd.is_one(), "the univariate factors are pairwise coprime");
                &inverse % &univariate[i]
            })
            .collect();

        let mut factors: Vec<Vec<Poly<N, F>>> = univariate
            .iter()
            .map(|f| {
                let mut parts = vec![Poly::zero(); len];
                parts[0] = Poly::from_univariate(x, f);
                parts
            })
            .collect();
        // prefix[i][j] is the grade-j part of the product of factors 0..=i.
        let mut prefix: Vec<Vec<Poly<N, F>>> = vec![vec![Poly::zero(); len]; count];
        prefix[0][0] = factors[0][0].clone();
        for i in 1..count {
            prefix[i][0] = &prefix[i - 1][0] * &factors[i][0];
        }

        for j in 1..len {
            // The grade-j part of the product with the unknown grade-j parts at zero.
            let mut middle = vec![Poly::zero(); count];
            let mut tentative = Poly::zero();
            for i in 1..count {
                for b in 1..j {
                    if !prefix[i - 1][j - b].is_zero() && !factors[i][b].is_zero() {
                        middle[i] += &prefix[i - 1][j - b] * &factors[i][b];
                    }
                }
                tentative = &(&tentative * &factors[i][0]) + &middle[i];
            }
            let error = &target[j] - &tentative;

            if !error.is_zero() {
                // By monomial in the other variables, the error is a polynomial in x of degree
                // below the whole, and the correction of factor i is its residue times the
                // inverse of the other factors.
                let mut by_monomial: MonomialMap<N, Vec<F>> = MonomialMap::default();
                for (monomial, coefficient) in error.terms().iter() {
                    let mut exponents = [0u32; N];
                    exponents.copy_from_slice(monomial.exponents());
                    let power = exponents[x] as usize;
                    exponents[x] = 0;
                    let slots = by_monomial.entry(Monomial::new(&exponents)).or_default();
                    if slots.len() <= power {
                        slots.resize(power + 1, F::zero());
                    }
                    slots[power] = *coefficient;
                }
                for i in 0..count {
                    let mut terms: Vec<(Monomial<N>, F)> = Vec::new();
                    for (monomial, coefficients) in by_monomial.iter() {
                        let residue = &(&UnivariatePolynomial::new(coefficients) * &inverses[i])
                            % &univariate[i];
                        for (power, coefficient) in residue.coefficients().iter().enumerate() {
                            if coefficient.is_zero() {
                                continue;
                            }
                            let mut exponents = [0u32; N];
                            exponents.copy_from_slice(monomial.exponents());
                            exponents[x] = power as u32;
                            terms.push((Monomial::new(&exponents), *coefficient));
                        }
                    }
                    factors[i][j] = Poly::new(&terms);
                }
            }

            prefix[0][j] = factors[0][j].clone();
            for i in 1..count {
                let carried = &prefix[i - 1][j] * &factors[i][0];
                let corrected = &prefix[i - 1][0] * &factors[i][j];
                prefix[i][j] = &(&carried + &middle[i]) + &corrected;
            }
            debug_assert!(
                prefix[count - 1][j] == target[j],
                "the lifted product disagrees with the polynomial at grade {j}"
            );
        }

        Self {
            x,
            leading,
            leading_is_constant,
            factors,
            degrees,
        }
    }

    /// This lift cut off at `len` grades.
    fn truncated(mut self, len: usize) -> Self {
        self.leading.truncate(len);
        for factor in &mut self.factors {
            factor.truncate(len);
        }
        self
    }

    /// The leading coefficient times the product of a subset of the lifted factors, cut off at
    /// the polynomial's grade. For a subset that is a true factor `h` this is `h` times the
    /// leading coefficient over that of `h`, so it divides the leading coefficient times `h`.
    fn truncated_product(&self, subset: &[usize]) -> Poly<N, F> {
        let mut product = self.leading.clone();
        for &i in subset {
            product = multiply_graded(&product, &self.factors[i]);
        }
        let mut sum = Poly::zero();
        for part in product {
            sum += part;
        }
        sum
    }

    /// The polynomial a subset multiplies to, if that subset is a true factor: its truncated
    /// product made primitive in `x`.
    fn primitive(&self, product: Poly<N, F>) -> Poly<N, F> {
        if self.leading_is_constant {
            product
        } else {
            product.primitive_part(self.x)
        }
    }

    /// The irreducible factors of `g`, the polynomial that was lifted.
    ///
    /// Subsets are tried in order of size, so a subset that divides has no proper subset that
    /// does and its product is irreducible. Once every size up to half of what is left has been
    /// tried, what is left is irreducible too.
    ///
    /// With a point in `filter_at`, a subset is divided only if the image there of its truncated
    /// product divides the image of what is left: a true factor's does, because the truncated
    /// product divides the leading coefficient times the factor and the leading coefficient's
    /// image is a nonzero constant. A point the leading coefficient vanishes at filters nothing.
    ///
    /// With a filter the search first runs without dividing (#2445): a subset whose image
    /// divides is taken as a factor, what is left is followed through its image alone, and at
    /// the end the factors are multiplied back, which costs far less than dividing each out of
    /// a large polynomial. A product that is not `g` means the filter let a subset through that
    /// does not divide, and the search is run again dividing at every candidate, as it is
    /// without a filter.
    fn recombine(
        &self,
        g: &Poly<N, F>,
        possible: &[bool],
        budget: &FactorizeBudget,
        filter_at: Option<&[F; N]>,
    ) -> Result<Vec<Poly<N, F>>, MultivariateFactorizeError> {
        let filter_at = filter_at.filter(|point| {
            let leading = self
                .leading
                .iter()
                .fold(F::zero(), |sum, part| sum + part.eval(&point[..]));
            !leading.is_zero()
        });
        if filter_at.is_some() {
            if let Ok(Some(found)) = self.search(g, possible, budget, filter_at, false) {
                return Ok(found);
            }
        }
        self.search(g, possible, budget, filter_at, true)
            .map(|found| found.expect("a dividing search has an answer"))
    }

    /// The search of [`recombine`](Self::recombine), with `filter_at` already checked against the
    /// leading coefficient. With `divide`, every candidate is divided out of what is left and the
    /// answer is `Some`. Without it nothing is divided: the answer is `Some` when the factors
    /// taken on their images multiply back to `g`, and `None` when they do not or when an image
    /// could not be followed.
    fn search(
        &self,
        g: &Poly<N, F>,
        possible: &[bool],
        budget: &FactorizeBudget,
        filter_at: Option<&[F; N]>,
        divide: bool,
    ) -> Result<Option<Vec<Poly<N, F>>>, MultivariateFactorizeError> {
        let mut remaining_image = filter_at.map(|point| image(g, self.x, point));
        let count = self.factors.len();
        let mut found = Vec::new();
        let mut remaining = g.clone();
        let mut removed = vec![false; count];
        let mut live = count;
        let mut active: Vec<usize> = (0..count).collect();
        let mut tested = 0u64;

        let mut size = 1;
        while 2 * size <= live {
            let mut positions: Vec<usize> = (0..size).collect();
            'subsets: loop {
                if 2 * size > live {
                    break;
                }
                let subset: Vec<usize> = positions.iter().map(|&p| active[p]).collect();
                let degree: usize = subset.iter().map(|&i| self.degrees[i]).sum();
                if subset.iter().all(|&i| !removed[i]) && possible[degree] {
                    if tested >= budget.recombinations {
                        return Err(MultivariateFactorizeError::RecombinationBudgetExceeded {
                            univariate_factors: count,
                            budget: budget.recombinations,
                        });
                    }
                    tested += 1;
                    let product = self.truncated_product(&subset);
                    let may_divide = match (filter_at, &remaining_image) {
                        (Some(point), Some(whole)) => {
                            let part = image(&product, self.x, point);
                            part.is_zero() || (whole % &part).is_zero()
                        }
                        _ => true,
                    };
                    let candidate = may_divide.then(|| self.primitive(product));
                    let taken = match (candidate, divide) {
                        (None, _) => None,
                        (Some(candidate), true) => {
                            remaining.exact_div(&candidate).map(|quotient| {
                                remaining = quotient;
                                remaining_image =
                                    filter_at.map(|point| image(&remaining, self.x, point));
                                candidate
                            })
                        }
                        (Some(candidate), false) => {
                            // What is left is followed by its image: the image of a true factor
                            // keeps its degree, the leading coefficient being nonzero there.
                            let (Some(point), Some(whole)) = (filter_at, &remaining_image) else {
                                return Ok(None);
                            };
                            let part = image(&candidate, self.x, point);
                            if part.is_zero() || part.degree() != candidate.degree_in(self.x) {
                                return Ok(None);
                            }
                            if !(whole % &part).is_zero() {
                                return Ok(None);
                            }
                            remaining_image = Some(whole / &part);
                            Some(candidate)
                        }
                    };
                    if let Some(candidate) = taken {
                        found.push(candidate);
                        for &i in &subset {
                            removed[i] = true;
                        }
                        live -= size;
                    }
                }

                // The next subset of this size, in lexicographic order of positions.
                let mut slot = size;
                loop {
                    if slot == 0 {
                        break 'subsets;
                    }
                    slot -= 1;
                    if positions[slot] < active.len() - (size - slot) {
                        positions[slot] += 1;
                        for later in slot + 1..size {
                            positions[later] = positions[later - 1] + 1;
                        }
                        break;
                    }
                }
            }
            active.retain(|&i| !removed[i]);
            size += 1;
        }

        if divide {
            if live > 0 {
                found.push(remaining);
            }
            return Ok(Some(found));
        }
        if found.is_empty() {
            // Nothing was taken, so nothing was assumed: `g` is irreducible.
            return Ok(Some(vec![remaining]));
        }
        if live > 0 {
            let rest: Vec<usize> = (0..count).filter(|&i| !removed[i]).collect();
            found.push(self.primitive(self.truncated_product(&rest)));
        }
        // The factors multiply back to `g`, up to the constant the last one is scaled by.
        let product = found
            .iter()
            .skip(1)
            .fold(found[0].clone(), |product, factor| &product * factor);
        if product.is_zero() || product.terms().len() != g.terms().len() {
            return Ok(None);
        }
        let order = crate::poly::MonomialOrder::Lexicographic;
        let scale = g.leading_coefficient(order) * product.leading_coefficient(order).inverse();
        if product.scale(&scale) != *g {
            return Ok(None);
        }
        let last = found.len() - 1;
        found[last] = found[last].scale(&scale);
        Ok(Some(found))
    }
}

#[cfg(test)]
mod tests {
    //! The tests that reach inside the factorization. Those of its public interface, over every
    //! field, are in `tests/multivariate_factorize.rs`, so that the library's own test binary
    //! compiles the factorization at two fields and not at twenty (#2167).

    use rand::{prelude::StdRng, SeedableRng};

    use super::{image, FactorizeBudget, Lift};
    use crate::{
        fields::{Zp13, Zp32003},
        poly::multivariate::sparse_multivariate_polynomial::SparseMultiPoly,
        FiniteField, Monomial,
    };

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2352)
    }

    /// A polynomial from an expression in `x`, `y`, `z`, `w`, `u` and `v` with integers, `+`,
    /// `-`, `*`, `^` and parentheses, which `SparseMultiPoly::parse` does not take.
    pub(super) fn parse<const N: usize, F: FiniteField>(s: &str) -> SparseMultiPoly<N, F> {
        let text: Vec<u8> = s.bytes().filter(|b| !b.is_ascii_whitespace()).collect();
        let mut at = 0;
        let p = sum(&text, &mut at);
        assert_eq!(at, text.len(), "trailing input in {s}");
        p
    }

    fn sum<const N: usize, F: FiniteField>(text: &[u8], at: &mut usize) -> SparseMultiPoly<N, F> {
        let mut total = product(text, at);
        while let Some(sign @ (b'+' | b'-')) = text.get(*at) {
            *at += 1;
            let term = product(text, at);
            total = if *sign == b'+' {
                total + term
            } else {
                total - term
            };
        }
        total
    }

    fn product<const N: usize, F: FiniteField>(
        text: &[u8],
        at: &mut usize,
    ) -> SparseMultiPoly<N, F> {
        let mut total = signed(text, at);
        while text.get(*at) == Some(&b'*') {
            *at += 1;
            total = &total * &signed(text, at);
        }
        total
    }

    fn signed<const N: usize, F: FiniteField>(
        text: &[u8],
        at: &mut usize,
    ) -> SparseMultiPoly<N, F> {
        if text.get(*at) == Some(&b'-') {
            *at += 1;
            return -signed(text, at);
        }
        let base = match text[*at] {
            b'(' => {
                *at += 1;
                let inner = sum(text, at);
                assert_eq!(text[*at], b')');
                *at += 1;
                inner
            }
            digit if digit.is_ascii_digit() => {
                let one = SparseMultiPoly::<N, F>::one();
                (0..integer(text, at)).fold(SparseMultiPoly::zero(), |total, _| total + &one)
            }
            name => {
                *at += 1;
                let index = b"xyzwuv".iter().position(|v| *v == name).unwrap();
                SparseMultiPoly::from(Monomial::univariate(index, 1))
            }
        };
        if text.get(*at) == Some(&b'^') {
            *at += 1;
            return power(&base, integer(text, at));
        }
        base
    }

    fn integer(text: &[u8], at: &mut usize) -> u32 {
        let mut value = 0;
        while let Some(digit) = text.get(*at).filter(|b| b.is_ascii_digit()) {
            value = 10 * value + u32::from(digit - b'0');
            *at += 1;
        }
        value
    }

    fn power<const N: usize, F: FiniteField>(
        p: &SparseMultiPoly<N, F>,
        exponent: u32,
    ) -> SparseMultiPoly<N, F> {
        (0..exponent).fold(SparseMultiPoly::one(), |product, _| &product * p)
    }

    /// An image certifies the factors a variable occurs in, and a repeated factor in every
    /// variable leaves none.
    #[test]
    fn test_a_squarefree_image_names_a_variable_to_factor_in() {
        let budget = FactorizeBudget::default();
        let variable =
            |f: &str| super::separable_variable(&parse::<3, Zp13>(f), &budget, &mut rng());
        // Good in x with y off zero, and in y at the origin, which is the sparser point (#2409).
        assert_eq!(variable("(x^2 + y)*(x + z + 1)"), Some(1));
        assert_eq!(variable("(x + y)^2"), None);
        assert_eq!(variable("(x + y)^2*(x + z)^3"), None);
        // Only z sees no repeated factor.
        assert_eq!(variable("(x + y)^2*(z^2 + x)"), Some(2));
        assert_eq!(variable("5"), None);
        let none = budget.with_evaluation_points(0);
        assert_eq!(
            super::separable_variable(&parse::<3, Zp13>("x + y"), &none, &mut rng()),
            None
        );
    }

    /// The filter passes over a candidate without dividing by it and still counts it, so the
    /// budget refuses the same searches with it and without.
    /// Sparse points for a lift of `g`: the origin, then the variables its leading and constant
    /// coefficients need, then those with one more, each set once, and in the end every
    /// coordinate. Without the choice, the origin and then every coordinate at random.
    #[test]
    fn test_sparse_points_start_from_the_variables_the_coefficients_need() {
        use crate::identities::{One, Zero};

        // In x: the leading coefficient needs y, and the constant one needs nothing.
        let g = parse::<4, Zp32003>("x^2*y + x*z + x*w + 1");
        let others = [1, 2, 3];
        let supports = |budget: &FactorizeBudget| -> Vec<Vec<usize>> {
            let mut rng = rng();
            let mut points = super::Points::<4, Zp32003>::new(0, &others, budget).keeping(&g);
            (0..7)
                .map(|_| {
                    let point = points.next(&mut rng).unwrap();
                    assert!(point[0].is_one());
                    // A random coordinate is zero once in 32003 times.
                    (1..4).filter(|&i| !point[i].is_zero()).collect()
                })
                .collect()
        };
        assert!(FactorizeBudget::default().sparse_points());
        assert_eq!(
            supports(&FactorizeBudget::default()),
            [
                vec![],
                vec![1],
                vec![1, 2],
                vec![1, 3],
                vec![1, 2, 3],
                vec![1, 2, 3],
                vec![1, 2, 3],
            ]
        );
        let dense = supports(&FactorizeBudget::default().with_sparse_points(false));
        assert!(dense[0].is_empty());
        assert!(
            dense[1..].iter().all(|support| support.len() == 3),
            "{dense:?}"
        );

        // The variable with the sparsest good point is the main one: x*y + z + 1 is good at
        // the origin in z, and in x only with y off zero.
        let f = parse::<3, Zp32003>("(x*y + z + 1)*(x*y + z^2 + 2)");
        assert_eq!(
            super::separable_variable(&f, &FactorizeBudget::default(), &mut rng()),
            Some(2)
        );
    }

    /// The search without divisions takes factors on their images and multiplies back (#2445).
    /// Where the product is the polynomial it is the dividing search's answer; where the filter
    /// let through a subset that does not divide it has none, and the dividing search answers.
    #[test]
    fn test_the_search_without_divisions_agrees_or_defers_to_the_dividing_one() {
        let budget = FactorizeBudget::default();
        let origin = [Zp13::new(1), Zp13::new(0)];
        let lifted = |g: &SparseMultiPoly<2, Zp13>| {
            let univariate: Vec<_> = crate::factorize(&image(g, 0, &origin), &mut rng())
                .into_iter()
                .map(|(factor, _)| factor)
                .collect();
            Lift::new(g, 0, &univariate)
        };
        let sorted = |mut factors: Vec<SparseMultiPoly<2, Zp13>>| {
            factors
                .iter_mut()
                .for_each(|factor| *factor = super::lex_monic(factor));
            factors.sort_by_key(|factor| format!("{factor:?}"));
            factors
        };

        // Three true factors, filtered at a point off the one lifted at.
        let g: SparseMultiPoly<2, Zp13> = parse("(x + y + 1)*(x + 2*y + 3)*(x^2 + y + 5)");
        let lift = lifted(&g);
        let possible = vec![true; 5];
        let at = [Zp13::new(1), Zp13::new(4)];
        let without = lift
            .search(&g, &possible, &budget, Some(&at), false)
            .unwrap()
            .expect("the factors multiply back");
        let product = without
            .iter()
            .fold(parse::<2, Zp13>("1"), |product, factor| &product * factor);
        assert_eq!(product, g);
        let dividing = lift
            .search(&g, &possible, &budget, Some(&at), true)
            .unwrap()
            .unwrap();
        assert_eq!(sorted(without), sorted(dividing));

        // x^2 - y - 1 is irreducible and splits at the origin. Filtered at the origin itself,
        // each lifted factor passes: the search without divisions has no answer.
        let g: SparseMultiPoly<2, Zp13> = parse("x^2 - y - 1");
        let lift = lifted(&g);
        let possible = vec![true; 3];
        assert_eq!(
            lift.search(&g, &possible, &budget, Some(&origin), false),
            Ok(None)
        );
        assert_eq!(
            lift.recombine(&g, &possible, &budget, Some(&origin)),
            Ok(vec![g.clone()])
        );
    }

    /// A point the leading coefficient vanishes at says nothing about divisibility, and the
    /// search divides as it does without a filter.
    #[test]
    fn test_a_filter_point_on_the_leading_coefficient_filters_nothing() {
        let g: SparseMultiPoly<2, Zp13> = parse("(y + 1)*x^2 + x + y");
        let origin = [Zp13::new(1), Zp13::new(0)];
        let univariate: Vec<_> = crate::factorize(&image(&g, 0, &origin), &mut rng())
            .into_iter()
            .map(|(factor, _)| factor)
            .collect();
        let lift = Lift::new(&g, 0, &univariate);
        let possible = vec![true; 3];
        let budget = FactorizeBudget::default();
        let on_leading = [Zp13::new(1), Zp13::new(12)];
        let plain = lift.recombine(&g, &possible, &budget, None).unwrap();
        let filtered = lift
            .recombine(&g, &possible, &budget, Some(&on_leading))
            .unwrap();
        assert_eq!(plain, filtered);
    }
}
