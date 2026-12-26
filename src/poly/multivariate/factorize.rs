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
mod powers;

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
fn factor_certified<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    f: &Poly<N, F>,
    budget: &FactorizeBudget,
    rng: &mut R,
    out: &mut Vec<(Poly<N, F>, u32)>,
) -> Result<(), MultivariateFactorizeError> {
    let mut pending = f.clone();
    while !pending.is_constant() {
        let Some(x) = separable_variable(&pending, budget, rng) else {
            break;
        };
        let content = pending.content(x);
        let primitive = pending
            .exact_div(&content)
            .expect("the content divides the polynomial");
        match factor_separable(&primitive, x, budget, rng) {
            Ok(found) => out.extend(found.iter().map(|factor| (lex_monic(factor), 1))),
            // The point that certified it was not drawn again: the general path.
            Err(MultivariateFactorizeError::FieldTooSmall { .. }) => break,
            Err(error) => return Err(error),
        }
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
                pending.gcd(&pending.derivative(x))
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
    let lift = Lift::new(&shifted, x, &univariate);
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
                            if part.is_zero() || part.degree() as u32 != candidate.degree_in(self.x)
                            {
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
    use rand::{prelude::StdRng, Rng, SeedableRng};

    use super::{
        image, FactorizeBudget, FactorizeRoute, Lift, MultivariateFactorization,
        MultivariateFactorizeError,
    };
    use crate::{
        fields::{
            Bn254Fr, Gf13Pow4, Gf256, PrimeFieldElement32, Zp13, Zp18446744069414584321, Zp2,
            Zp32003, Zp7,
        },
        poly::{multivariate::sparse_multivariate_polynomial::SparseMultiPoly, MonomialOrder},
        FiniteField, KnownOrder, Monomial, UnivariatePolynomial,
    };

    type Zp3 = PrimeFieldElement32<3>;
    type Zp5 = PrimeFieldElement32<5>;

    const REFERENCE: &str =
        include_str!("../../../tests/fixtures/poly/2352-multivariate-factor.txt");

    fn rng() -> StdRng {
        StdRng::seed_from_u64(0x2352)
    }

    /// A polynomial from an expression in `x`, `y`, `z` and `w` with integers, `+`, `-`, `*`, `^`
    /// and parentheses, which `SparseMultiPoly::parse` does not take.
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
                let index = b"xyzw".iter().position(|v| *v == name).unwrap();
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

    fn monic<const N: usize, F: FiniteField>(p: &SparseMultiPoly<N, F>) -> SparseMultiPoly<N, F> {
        p.scale(
            &p.leading_coefficient(MonomialOrder::Lexicographic)
                .inverse(),
        )
    }

    fn power<const N: usize, F: FiniteField>(
        p: &SparseMultiPoly<N, F>,
        exponent: u32,
    ) -> SparseMultiPoly<N, F> {
        (0..exponent).fold(SparseMultiPoly::one(), |product, _| &product * p)
    }

    /// What every factorization satisfies whatever the input: it multiplies back, and its factors
    /// are non-constant, normalized and distinct.
    fn assert_contract<const N: usize, F: KnownOrder>(
        f: &SparseMultiPoly<N, F>,
        factorization: &MultivariateFactorization<N, F>,
    ) {
        assert_eq!(
            &factorization.expand(),
            f,
            "the factors of {f} do not multiply back"
        );
        assert_eq!(
            factorization.unit(),
            f.leading_coefficient(MonomialOrder::Lexicographic)
        );
        for (i, (factor, multiplicity)) in factorization.factors().iter().enumerate() {
            assert!(*multiplicity > 0);
            assert!(
                !factor.is_constant(),
                "{f} has the constant factor {factor}"
            );
            assert_eq!(factor, &monic(factor), "{factor} is not normalized");
            for (other, _) in &factorization.factors()[..i] {
                assert_ne!(factor, other, "{f} lists {factor} twice");
            }
        }
    }

    /// Whether two factor lists are the same up to order, after normalizing the expected one.
    fn same_factors<const N: usize, F: FiniteField>(
        found: &[(SparseMultiPoly<N, F>, u32)],
        expected: &[(SparseMultiPoly<N, F>, u32)],
    ) -> bool {
        found.len() == expected.len()
            && expected
                .iter()
                .all(|(factor, multiplicity)| found.contains(&(monic(factor), *multiplicity)))
    }

    /// The factorization of `f` by [`FactorizeRoute::UnivariateImage`], the reference, after
    /// checking that [`FactorizeRoute::BivariateImage`] returns the same factors or refuses for
    /// the same reason. Where only the reference refuses, for want of a point, the other route's
    /// answer is returned.
    fn factorize_by_both_routes<const N: usize, F: KnownOrder>(
        f: &SparseMultiPoly<N, F>,
        budget: &FactorizeBudget,
        rng: &mut StdRng,
    ) -> Result<MultivariateFactorization<N, F>, MultivariateFactorizeError> {
        // The reference divides by every candidate; the other two filter them first.
        let unfiltered = budget
            .with_route(FactorizeRoute::UnivariateImage)
            .with_trial_filter(false)
            .with_sparse_points(false);
        let reference = f.factorize_with_budget(&unfiltered, rng);
        for route in [
            FactorizeRoute::UnivariateImage,
            FactorizeRoute::BivariateImage,
        ] {
            let other = f.factorize_with_budget(&budget.with_route(route), rng);
            match (&reference, &other) {
                (Ok(reference), Ok(other)) => {
                    assert_eq!(reference.unit(), other.unit(), "{f}");
                    assert!(
                        same_factors(other.factors(), reference.factors()),
                        "{f} factored into {:?} by {route:?}, and into {:?}",
                        other.factors(),
                        reference.factors()
                    );
                }
                (Err(reference), Err(other)) => assert_eq!(
                    std::mem::discriminant(reference),
                    std::mem::discriminant(other),
                    "{f}"
                ),
                // Powers lifted as they are need no squarefree image, so the default route
                // answers inside a small field where the reference has no point (#2412). The
                // caller checks that answer.
                (Err(MultivariateFactorizeError::FieldTooSmall { .. }), Ok(_))
                    if route == FactorizeRoute::BivariateImage =>
                {
                    return other;
                }
                _ => panic!("{f}: {route:?} disagrees, {reference:?} against {other:?}"),
            }
        }
        reference
    }

    fn assert_factors<const N: usize, F: KnownOrder>(f: &str, expected: &[(&str, u32)]) {
        let f: SparseMultiPoly<N, F> = parse(f);
        let factorization =
            factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng()).unwrap();
        assert_contract(&f, &factorization);
        let expected: Vec<(SparseMultiPoly<N, F>, u32)> =
            expected.iter().map(|(g, m)| (parse(g), *m)).collect();
        assert!(
            same_factors(factorization.factors(), &expected),
            "{f} factored into {:?}, expected {expected:?}",
            factorization.factors()
        );
    }

    /// Every polynomial in `N` variables of total degree at most `degree`, the zero one included.
    fn all_polynomials<const N: usize, F: KnownOrder>(degree: u32) -> Vec<SparseMultiPoly<N, F>> {
        let mut monomials = vec![[0u32; N]];
        for i in 0..N {
            monomials = monomials
                .iter()
                .flat_map(|exponents| {
                    let used: u32 = exponents.iter().sum();
                    (0..=degree - used).map(move |e| {
                        let mut exponents = *exponents;
                        exponents[i] = e;
                        exponents
                    })
                })
                .collect();
        }
        let order = F::order_u128().unwrap();
        let count = order.pow(monomials.len() as u32);
        (0..count)
            .map(|mut index| {
                let terms: Vec<(Monomial<N>, F)> = monomials
                    .iter()
                    .map(|exponents| {
                        let coefficient = F::element_at(index % order).unwrap();
                        index /= order;
                        (Monomial::new(exponents), coefficient)
                    })
                    .collect();
                SparseMultiPoly::new(&terms)
            })
            .collect()
    }

    /// Irreducibility by trial division by every polynomial of at most half the total degree.
    ///
    /// Independent of the factorization: total degree is additive, so a reducible polynomial has
    /// a factor in `divisors`, which must hold every polynomial up to `divisor_degree`.
    fn is_irreducible_by_trial_division<const N: usize, F: KnownOrder>(
        p: &SparseMultiPoly<N, F>,
        divisors: &[SparseMultiPoly<N, F>],
        divisor_degree: u64,
    ) -> bool {
        assert!(
            p.degree() / 2 <= divisor_degree,
            "{p} is too large to check"
        );
        !p.is_constant()
            && !divisors.iter().any(|divisor| {
                !divisor.is_constant()
                    && divisor.degree() <= p.degree() / 2
                    && p.exact_div(divisor).is_some()
            })
    }

    #[test]
    fn test_a_product_of_two_bivariate_factors() {
        assert_factors::<2, Zp13>("x^2 - y^2", &[("x + y", 1), ("x - y", 1)]);
    }

    #[test]
    fn test_multiplicities_and_the_unit() {
        let f: SparseMultiPoly<2, Zp13> = parse("3*(x^2 + y)*(x*y + 1)^2*(x + y + 3)^3");
        let factorization = f.factorize(&mut rng()).unwrap();
        assert_contract(&f, &factorization);
        assert_eq!(factorization.unit(), Zp13::new(3));
        assert!(same_factors(
            factorization.factors(),
            &[
                (parse("x^2 + y"), 1),
                (parse("x*y + 1"), 2),
                (parse("x + y + 3"), 3)
            ]
        ));
    }

    #[test]
    fn test_a_constant_has_no_factors_and_zero_is_an_error() {
        let five: SparseMultiPoly<2, Zp13> = parse("5");
        let factorization = five.factorize(&mut rng()).unwrap();
        assert!(factorization.factors().is_empty());
        assert_eq!(factorization.unit(), Zp13::new(5));
        assert_eq!(
            SparseMultiPoly::<2, Zp13>::zero().factorize(&mut rng()),
            Err(MultivariateFactorizeError::Zero)
        );
    }

    #[test]
    fn test_an_irreducible_polynomial_is_its_own_factor() {
        assert_factors::<2, Zp13>("x^2 + y^2 + 1", &[("x^2 + y^2 + 1", 1)]);
        assert_factors::<2, Zp13>("x^3 + x*y + y^2 + 2", &[("x^3 + x*y + y^2 + 2", 1)]);
    }

    /// A polynomial in one of the variables factors as the univariate `factorize` says.
    #[test]
    fn test_a_polynomial_in_one_variable_agrees_with_the_univariate_factorization() {
        let u = UnivariatePolynomial::<Zp13>::try_from("x^6 + 3*x^4 + x^3 + 5*x + 7").unwrap();
        let expected: Vec<(SparseMultiPoly<3, Zp13>, u32)> = crate::factorize(&u, &mut rng())
            .iter()
            .map(|(g, m)| (SparseMultiPoly::from_univariate(1, g), *m as u32))
            .collect();
        let f = SparseMultiPoly::<3, Zp13>::from_univariate(1, &u);
        let factorization = f.factorize(&mut rng()).unwrap();
        assert_contract(&f, &factorization);
        assert!(same_factors(factorization.factors(), &expected));
    }

    /// Nonconstant leading coefficients in every variable, in three variables.
    #[test]
    fn test_three_variables_with_nonconstant_leading_coefficients() {
        assert_factors::<3, Zp32003>(
            "((y + 1)*x^2 + z)*(y*x + z^2 + 1)*(z*x + y*z + x*y)",
            &[
                ("(y + 1)*x^2 + z", 1),
                ("y*x + z^2 + 1", 1),
                ("z*x + y*z + x*y", 1),
            ],
        );
        assert_factors::<3, Zp13>(
            "(x*y*z + 1)^2*(x^2 + y^2 + z^2)*(x + y + z)",
            &[("x*y*z + 1", 2), ("x^2 + y^2 + z^2", 1), ("x + y + z", 1)],
        );
    }

    #[test]
    fn test_four_variables() {
        assert_factors::<4, Zp32003>(
            "(x*w + y*z + 1)*(x^2 + y + z + w)*(x + y*w)",
            &[("x*w + y*z + 1", 1), ("x^2 + y + z + w", 1), ("x + y*w", 1)],
        );
    }

    /// A factor free of the main variable and a factor that is a monomial.
    #[test]
    fn test_contents_and_monomial_factors() {
        assert_factors::<2, Zp13>(
            "x^2*y^3*(y + 1)*(x + y)",
            &[("x", 2), ("y", 3), ("y + 1", 1), ("x + y", 1)],
        );
    }

    /// `x^4 - 2*(2*y + 1)*x^2 + 1` is the minimal polynomial of `sqrt(y) + sqrt(y + 1)`, whose
    /// Galois group has no element of order four: it is irreducible and every image splits, so
    /// only the exhausted subset search can say it is irreducible.
    #[test]
    fn test_an_irreducible_polynomial_whose_every_image_splits() {
        assert_factors::<2, Zp13>(
            "x^4 - 2*(2*y + 1)*x^2 + 1",
            &[("x^4 - 2*(2*y + 1)*x^2 + 1", 1)],
        );
        assert_factors::<2, Zp32003>(
            "(x^4 - 2*(2*y + 1)*x^2 + 1)*(x^4 - 2*(2*y + 3)*x^2 + 1)",
            &[
                ("x^4 - 2*(2*y + 1)*x^2 + 1", 1),
                ("x^4 - 2*(2*y + 3)*x^2 + 1", 1),
            ],
        );
    }

    /// The characteristic divides a multiplicity, or every exponent of a variable.
    #[test]
    fn test_pth_powers_and_inseparable_factors() {
        assert_factors::<2, Zp2>("(x + y)^2", &[("x + y", 2)]);
        assert_factors::<2, Zp2>("(x*y + 1)^4*(x + y)", &[("x*y + 1", 4), ("x + y", 1)]);
        assert_factors::<2, Zp3>("(x^2 + y)^3*(x + 1)", &[("x^2 + y", 3), ("x + 1", 1)]);
        // Irreducible, with a zero derivative in x.
        assert_factors::<2, Zp3>("x^3 + y", &[("x^3 + y", 1)]);
        assert_factors::<2, Zp3>(
            "(x^3 + y)*(y^3 + x)*(x^3 + y^3 + 1)",
            &[("x^3 + y", 1), ("y^3 + x", 1), ("x + y + 1", 3)],
        );
        assert_factors::<3, Zp7>(
            "(x*y + z)^7*(x^7 + y*z)^2",
            &[("x*y + z", 7), ("x^7 + y*z", 2)],
        );
    }

    /// Singular 4.4.1's `factorize` on the cases of `tools/reference/2352-multivariate-factor.sing`,
    /// in that file's order.
    #[test]
    fn test_the_fixed_cases_agree_with_singular() {
        assert_factors::<2, Zp7>(
            "(x^2 + y)*(x*y + 1)^2*(x + y + 3)",
            &[("x + y + 3", 1), ("x^2 + y", 1), ("x*y + 1", 2)],
        );
        assert_factors::<2, Zp2>(
            "x^6*y + x^5*y^2 + x^3*y^4 + x^2*y^5 + x^3 + y^3",
            &[
                ("x + y", 1),
                ("x^2 + x*y + y^2", 1),
                ("x^3*y + x^2*y^2 + 1", 1),
            ],
        );
        assert_factors::<2, Zp3>(
            "(x^3 + y)*(y^3 + x)*(x^3 + y^3 + 1)",
            &[("x^3 + y", 1), ("y^3 + x", 1), ("x + y + 1", 3)],
        );
        assert_factors::<3, Zp32003>(
            "((y + 1)*x^2 + z)*(y*x + z^2 + 1)*(z*x + y*z + x*y)",
            &[
                ("x^2*y + x^2 + z", 1),
                ("x*y + x*z + y*z", 1),
                ("x*y + z^2 + 1", 1),
            ],
        );
        assert_factors::<2, Zp13>(
            "x^4 - 2*(2*y + 1)*x^2 + 1",
            &[("3*x^4 + x^2*y - 6*x^2 + 3", 1)],
        );

        // Singular's `a` is the element `2` of `Gf256` and `a + 1` is `3`.
        let element = |token| Gf256::from_str(token).ok().unwrap();
        let repeated = &parse::<2, Gf256>("x^2 + x*y") + &parse("y").scale(&element("3"));
        let linear = &parse::<2, Gf256>("x") + &parse("y").scale(&element("2"));
        let f = &(&power(&repeated, 2) * &parse("x^2 + y")) * &linear;
        let factorization = f.factorize(&mut rng()).unwrap();
        assert_contract(&f, &factorization);
        assert!(same_factors(
            factorization.factors(),
            &[(linear, 1), (parse("x^2 + y"), 1), (repeated, 2)]
        ));
    }

    /// GF(2) has no good point for this polynomial in either variable, and GF(4) has.
    #[test]
    fn test_a_field_with_no_good_point_factors_through_an_extension() {
        assert_factors::<2, Zp2>(
            "(x + y)*(x + y + 1)*(x*y + 1)",
            &[("x + y", 1), ("x + y + 1", 1), ("x*y + 1", 1)],
        );
        // Two factors over GF(4) that are conjugate, beside one that is its own conjugate.
        assert_factors::<2, Zp2>(
            "(x^2 + x*y + y^2)*(x + y)*(x + y + 1)*(x*y + 1)",
            &[
                ("x^2 + x*y + y^2", 1),
                ("x + y", 1),
                ("x + y + 1", 1),
                ("x*y + 1", 1),
            ],
        );
    }

    #[test]
    fn test_without_an_extension_a_field_with_no_good_point_is_a_typed_refusal() {
        let f: SparseMultiPoly<2, Zp2> = parse("(x + y)*(x + y + 1)*(x*y + 1)");
        for degree in [0, 1] {
            let inside = FactorizeBudget::default().with_extension_degree(degree);
            assert_eq!(
                f.factorize_with_budget(&inside, &mut rng()),
                Err(MultivariateFactorizeError::FieldTooSmall {
                    order: Some(2),
                    points_tried: 2,
                    exhaustive: true,
                })
            );
        }
        assert_eq!(
            FactorizeBudget::default()
                .with_extension_degree(u32::MAX)
                .extension_degree(),
            FactorizeBudget::MAX_EXTENSION_DEGREE
        );
        // The same polynomial over an extension of GF(2) has points to spare.
        let f: SparseMultiPoly<2, Gf256> = parse("(x + y)*(x + y + 1)*(x*y + 1)");
        let factorization = f.factorize(&mut rng()).unwrap();
        assert_contract(&f, &factorization);
        assert!(same_factors(
            factorization.factors(),
            &[
                (parse("x + y"), 1),
                (parse("x + y + 1"), 1),
                (parse("x*y + 1"), 1)
            ]
        ));
    }

    #[test]
    fn test_the_route_defaults_to_the_bivariate_image() {
        assert_eq!(
            FactorizeBudget::default().route(),
            FactorizeRoute::BivariateImage
        );
        let reference = FactorizeBudget::default().with_route(FactorizeRoute::UnivariateImage);
        assert_eq!(reference.route(), FactorizeRoute::UnivariateImage);
    }

    /// Irreducible factors whose univariate images split, in three and four variables: the
    /// groups of the bivariate image are the factors.
    #[test]
    fn test_factors_whose_univariate_images_split_through_a_bivariate_image() {
        assert_factors::<3, Zp32003>(
            "(x^4 - 2*(2*(y + z) + 1)*x^2 + 1)*(x^4 - 2*(2*(y + z^2 + 3) + 1)*x^2 + 1)",
            &[
                ("x^4 - 2*(2*(y + z) + 1)*x^2 + 1", 1),
                ("x^4 - 2*(2*(y + z^2 + 3) + 1)*x^2 + 1", 1),
            ],
        );
        assert_factors::<4, Zp32003>(
            "(x^4 - 2*(2*(y + z*w) + 1)*x^2 + 1)*(w*x + y + z)^2",
            &[("x^4 - 2*(2*(y + z*w) + 1)*x^2 + 1", 1), ("w*x + y + z", 2)],
        );
    }

    /// Over GF(3), `z^3 - z` vanishes at every `z`, so the image in `x` and `y` of
    /// `x^2 - y^4 - (z^3 - z)*y` is `(x - y^2)*(x + y^2)` wherever it is taken, while the
    /// polynomial is irreducible: the subset search on the lifted groups is what finds that.
    #[test]
    fn test_a_bivariate_image_with_more_factors_than_the_polynomial() {
        assert_factors::<3, Zp3>("x^2 - y^4 - (z^3 - z)*y", &[("x^2 - y^4 - (z^3 - z)*y", 1)]);
        assert_factors::<3, Zp3>(
            "(x^2 - y^4 - (z^3 - z)*y)*(x^2 + y^4 + z + 1)",
            &[("x^2 - y^4 - (z^3 - z)*y", 1), ("x^2 + y^4 + z + 1", 1)],
        );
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

    /// Repeated factors in the content of the variable whose image is squarefree, and under it.
    #[test]
    fn test_repeated_factors_beside_a_squarefree_image() {
        assert_factors::<3, Zp13>(
            "(x + y)^2*(z^2 + x)*y^3",
            &[("x + y", 2), ("z^2 + x", 1), ("y", 3)],
        );
        assert_factors::<3, Zp3>(
            "(x + y)^3*(z^2 + x*z + y)*(x^3 + y)",
            &[("x + y", 3), ("z^2 + x*z + y", 1), ("x^3 + y", 1)],
        );
    }

    #[test]
    fn test_the_recombination_budget_is_a_typed_refusal() {
        let f: SparseMultiPoly<2, Zp13> = parse("x^4 - 2*(2*y + 1)*x^2 + 1");
        let none = FactorizeBudget::default().with_recombinations(0);
        assert!(matches!(
            f.factorize_with_budget(&none, &mut rng()),
            Err(MultivariateFactorizeError::RecombinationBudgetExceeded { budget: 0, .. })
        ));
        assert!(f
            .factorize_with_budget(&FactorizeBudget::default(), &mut rng())
            .is_ok());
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

    #[test]
    fn test_the_trial_filter_changes_neither_the_factors_nor_the_count() {
        assert!(FactorizeBudget::default().trial_filter());
        let f: SparseMultiPoly<2, Zp32003> =
            parse("(x^4 - 2*(2*y + 1)*x^2 + 1)*(x^4 - 2*(2*y + 3)*x^2 + 1)");
        let smallest = |filter: bool| {
            (0..200u64)
                .find(|&recombinations| {
                    let budget = FactorizeBudget::default()
                        .with_route(FactorizeRoute::UnivariateImage)
                        .with_recombinations(recombinations)
                        .with_trial_filter(filter);
                    // One seed, so both searches lift the same factors in the same order.
                    f.factorize_with_budget(&budget, &mut rng()).is_ok()
                })
                .expect("the search ends inside 200 candidates")
        };
        let (with, without) = (smallest(true), smallest(false));
        assert!(with > 1, "the search tests more than one candidate: {with}");
        assert_eq!(with, without);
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

    #[test]
    fn test_an_evaluation_budget_of_zero_is_a_refusal_that_is_not_exhaustive() {
        let f: SparseMultiPoly<2, Zp13> = parse("(x^2 + y)*(x^2 + y + 1)");
        let none = FactorizeBudget::default().with_evaluation_points(0);
        assert_eq!(
            f.factorize_with_budget(&none, &mut rng()),
            Err(MultivariateFactorizeError::FieldTooSmall {
                order: Some(13),
                points_tried: 0,
                exhaustive: false,
            })
        );
    }

    /// Every polynomial up to a total degree: where a factorization is returned its factors are
    /// irreducible by trial division, and the only refusal is the small field.
    fn assert_exhaustive<const N: usize, F: KnownOrder>(degree: u32) -> (usize, usize) {
        assert_exhaustive_with_budget::<N, F>(degree, &FactorizeBudget::default())
    }

    fn assert_exhaustive_with_budget<const N: usize, F: KnownOrder>(
        degree: u32,
        budget: &FactorizeBudget,
    ) -> (usize, usize) {
        let divisors = all_polynomials::<N, F>(degree / 2);
        let mut rng = rng();
        let (mut factored, mut refused) = (0, 0);
        for f in all_polynomials::<N, F>(degree) {
            if f.is_zero() {
                continue;
            }
            match factorize_by_both_routes(&f, budget, &mut rng) {
                Ok(factorization) => {
                    factored += 1;
                    assert_contract(&f, &factorization);
                    for (factor, _) in factorization.factors() {
                        assert!(
                            is_irreducible_by_trial_division(
                                factor,
                                &divisors,
                                u64::from(degree / 2)
                            ),
                            "{f} has the reducible factor {factor}"
                        );
                    }
                }
                Err(MultivariateFactorizeError::FieldTooSmall { exhaustive, .. }) => {
                    assert!(exhaustive);
                    refused += 1;
                }
                Err(error) => panic!("{f}: {error}"),
            }
        }
        (factored, refused)
    }

    /// The 58 that GF(2) has no point for factor through an extension, into factors that are
    /// irreducible by trial division. Inside the field the default route answers three of them,
    /// by a lift of prime powers, which needs no squarefree image (#2412).
    #[test]
    fn test_every_bivariate_polynomial_of_degree_three_over_gf2() {
        assert_eq!(assert_exhaustive::<2, Zp2>(3), (1023, 0));
        let inside = FactorizeBudget::default().with_extension_degree(1);
        assert_eq!(
            assert_exhaustive_with_budget::<2, Zp2>(3, &inside),
            (968, 55)
        );
    }

    /// Degree four over GF(2), where the divisors of degree two are still few. A minute in a
    /// debug build, so it runs with the optimized tests.
    #[test]
    #[cfg_attr(debug_assertions, ignore = "slow without optimization")]
    fn test_every_bivariate_polynomial_of_degree_four_over_gf2() {
        assert_eq!(assert_exhaustive::<2, Zp2>(4), (32767, 0));
    }

    #[test]
    fn test_every_bivariate_polynomial_of_degree_two_over_gf3() {
        assert_eq!(assert_exhaustive::<2, Zp3>(2), (728, 0));
    }

    #[test]
    fn test_every_trivariate_polynomial_of_degree_two_over_gf2() {
        assert_eq!(assert_exhaustive::<3, Zp2>(2), (1023, 0));
    }

    fn absolutely_irreducible<const N: usize, F: KnownOrder>(f: &str) -> bool {
        parse::<N, F>(f)
            .is_absolutely_irreducible(&mut rng())
            .unwrap()
    }

    #[test]
    fn test_what_is_not_irreducible_is_not_absolutely_irreducible() {
        assert!(!absolutely_irreducible::<2, Zp13>("0"));
        assert!(!absolutely_irreducible::<2, Zp13>("5"));
        assert!(!absolutely_irreducible::<2, Zp13>("x^2 - y^2"));
        assert!(!absolutely_irreducible::<2, Zp13>("(x + y)^2"));
        assert!(!absolutely_irreducible::<2, Zp2>(
            "(x + y)*(x + y + 1)*(x*y + 1)"
        ));
    }

    /// Degrees with no common factor decide it without an extension.
    #[test]
    fn test_coprime_degrees_are_absolutely_irreducible() {
        assert!(absolutely_irreducible::<2, Zp13>("x + y"));
        assert!(absolutely_irreducible::<2, Zp13>("x^3 + x*y + y^2 + 2"));
        assert!(absolutely_irreducible::<3, Zp2>("x*y + z"));
        let inside = FactorizeBudget::default().with_extension_degree(1);
        assert_eq!(
            parse::<2, Zp13>("x^2*y + 1")
                .is_absolutely_irreducible_with_budget(&inside, &mut rng()),
            Ok(true)
        );
    }

    /// Irreducible over the field and a product of conjugates over an extension of it.
    #[test]
    fn test_a_norm_is_not_absolutely_irreducible() {
        // Two is not a square modulo 13, nor a cube modulo 7.
        assert!(!absolutely_irreducible::<2, Zp13>("x^2 - 2*y^2"));
        assert!(!absolutely_irreducible::<2, Zp7>("x^3 - 2*y^3"));
        assert!(!absolutely_irreducible::<3, Zp13>(
            "(x + z)^2 - 2*(y + x*z)^2"
        ));
        assert!(!absolutely_irreducible::<2, Zp2>("x^2 + x*y + y^2"));
        // The norm from GF(8) of x + a*y + a^2, with a^3 = a + 1.
        assert!(!absolutely_irreducible::<2, Zp2>(
            "x^3 + x*y^2 + y^3 + x*y + x + y + 1"
        ));
        // The norm from GF(4) of x^2 + a*y + 1, whose degrees have the common factor 2 twice.
        assert!(!absolutely_irreducible::<2, Zp2>(
            "x^4 + x^2*y + y^2 + y + 1"
        ));
    }

    /// Irreducible over every extension, with degrees that share a prime.
    #[test]
    fn test_a_smooth_curve_is_absolutely_irreducible() {
        assert!(absolutely_irreducible::<2, Zp13>("x^2 + y^2 + 1"));
        assert!(absolutely_irreducible::<2, Zp7>("x^3 + y^3 + 1"));
        assert!(absolutely_irreducible::<2, Zp2>("x^2 + x*y + y^2 + x"));
        assert!(absolutely_irreducible::<2, Zp2>(
            "x^2*y^2 + x*y + x + y + 1"
        ));
        assert!(absolutely_irreducible::<3, Zp13>("x^2 + y^2 + z^2 + 1"));
        assert!(absolutely_irreducible::<2, Zp13>("x^6 + y^6 + x^3*y^2 + 1"));
    }

    #[test]
    fn test_a_prime_above_the_extension_limit_is_a_typed_refusal() {
        // A norm from GF(7^3): every image is irreducible of degree 3, so nothing rules 3 out,
        // and with no extension of degree 3 allowed the question is not answered.
        let norm: SparseMultiPoly<2, Zp7> = parse("x^3 - 2*y^3");
        let below = FactorizeBudget::default().with_extension_degree(2);
        assert_eq!(
            norm.is_absolutely_irreducible_with_budget(&below, &mut rng()),
            Err(MultivariateFactorizeError::ExtensionDegreeExceeded {
                degree: 3,
                limit: 2,
            })
        );
        assert_eq!(FactorizeBudget::MAX_EXTENSION_DEGREE, 32);
    }

    /// The degrees of the factors of the images decide these with no extension at all, which
    /// forbidding every extension shows.
    #[test]
    fn test_image_degrees_answer_without_an_extension() {
        let none = FactorizeBudget::default().with_extension_degree(1);
        let decided = |f: SparseMultiPoly<2, Zp13>| {
            f.is_absolutely_irreducible_with_budget(&none, &mut rng())
        };
        assert_eq!(decided(parse("x^2 + y^2 + 1")), Ok(true));
        // The Fermat curve of degree 17: x^17 + c has one root in GF(13), since 17 is prime to
        // 12, and 17 does not divide 1.
        assert_eq!(decided(parse("x^17 + y^17 + 1")), Ok(true));
        assert_eq!(decided(parse("x^6 + y^6 + x^3*y^2 + 1")), Ok(true));
        assert_eq!(
            parse::<3, Zp13>("x^2 + y^2 + z^2 + 1")
                .is_absolutely_irreducible_with_budget(&none, &mut rng()),
            Ok(true)
        );
    }

    /// An extension past the smaller element capacity: two is not an eleventh power modulo 23,
    /// so `x^11 - 2*y^11` is irreducible over GF(23) and a product of eleven lines over
    /// GF(23^11).
    #[test]
    fn test_a_norm_from_an_extension_of_degree_eleven() {
        type Zp23 = PrimeFieldElement32<23>;
        assert!(!absolutely_irreducible::<2, Zp23>("x^11 - 2*y^11"));
        let below = FactorizeBudget::default().with_extension_degree(10);
        assert_eq!(
            parse::<2, Zp23>("x^11 - 2*y^11")
                .is_absolutely_irreducible_with_budget(&below, &mut rng()),
            Err(MultivariateFactorizeError::ExtensionDegreeExceeded {
                degree: 11,
                limit: 10,
            })
        );
    }

    /// A random polynomial with few terms and small exponents, never zero.
    fn draw<const N: usize, F: KnownOrder>(rng: &mut StdRng, degree: u32) -> SparseMultiPoly<N, F> {
        loop {
            let terms: Vec<(Monomial<N>, F)> = (0..rng.gen_range(2..=4))
                .map(|_| {
                    let mut exponents = [0u32; N];
                    for e in exponents.iter_mut() {
                        *e = rng.gen_range(0..=degree);
                    }
                    (Monomial::new(&exponents), F::random(rng))
                })
                .collect();
            let p = SparseMultiPoly::new(&terms);
            if !p.is_constant() {
                return p;
            }
        }
    }

    /// Random products of two to `most_factors` factors with multiplicities: the factorization of the
    /// product is the merged factorizations of the planted factors, which is unique factorization
    /// and holds only if both are right. Irreducibility is checked by trial division where the
    /// field and the factor are small enough for it.
    fn assert_random_products<const N: usize, F: KnownOrder>(
        cases: usize,
        most_factors: usize,
        degree: u32,
    ) -> usize {
        let mut rng = rng();
        let mut factored = 0;
        for _ in 0..cases {
            let planted: Vec<(SparseMultiPoly<N, F>, u32)> = (0..rng.gen_range(2..=most_factors))
                .map(|_| (draw(&mut rng, degree), rng.gen_range(1..=2)))
                .collect();
            let f = planted
                .iter()
                .fold(SparseMultiPoly::one(), |product, (g, m)| {
                    &product * &power(g, *m)
                });

            let mut merged: Vec<(SparseMultiPoly<N, F>, u32)> = Vec::new();
            let mut refused = false;
            for (g, m) in &planted {
                match g.factorize(&mut rng) {
                    Ok(factorization) => {
                        assert_contract(g, &factorization);
                        for (factor, multiplicity) in factorization.into_factors() {
                            match merged.iter_mut().find(|(known, _)| known == &factor) {
                                Some((_, total)) => *total += multiplicity * m,
                                None => merged.push((factor, multiplicity * m)),
                            }
                        }
                    }
                    Err(MultivariateFactorizeError::FieldTooSmall { .. }) => refused = true,
                    Err(error) => panic!("{g}: {error}"),
                }
            }
            match factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng) {
                Ok(factorization) => {
                    assert_contract(&f, &factorization);
                    if !refused {
                        factored += 1;
                        assert!(
                            same_factors(factorization.factors(), &merged),
                            "{f}: {:?} against {merged:?}",
                            factorization.factors()
                        );
                    }
                }
                Err(MultivariateFactorizeError::FieldTooSmall { .. }) => {}
                Err(error) => panic!("{f}: {error}"),
            }
        }
        factored
    }

    crate::for_each_field!(
        fn random_products_factor_as_their_planted_factors_do<F>() {
            assert!(assert_random_products::<2, F>(4, 3, 2) >= 3);
            assert!(assert_random_products::<3, F>(3, 3, 1) >= 2);
        }
    );

    /// The same over the small fields, where a refusal is expected and is not a failure.
    #[test]
    fn test_random_products_over_small_fields() {
        assert!(assert_random_products::<2, Zp2>(20, 5, 2) >= 10);
        assert!(assert_random_products::<3, Zp2>(20, 5, 1) >= 10);
        assert!(assert_random_products::<2, Zp3>(20, 5, 2) >= 10);
        assert!(assert_random_products::<3, Zp3>(15, 5, 1) >= 8);
        assert!(assert_random_products::<2, Zp5>(15, 5, 2) >= 8);
        assert!(assert_random_products::<3, Zp5>(10, 5, 1) >= 5);
        assert!(assert_random_products::<2, Zp7>(15, 5, 2) >= 8);
        assert!(assert_random_products::<3, Zp7>(10, 5, 1) >= 5);
    }

    /// Over GF(5) the factors of random products are small enough to check by trial division.
    #[test]
    fn test_the_factors_of_random_products_over_gf5_are_irreducible_by_trial_division() {
        let divisors = all_polynomials::<2, Zp5>(2);
        let mut rng = rng();
        let mut checked = 0;
        for _ in 0..12 {
            let f = &(&draw::<2, Zp5>(&mut rng, 2) * &draw(&mut rng, 1)) * &draw(&mut rng, 1);
            let Ok(factorization) = f.factorize(&mut rng) else {
                continue;
            };
            assert_contract(&f, &factorization);
            for (factor, _) in factorization.factors() {
                if factor.degree() <= 5 {
                    checked += 1;
                    assert!(
                        is_irreducible_by_trial_division(factor, &divisors, 2),
                        "{f} has the reducible factor {factor}"
                    );
                }
            }
        }
        assert!(checked >= 12, "only {checked} factors were checked");
    }

    /// What one field's section of the reference was checked on.
    #[derive(Debug, Default, PartialEq, Eq)]
    struct Tally {
        cases: usize,
        agreed: usize,
        refused: usize,
    }

    fn parse_terms<'a, const N: usize, F: FiniteField>(
        tokens: impl Iterator<Item = &'a str>,
    ) -> SparseMultiPoly<N, F> {
        let terms: Vec<(Monomial<N>, F)> = tokens
            .map(|token| {
                let mut parts = token.split(':');
                let coefficient = parts.next().unwrap();
                let coefficient = F::from_str(coefficient)
                    .unwrap_or_else(|_| panic!("bad coefficient {coefficient}"));
                let exponents: Vec<u32> = parts.map(|e| e.parse().unwrap()).collect();
                (Monomial::new(&exponents), coefficient)
            })
            .collect();
        SparseMultiPoly::new(&terms)
    }

    /// Check the `N`-variable cases of the section `field <name>` against the reference.
    fn check_reference<const N: usize, F: KnownOrder>(name: &str, tally: &mut Tally) {
        let mut rng = rng();
        let mut in_section = false;
        let mut in_case = false;
        let mut context = String::new();
        let mut f: Option<SparseMultiPoly<N, F>> = None;
        let mut unit: Option<F> = None;
        let mut expected: Vec<(SparseMultiPoly<N, F>, u32)> = Vec::new();

        for line in REFERENCE.lines().filter(|line| !line.starts_with('#')) {
            let mut tokens = line.split(' ');
            let record = tokens.next().unwrap();
            if record == "field" {
                in_section = tokens.next() == Some(name);
                continue;
            }
            if !in_section {
                continue;
            }
            match record {
                "case" => {
                    let index = tokens.next().unwrap();
                    let variables: usize = tokens.next().unwrap().parse().unwrap();
                    in_case = variables == N;
                    context = format!("{name} case {index} ({})", tokens.next().unwrap());
                    expected.clear();
                }
                _ if !in_case => {}
                "f" => f = Some(parse_terms(tokens)),
                "unit" => unit = Some(F::from_str(tokens.next().unwrap()).ok().unwrap()),
                "factor" => {
                    let multiplicity = tokens.next().unwrap().parse().unwrap();
                    expected.push((parse_terms(tokens), multiplicity));
                }
                "end" => {
                    let f = f.take().unwrap();
                    let reference_unit = expected.iter().fold(unit.take().unwrap(), |u, (g, m)| {
                        u * g
                            .leading_coefficient(MonomialOrder::Lexicographic)
                            .pow(u128::from(*m))
                    });
                    tally.cases += 1;
                    match factorize_by_both_routes(&f, &FactorizeBudget::default(), &mut rng) {
                        Ok(factorization) => {
                            assert_contract(&f, &factorization);
                            assert_eq!(factorization.unit(), reference_unit, "{context}");
                            assert!(
                                same_factors(factorization.factors(), &expected),
                                "{context}: {f} factored into {:?}, the reference has {expected:?}",
                                factorization.factors()
                            );
                            tally.agreed += 1;
                        }
                        Err(MultivariateFactorizeError::FieldTooSmall { .. }) => tally.refused += 1,
                        Err(error) => panic!("{context}: {error}"),
                    }
                }
                other => panic!("unknown record {other}"),
            }
        }
    }

    fn check_field<F: KnownOrder>(name: &str) -> Tally {
        let mut tally = Tally::default();
        check_reference::<2, F>(name, &mut tally);
        check_reference::<3, F>(name, &mut tally);
        tally
    }

    #[test]
    fn test_reference_gf2() {
        let tally = check_field::<Zp2>("gf2");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (55, 55, 0));
    }

    #[test]
    fn test_reference_zp3() {
        let tally = check_field::<Zp3>("zp3");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (55, 55, 0));
    }

    #[test]
    fn test_reference_zp7() {
        let tally = check_field::<Zp7>("zp7");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (47, 47, 0));
    }

    #[test]
    fn test_reference_zp32003() {
        let tally = check_field::<Zp32003>("zp32003");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (24, 24, 0));
    }

    #[test]
    fn test_reference_goldilocks() {
        let tally = check_field::<Zp18446744069414584321>("goldilocks");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (20, 20, 0));
    }

    #[test]
    fn test_reference_bn254_fr() {
        let tally = check_field::<Bn254Fr>("bn254_fr");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (16, 16, 0));
    }

    #[test]
    fn test_reference_gf13pow4() {
        let tally = check_field::<Gf13Pow4>("gf13pow4");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (24, 24, 0));
    }

    #[test]
    fn test_reference_gf256() {
        let tally = check_field::<Gf256>("gf256");
        assert_eq!((tally.cases, tally.agreed, tally.refused), (28, 28, 0));
    }
}
