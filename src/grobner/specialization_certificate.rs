//! Checkable certificates for the Kudo–Yokoyama one-example criterion (ePrint 2026/3151, #2426).
//!
//! # The criterion
//!
//! Fix a *type* `τ = (n; d_1, …, d_m)`: `n` variables and `m` prescribed positive degrees. Over a
//! prime field `F_p`, with `≺` the graded reverse lexicographic order `x_1 ≻ ⋯ ≻ x_n`, a sequence
//! `F = (f_1, …, f_m)` of forms of those degrees, `I_F = ⟨F⟩`, satisfies the paper's simultaneous
//! criterion when
//!
//! - `H^Fr_τ(F)`: the Hilbert series of `F_p[x]/I_F` is the one Fröberg's conjecture predicts,
//!   `[Π_j (1 − z^{d_j}) / (1 − z)^n]`, the series truncated before its first non-positive
//!   coefficient (eq. 2.3); and
//! - `W(F)`: the initial ideal `in_≺(I_F)` is *weakly reverse lexicographic* (Definition 2.1):
//!   for every minimal generator `t` of `in_≺(I_F)`, every monomial `t′` with `deg t′ = deg t`
//!   and `t′ ≻ t` lies in `in_≺(I_F)`.
//!
//! Corollary 3.7 then gives, for any homogeneous lift of `F` to `Z[x]`, the same Hilbert series
//! over `Q` and the same leading monomials of the reduced Gröbner basis over `Q`, and both
//! Fröberg's and Moreno-Socías' conjectures for the type `τ` over every field of characteristic
//! zero; extending scalars from `F_p` to any infinite field of characteristic `p` and applying
//! Corollary 3.5 gives both conjectures there too (the paper does this for `F̄_31` in
//! Proposition 3.9). The specialization theorem behind it (Theorem 3.1) is a statement about a
//! Noetherian local domain `(B, m)` and its two fibers; the one-example criteria are its
//! instances at `B = O_F` and at `B = Z_(p)`.
//!
//! # What a certificate is
//!
//! A [`Certificate`] holds the type, the system `F`, a claimed reduced grevlex basis `G` of
//! `I_F`, and for every element of `G` its cofactors on `F`. Everything a reader needs to
//! establish `H^Fr_τ(F) ∧ W(F)` is derived from those by [`check`], and nothing in the derivation
//! trusts the engine that produced `G`:
//!
//! 1. **Shape.** Each `f_j` is a nonzero form of degree `d_j`; each `g ∈ G` is a nonzero monic
//!    form.
//! 2. **Reduced.** No leading monomial of `G` divides another, and no monomial of any `g` is
//!    divisible by the leading monomial of another element.
//! 3. **`F ⊆ ⟨G⟩`.** Every `f_j` reduces to zero modulo `G`. Reduction to zero is a membership
//!    proof whether or not `G` is a Gröbner basis.
//! 4. **`G ⊆ I_F`.** Each `g_i = Σ_j u_{ij} f_j` is re-multiplied from the certified cofactors.
//!    With 3, `⟨G⟩ = I_F`. Without the cofactors nothing below would follow: a basis of a
//!    larger ideal with the right Hilbert series also passes 3, 5 and 7.
//! 5. **Hilbert series.** The series of `R/⟨LM(G)⟩` is computed from the leading monomials alone
//!    by the Bigatti recursion ([`HilbertSeries::of_monomial_ideal`]) and compared, coefficient by
//!    coefficient through a degree past both numerators, with `H^Fr_τ`.
//! 6. **Gröbner.** That `G` is a Gröbner basis of `⟨G⟩ = I_F`, so that `in_≺(I_F) = ⟨LM(G)⟩`
//!    and 5 is a statement about `I_F`. Two routes, each sufficient, both reported:
//!    - *S-polynomials* ([`GrobnerRoute::SPolynomials`]): every S-polynomial of a pair of
//!      elements of `G` reduces to zero modulo `G`, pairs with coprime leading monomials skipped
//!      (Buchberger's product criterion). When `R/⟨LM(G)⟩` is zero-dimensional only the pairs
//!      whose lcm has degree at most `D_0`, the first degree with `H_{R/⟨LM(G)⟩}(D_0) = 0`, are
//!      needed: for homogeneous `G` the S-polynomials of lcm degree `≤ D_0` reducing to zero make
//!      `G` a `D_0`-truncated Gröbner basis, so `⟨G⟩_{D_0}` has every monomial of degree `D_0`
//!      as a leading monomial and is therefore all of `R_{D_0}`, which settles every higher
//!      degree.
//!    - *Fröberg's inequality* ([`GrobnerRoute::FrobergInequality`]): `⟨LM(G)⟩ ⊆ in_≺(I_F)`
//!      gives `H_{R/I_F} ≤ H^Fr_τ` coefficientwise after 5, and Fröberg's inequality
//!      `HS_{R/I_F} ≽_lex H^Fr_τ`, which the paper records holds over any field and for any
//!      positive degrees (§2.3), forbids a first difference in either direction. So the two
//!      series are equal, `⟨LM(G)⟩ = in_≺(I_F)`, and `G` is a Gröbner basis. This route trusts a
//!      published theorem and no computation; the S-polynomial route trusts neither.
//! 7. **WRL.** Definition 2.1 on the minimal generators of `⟨LM(G)⟩`, monomial by monomial: in
//!    each degree holding a generator, every monomial above the smallest generator of that
//!    degree is divisible by a generator of degree at most that one. This is the check the
//!    paper's Appendix B performs, re-derived from the definition.
//!
//! A certificate that passes certifies `H^Fr_τ(F) ∧ W(F)` for the stated `τ`, `p` and `F`, and
//! hence the conclusions of Corollaries 3.5 and 3.7 for `τ`. It does not certify anything about
//! the engine, the search that found `F`, or any other type.
//!
//! # Producing one
//!
//! [`produce`] runs a Buchberger computation that carries cofactors through every S-polynomial
//! and reduction, stops at `D_0` when the quotient is zero-dimensional, and interreduces with the
//! cofactors still attached. It is a producer: slow, and allowed to be wrong, because its output
//! is what [`check`] examines. F4 is not used, so a certificate that passes is also an
//! independent check of F4's basis when the two are compared ([`produce`]'s caller does that in
//! `examples/specialization_certificate.rs`).
//!
//! The text form of a certificate (`specialization-certificate-v1`) is defined by
//! [`Certificate::to_json`] and read back by [`Certificate::from_json`].

use std::{
    cmp::Ordering,
    collections::BTreeMap,
    fmt::{Display, Formatter},
};

use rand::{rngs::StdRng, SeedableRng};

use crate::{
    fields::KnownOrder,
    grobner::{
        differential::polynomial_to_string,
        hilbert::{HilbertError, HilbertSeries, SemiregularSeries},
        s_polynomial,
    },
    poly::{DivisionRoute, PreparedDivisors},
    util::Json,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

/// The order every certificate is stated in: graded reverse lexicographic with `x_1 ≻ ⋯ ≻ x_n`.
pub const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The schema tag of the text form.
pub const SCHEMA: &str = "specialization-certificate-v1";

/// The most monomials of one degree the WRL check enumerates before refusing.
///
/// `binomial(n + e − 1, e)` monomials of degree `e` in `n` variables: 11,440 at `n = 8, e = 9`
/// (the paper's largest case), 2.5 million at `n = 12, e = 13`. A refusal is
/// [`CertificateError::WrlBudget`], never a verdict.
pub const DEFAULT_WRL_BUDGET: usize = 50_000_000;

/// A system, its claimed reduced grevlex basis and the cofactors that put the basis in the ideal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate<const N: usize, F: FiniteField> {
    /// A name for the record.
    pub name: String,
    /// Where the system came from, in words: a paper's example, a seeded generator, a file.
    pub source: String,
    /// The prescribed degrees `d_1, …, d_m`; with `N` they are the type `τ`.
    pub degrees: Vec<u64>,
    /// `F = (f_1, …, f_m)`.
    pub system: Vec<MultivariatePolynomial<N, F>>,
    /// The claimed reduced Gröbner basis under [`ORDER`], monic.
    pub basis: Vec<MultivariatePolynomial<N, F>>,
    /// `cofactors[i][j] = u_{ij}` with `basis[i] = Σ_j u_{ij} · system[j]`.
    pub cofactors: Vec<Vec<MultivariatePolynomial<N, F>>>,
}

/// Why a certificate could not be read, produced or checked at all.
///
/// Distinct from a check that *fails*: a failed check is a [`Report`] whose verdict is negative
/// and names the hypothesis, while an error is a certificate the checker could not examine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertificateError {
    /// A Hilbert computation did not finish inside the Hilbert module's budgets.
    Hilbert(HilbertError),
    /// The WRL check would have enumerated more monomials of one degree than allowed.
    WrlBudget {
        /// The degree whose monomials were to be enumerated.
        degree: u64,
        /// How many there are.
        monomials: u64,
        /// The budget.
        limit: usize,
    },
    /// The system has as many degrees as generators or it has nothing to certify.
    Shape(String),
    /// The text form could not be read.
    Text(String),
}

impl From<HilbertError> for CertificateError {
    fn from(error: HilbertError) -> Self {
        Self::Hilbert(error)
    }
}

impl Display for CertificateError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Hilbert(error) => write!(f, "Hilbert series: {error}"),
            Self::WrlBudget {
                degree,
                monomials,
                limit,
            } => write!(
                f,
                "the WRL check needs {monomials} monomials of degree {degree}, over the limit of {limit}"
            ),
            Self::Shape(what) => write!(f, "{what}"),
            Self::Text(what) => write!(f, "certificate text: {what}"),
        }
    }
}

impl std::error::Error for CertificateError {}

/// Fröberg's predicted series for a type, `[Π_j (1 − z^{d_j}) / (1 − z)^n]`.
///
/// The positive truncation of the regular-sequence series, which is what
/// [`SemiregularSeries`] already computes; this names it as the paper does and records whether
/// the truncation happened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrobergSeries {
    /// `values[d]` is the coefficient of `z^d`, zero from the first non-positive coefficient on.
    pub values: Vec<i128>,
    /// The first degree at which the untruncated expansion is non-positive, if it was reached
    /// within `values`: the degree from which the predicted quotient is zero. `None` means the
    /// expansion stayed positive through `values`, which for `m < n` is forever.
    pub vanishes_from: Option<u64>,
}

/// Fröberg's series for `variables` and `degrees`, through degree `up_to`.
///
/// # Errors
/// As [`SemiregularSeries::new`].
pub fn froberg_series(
    variables: usize,
    degrees: &[u64],
    up_to: u64,
) -> Result<FrobergSeries, HilbertError> {
    let series = SemiregularSeries::new(variables, degrees, up_to)?;
    Ok(FrobergSeries {
        values: series.values().to_vec(),
        vanishes_from: series.degree_of_regularity(),
    })
}

/// A monomial that Definition 2.1 requires in the initial ideal and that is not there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrlFailure<const N: usize> {
    /// The degree.
    pub degree: u64,
    /// The smallest minimal generator of that degree.
    pub generator: Monomial<N>,
    /// A monomial of the same degree, above the generator, not in the ideal.
    pub missing: Monomial<N>,
}

/// The weakly-reverse-lexicographic check on a monomial ideal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WrlReport<const N: usize> {
    /// `None` if the ideal is weakly reverse lexicographic, else the first witness found.
    pub failure: Option<WrlFailure<N>>,
    /// The monomials examined, summed over degrees.
    pub monomials_examined: u64,
    /// The minimal generators, by degree.
    pub generators_by_degree: BTreeMap<u64, usize>,
}

impl<const N: usize> WrlReport<N> {
    /// True if the ideal is weakly reverse lexicographic.
    pub fn holds(&self) -> bool {
        self.failure.is_none()
    }
}

/// Definition 2.1 on the monomial ideal `generators` span, under [`ORDER`].
///
/// For each degree `e` holding a minimal generator, every monomial of degree `e` above the
/// smallest generator of that degree must be divisible by a generator of degree at most `e`.
/// Checking the smallest generator covers the others: a monomial above a larger generator is
/// above the smallest one too. The monomials of degree `e` are enumerated, so a degree with more
/// than `budget` of them is refused.
///
/// # Errors
/// [`CertificateError::WrlBudget`].
pub fn weakly_reverse_lexicographic<const N: usize>(
    generators: &[Monomial<N>],
    budget: usize,
) -> Result<WrlReport<N>, CertificateError> {
    let minimal = minimal_generators(generators);
    let mut by_degree: BTreeMap<u64, Vec<Monomial<N>>> = BTreeMap::new();
    for generator in &minimal {
        by_degree
            .entry(generator.degree())
            .or_default()
            .push(*generator);
    }
    let generators_by_degree = by_degree.iter().map(|(d, g)| (*d, g.len())).collect();

    let mut examined = 0u64;
    let mut failure = None;
    'degrees: for (&degree, generators_here) in &by_degree {
        let smallest = generators_here
            .iter()
            .copied()
            .min_by(|a, b| ORDER.cmp(a, b))
            .expect("a degree with a generator");
        let count = monomial_count(N, degree);
        if count > budget as u64 {
            return Err(CertificateError::WrlBudget {
                degree,
                monomials: count,
                limit: budget,
            });
        }
        let dividers: Vec<Monomial<N>> = minimal
            .iter()
            .filter(|g| g.degree() <= degree)
            .copied()
            .collect();
        for candidate in monomials_of_degree::<N>(degree) {
            if ORDER.cmp(&candidate, &smallest) != Ordering::Greater {
                continue;
            }
            examined += 1;
            if !dividers.iter().any(|g| divides(g, &candidate)) {
                failure = Some(WrlFailure {
                    degree,
                    generator: smallest,
                    missing: candidate,
                });
                break 'degrees;
            }
        }
    }
    Ok(WrlReport {
        failure,
        monomials_examined: examined,
        generators_by_degree,
    })
}

/// How [`check`] establishes that the basis is a Gröbner basis (module docs, step 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GrobnerRoute {
    /// Reduce every needed S-polynomial to zero.
    SPolynomials,
    /// Fröberg's inequality against the Hilbert series of the leading monomials.
    FrobergInequality,
    /// Both, each reported.
    Both,
}

/// What the S-polynomial route did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SPolynomialEvidence {
    /// Pairs whose S-polynomial was reduced, all to zero if `failed` is `None`.
    pub pairs_reduced: usize,
    /// Pairs skipped by the product criterion.
    pub pairs_coprime: usize,
    /// Pairs skipped because their lcm degree exceeds the truncation degree.
    pub pairs_above_truncation: usize,
    /// The truncation degree `D_0`, or `None` when every pair was needed.
    pub truncated_at: Option<u64>,
    /// The first pair whose S-polynomial did not reduce to zero.
    pub failed: Option<(usize, usize)>,
}

/// What the Fröberg-inequality route rests on: nothing beyond steps 4 and 5.
///
/// Holds when the cofactors verified and the Hilbert series matched; the inequality itself is a
/// theorem and is not computed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrobergEvidence {
    /// Whether the two facts the argument needs were established.
    pub applies: bool,
}

/// Options for [`check`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckOptions {
    /// Which Gröbner route to run.
    pub route: GrobnerRoute,
    /// The WRL enumeration budget per degree.
    pub wrl_budget: usize,
}

impl Default for CheckOptions {
    fn default() -> Self {
        Self {
            route: GrobnerRoute::Both,
            wrl_budget: DEFAULT_WRL_BUDGET,
        }
    }
}

/// Everything [`check`] established, one field per step of the module docs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report<const N: usize> {
    /// Step 1, `None` if the shapes are right, else what is wrong.
    pub shape: Option<String>,
    /// Step 2, `None` if the basis is reduced, else what is not.
    pub reduced: Option<String>,
    /// Step 3: the generators that did not reduce to zero modulo the basis.
    pub generators_not_reducing: Vec<usize>,
    /// Step 4: the basis elements whose cofactor identity failed.
    pub cofactors_failing: Vec<usize>,
    /// Step 5: the Hilbert function of `R/⟨LM(G)⟩`, through the comparison degree.
    pub hilbert_values: Vec<i128>,
    /// Step 5: Fröberg's series through the same degree.
    pub froberg: FrobergSeries,
    /// Step 5: whether the two agree.
    pub hilbert_matches_froberg: bool,
    /// `dim_F R/⟨LM(G)⟩` when finite.
    pub quotient_dimension: Option<i128>,
    /// Step 6, the S-polynomial route, if run.
    pub s_polynomials: Option<SPolynomialEvidence>,
    /// Step 6, the Fröberg route, if run.
    pub froberg_inequality: Option<FrobergEvidence>,
    /// Step 7.
    pub wrl: WrlReport<N>,
    /// The minimal generators of the initial ideal, the certified `in_≺(I_F)`.
    pub initial_ideal: Vec<Monomial<N>>,
}

impl<const N: usize> Report<N> {
    /// Whether one of the Gröbner routes succeeded.
    pub fn grobner(&self) -> bool {
        self.s_polynomials
            .as_ref()
            .is_some_and(|e| e.failed.is_none())
            || self.froberg_inequality.as_ref().is_some_and(|e| e.applies)
    }

    /// True if every step holds: the certificate establishes `H^Fr_τ(F) ∧ W(F)`.
    pub fn certifies(&self) -> bool {
        self.shape.is_none()
            && self.reduced.is_none()
            && self.generators_not_reducing.is_empty()
            && self.cofactors_failing.is_empty()
            && self.hilbert_matches_froberg
            && self.grobner()
            && self.wrl.holds()
    }

    /// The steps that failed, in words, for a log.
    pub fn failures(&self) -> Vec<String> {
        let mut out = Vec::new();
        if let Some(shape) = &self.shape {
            out.push(format!("shape: {shape}"));
        }
        if let Some(reduced) = &self.reduced {
            out.push(format!("not reduced: {reduced}"));
        }
        if !self.generators_not_reducing.is_empty() {
            out.push(format!(
                "generators not reducing to zero modulo the basis: {:?}",
                self.generators_not_reducing
            ));
        }
        if !self.cofactors_failing.is_empty() {
            out.push(format!(
                "cofactor identities failing: {:?}",
                self.cofactors_failing
            ));
        }
        if !self.hilbert_matches_froberg {
            out.push("the Hilbert series of the initial ideal is not Fröberg's".to_string());
        }
        if !self.grobner() {
            out.push("not shown to be a Gröbner basis".to_string());
        }
        if let Some(failure) = &self.wrl.failure {
            out.push(format!(
                "not weakly reverse lexicographic: in degree {} the generator {} is below the \
                 monomial {}, which is not in the initial ideal",
                failure.degree,
                monomial_text(&failure.generator),
                monomial_text(&failure.missing)
            ));
        }
        out
    }
}

/// Examine a certificate. See the module docs for what each step establishes.
///
/// # Errors
/// [`CertificateError`] when a step could not be carried out; a step that was carried out and
/// failed is in the [`Report`].
pub fn check<const N: usize, F: FiniteField>(
    certificate: &Certificate<N, F>,
    options: &CheckOptions,
) -> Result<Report<N>, CertificateError> {
    let system = &certificate.system;
    let basis = &certificate.basis;

    // Step 1: shape.
    let shape = check_shape(certificate);

    // Step 2: reduced.
    let leads: Vec<Monomial<N>> = basis.iter().map(|g| g.leading_monomial(ORDER)).collect();
    let reduced = check_reduced(basis, &leads);

    // Step 3: generators reduce to zero.
    let prepared = PreparedDivisors::new(basis, ORDER);
    let generators_not_reducing: Vec<usize> = if basis.is_empty() {
        (0..system.len()).collect()
    } else {
        system
            .iter()
            .enumerate()
            .filter(|(_, f)| !prepared.normal_form(f, DivisionRoute::Heap).is_zero())
            .map(|(j, _)| j)
            .collect()
    };

    // Step 4: cofactors.
    let mut cofactors_failing = Vec::new();
    for (i, g) in basis.iter().enumerate() {
        let Some(row) = certificate.cofactors.get(i) else {
            cofactors_failing.push(i);
            continue;
        };
        if row.len() != system.len() {
            cofactors_failing.push(i);
            continue;
        }
        let mut combination = MultivariatePolynomial::<N, F>::zero();
        for (u, f) in row.iter().zip(system) {
            if !u.is_zero() {
                combination += &(u * f);
            }
        }
        if &combination != g {
            cofactors_failing.push(i);
        }
    }

    // Step 5: the Hilbert series of the initial ideal against Fröberg's.
    let initial_ideal = minimal_generators(&leads);
    let hilbert = HilbertSeries::of_monomial_ideal(&initial_ideal)?;
    let degree_sum: u64 = certificate.degrees.iter().sum();
    let compare_through = (hilbert.numerator().len() as u64).max(degree_sum + N as u64 + 1);
    let hilbert_values = hilbert.values(compare_through)?;
    let froberg = froberg_series(N, &certificate.degrees, compare_through)?;
    let hilbert_matches_froberg = hilbert_values == froberg.values;
    let quotient_dimension = hilbert.quotient_dimension(&initial_ideal)?;

    // Step 6: Gröbner.
    let truncation = quotient_dimension.and(first_zero(&hilbert_values));
    let s_polynomials = match options.route {
        GrobnerRoute::SPolynomials | GrobnerRoute::Both => {
            Some(s_polynomial_evidence(basis, &leads, &prepared, truncation))
        }
        GrobnerRoute::FrobergInequality => None,
    };
    let froberg_inequality = match options.route {
        GrobnerRoute::FrobergInequality | GrobnerRoute::Both => Some(FrobergEvidence {
            applies: cofactors_failing.is_empty()
                && generators_not_reducing.is_empty()
                && hilbert_matches_froberg,
        }),
        GrobnerRoute::SPolynomials => None,
    };

    // Step 7: WRL.
    let wrl = weakly_reverse_lexicographic(&initial_ideal, options.wrl_budget)?;

    Ok(Report {
        shape,
        reduced,
        generators_not_reducing,
        cofactors_failing,
        hilbert_values,
        froberg,
        hilbert_matches_froberg,
        quotient_dimension,
        s_polynomials,
        froberg_inequality,
        wrl,
        initial_ideal,
    })
}

/// Step 1.
fn check_shape<const N: usize, F: FiniteField>(certificate: &Certificate<N, F>) -> Option<String> {
    if certificate.degrees.len() != certificate.system.len() {
        return Some(format!(
            "{} degrees for {} generators",
            certificate.degrees.len(),
            certificate.system.len()
        ));
    }
    if certificate.system.is_empty() {
        return Some("an empty system".to_string());
    }
    for (j, (f, &d)) in certificate
        .system
        .iter()
        .zip(&certificate.degrees)
        .enumerate()
    {
        if f.is_zero() {
            return Some(format!("generator {j} is zero"));
        }
        if !is_form_of_degree(f, d) {
            return Some(format!("generator {j} is not a form of degree {d}"));
        }
    }
    if certificate.basis.is_empty() {
        return Some("an empty basis".to_string());
    }
    for (i, g) in certificate.basis.iter().enumerate() {
        if g.is_zero() {
            return Some(format!("basis element {i} is zero"));
        }
        if !is_form_of_degree(g, g.degree()) {
            return Some(format!("basis element {i} is not homogeneous"));
        }
        if !g.leading_coefficient(ORDER).is_one() {
            return Some(format!("basis element {i} is not monic"));
        }
    }
    None
}

/// Step 2.
fn check_reduced<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    leads: &[Monomial<N>],
) -> Option<String> {
    for (i, g) in basis.iter().enumerate() {
        for monomial in g.terms().keys() {
            for (k, lead) in leads.iter().enumerate() {
                if k != i && divides(lead, monomial) {
                    return Some(format!(
                        "the leading monomial of element {k} divides a monomial of element {i}"
                    ));
                }
            }
        }
    }
    None
}

/// Step 6, the S-polynomial route.
fn s_polynomial_evidence<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    leads: &[Monomial<N>],
    prepared: &PreparedDivisors<N, F>,
    truncated_at: Option<u64>,
) -> SPolynomialEvidence {
    let mut evidence = SPolynomialEvidence {
        pairs_reduced: 0,
        pairs_coprime: 0,
        pairs_above_truncation: 0,
        truncated_at,
        failed: None,
    };
    if basis.is_empty() {
        return evidence;
    }
    'pairs: for a in 0..basis.len() {
        for b in (a + 1)..basis.len() {
            if coprime(&leads[a], &leads[b]) {
                evidence.pairs_coprime += 1;
                continue;
            }
            if let Some(limit) = truncated_at {
                if Monomial::lcm(&leads[a], &leads[b]).degree() > limit {
                    evidence.pairs_above_truncation += 1;
                    continue;
                }
            }
            let s = s_polynomial(&basis[a], &basis[b], ORDER);
            evidence.pairs_reduced += 1;
            if !prepared.normal_form(&s, DivisionRoute::Heap).is_zero() {
                evidence.failed = Some((a, b));
                break 'pairs;
            }
        }
    }
    evidence
}

/// The first index holding zero.
fn first_zero(values: &[i128]) -> Option<u64> {
    values.iter().position(|v| *v == 0).map(|d| d as u64)
}

/// Why [`produce`] stopped without a certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProduceError {
    /// The system is not what a certificate is about.
    Shape(String),
    /// A Hilbert computation, used to decide when the basis is complete, failed.
    Hilbert(HilbertError),
    /// The basis grew past `limit` elements.
    TooManyElements {
        /// The bound given.
        limit: usize,
    },
}

impl From<HilbertError> for ProduceError {
    fn from(error: HilbertError) -> Self {
        Self::Hilbert(error)
    }
}

impl Display for ProduceError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape(what) => write!(f, "{what}"),
            Self::Hilbert(error) => write!(f, "Hilbert series: {error}"),
            Self::TooManyElements { limit } => {
                write!(f, "the basis grew past {limit} elements")
            }
        }
    }
}

impl std::error::Error for ProduceError {}

/// Build a certificate for `system` by Buchberger's algorithm with cofactors carried through.
///
/// `degrees` are the prescribed degrees; each `f_j` must be a nonzero form of degree `d_j`.
/// `element_limit` bounds the basis size, a budget rather than a prediction. Pairs are processed
/// in increasing lcm degree; after every degree `d` whose pairs are done the Hilbert function of
/// the leading monomials is read at `d`, and a zero there ends the computation (the truncation
/// argument in the module docs). The result is minimalized (one element per minimal leading
/// monomial, which the given generators need not satisfy), interreduced and monic, with cofactors
/// adjusted through every step.
///
/// # Errors
/// [`ProduceError`].
pub fn produce<const N: usize, F: FiniteField>(
    name: impl Into<String>,
    source: impl Into<String>,
    system: &[MultivariatePolynomial<N, F>],
    degrees: &[u64],
    element_limit: usize,
) -> Result<Certificate<N, F>, ProduceError> {
    if degrees.len() != system.len() {
        return Err(ProduceError::Shape(format!(
            "{} degrees for {} generators",
            degrees.len(),
            system.len()
        )));
    }
    if system.is_empty() {
        return Err(ProduceError::Shape("an empty system".to_string()));
    }
    for (j, (f, &d)) in system.iter().zip(degrees).enumerate() {
        if f.is_zero() || !is_form_of_degree(f, d) {
            return Err(ProduceError::Shape(format!(
                "generator {j} is not a nonzero form of degree {d}"
            )));
        }
    }
    let m = system.len();

    // The generators, monic, each its own cofactor. `polys` and `cofactors` are parallel; the
    // polynomials are kept apart so that the division routine can take them as a slice.
    let mut polys: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    let mut cofactors: Vec<Vec<MultivariatePolynomial<N, F>>> = Vec::new();
    let mut pairs: BTreeMap<u64, Vec<(usize, usize)>> = BTreeMap::new();
    for (j, f) in system.iter().enumerate() {
        let inverse = f.leading_coefficient(ORDER).inverse();
        let mut row = vec![MultivariatePolynomial::zero(); m];
        row[j] = MultivariatePolynomial::new(&[(Monomial::<N>::one(), inverse)]);
        push_element(
            &mut polys,
            &mut cofactors,
            &mut pairs,
            f.scale(&inverse),
            row,
        );
    }

    while let Some(degree) = pairs.keys().next().copied() {
        let batch = pairs.remove(&degree).expect("the first key");
        for (a, b) in batch {
            let (lead_a, lead_b) = (
                polys[a].leading_monomial(ORDER),
                polys[b].leading_monomial(ORDER),
            );
            if coprime(&lead_a, &lead_b) {
                continue;
            }
            let lcm = Monomial::lcm(&lead_a, &lead_b);
            let factor_a = monomial_quotient(&lcm, &lead_a);
            let factor_b = monomial_quotient(&lcm, &lead_b);
            let s = &(&factor_a * &polys[a]) - &(&factor_b * &polys[b]);
            let mut row: Vec<MultivariatePolynomial<N, F>> = (0..m)
                .map(|j| &(&factor_a * &cofactors[a][j]) - &(&factor_b * &cofactors[b][j]))
                .collect();
            let (quotients, remainder) = s.multi_div_rem_with(&polys, ORDER, DivisionRoute::Heap);
            if remainder.is_zero() {
                continue;
            }
            subtract_combination(&mut row, &quotients, &cofactors);
            let inverse = remainder.leading_coefficient(ORDER).inverse();
            for cofactor in &mut row {
                cofactor.scale_assign(&inverse);
            }
            push_element(
                &mut polys,
                &mut cofactors,
                &mut pairs,
                remainder.scale(&inverse),
                row,
            );
            if polys.len() > element_limit {
                return Err(ProduceError::TooManyElements {
                    limit: element_limit,
                });
            }
        }
        // Every pair of lcm degree <= `degree` is done, and so is every pair below the next
        // queued degree. If the leading monomials span every monomial of some degree in that
        // range, the basis is complete.
        let done_through = match pairs.keys().next() {
            Some(&next) => next - 1,
            None => break,
        };
        let leads: Vec<Monomial<N>> = polys.iter().map(|p| p.leading_monomial(ORDER)).collect();
        let series = HilbertSeries::of_monomial_ideal(&leads)?;
        if (degree..=done_through).any(|d| series.function(d).map(|v| v == 0).unwrap_or(false)) {
            break;
        }
    }

    // Minimalize. An element added by the loop has a leading monomial no earlier one divides,
    // but the generators themselves were taken as given, and several may share a leading
    // monomial (every form of a dense family leads on the same monomial). Keep, for each minimal
    // leading monomial, the first element carrying it.
    let leads: Vec<Monomial<N>> = polys.iter().map(|p| p.leading_monomial(ORDER)).collect();
    let mut keep: Vec<usize> = (0..polys.len())
        .filter(|&i| {
            !(0..polys.len())
                .any(|k| k != i && divides(&leads[k], &leads[i]) && (leads[k] != leads[i] || k < i))
        })
        .collect();
    keep.sort_by(|&a, &b| ORDER.cmp(&leads[a], &leads[b]));
    let kept: Vec<MultivariatePolynomial<N, F>> = keep.iter().map(|&i| polys[i].clone()).collect();
    let kept_cofactors: Vec<Vec<MultivariatePolynomial<N, F>>> =
        keep.iter().map(|&i| cofactors[i].clone()).collect();

    // Interreduce. Only the tails move: a tail monomial of a form is never divisible by the
    // form's own leading monomial, so reducing the tail against the kept set never uses the
    // element itself, and the leading monomials are pairwise non-divisible now.
    let mut basis = Vec::with_capacity(kept.len());
    let mut basis_cofactors = Vec::with_capacity(kept.len());
    for (polynomial, row) in kept.iter().zip(&kept_cofactors) {
        let lead_poly: MultivariatePolynomial<N, F> =
            MultivariatePolynomial::from(polynomial.leading_term(ORDER));
        let tail = polynomial - &lead_poly;
        let mut row = row.clone();
        let polynomial = if tail.is_zero() {
            polynomial.clone()
        } else {
            let (quotients, remainder) = tail.multi_div_rem_with(&kept, ORDER, DivisionRoute::Heap);
            subtract_combination(&mut row, &quotients, &kept_cofactors);
            lead_poly + remainder
        };
        basis.push(polynomial);
        basis_cofactors.push(row);
    }

    Ok(Certificate {
        name: name.into(),
        source: source.into(),
        degrees: degrees.to_vec(),
        system: system.to_vec(),
        basis,
        cofactors: basis_cofactors,
    })
}

/// `row -= Σ_k quotients[k] · cofactors[k]`, componentwise.
fn subtract_combination<const N: usize, F: FiniteField>(
    row: &mut [MultivariatePolynomial<N, F>],
    quotients: &[MultivariatePolynomial<N, F>],
    cofactors: &[Vec<MultivariatePolynomial<N, F>>],
) {
    for (k, quotient) in quotients.iter().enumerate() {
        if quotient.is_zero() {
            continue;
        }
        for (slot, cofactor) in row.iter_mut().zip(&cofactors[k]) {
            if !cofactor.is_zero() {
                *slot -= &(quotient * cofactor);
            }
        }
    }
}

/// Append an element and queue its pairs by lcm degree.
fn push_element<const N: usize, F: FiniteField>(
    polys: &mut Vec<MultivariatePolynomial<N, F>>,
    cofactors: &mut Vec<Vec<MultivariatePolynomial<N, F>>>,
    pairs: &mut BTreeMap<u64, Vec<(usize, usize)>>,
    polynomial: MultivariatePolynomial<N, F>,
    row: Vec<MultivariatePolynomial<N, F>>,
) {
    let lead = polynomial.leading_monomial(ORDER);
    let index = polys.len();
    for (other, existing) in polys.iter().enumerate() {
        let lcm = Monomial::lcm(&existing.leading_monomial(ORDER), &lead);
        pairs.entry(lcm.degree()).or_default().push((other, index));
    }
    polys.push(polynomial);
    cofactors.push(row);
}

/// `m` forms of the given degrees in `N` variables with every monomial present and coefficients
/// uniform over `F`, zero included — the distribution the paper's search draws from.
///
/// Draws come from one `StdRng` seeded with `seed`, form by form and within a form over the
/// monomials of its degree in the order [`monomials_of_degree`] yields them. A form that came out
/// zero is redrawn. Distinct from [`homogeneous_mq`](fn@crate::grobner::benchmark_systems::homogeneous_mq),
/// whose coefficients are nonzero and whose draw order is its own; a seed here and a seed there
/// name different systems.
pub fn random_forms<const N: usize, F: FiniteField>(
    degrees: &[u64],
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    degrees
        .iter()
        .map(|&degree| loop {
            let terms: Vec<(Monomial<N>, F)> = monomials_of_degree::<N>(degree)
                .into_iter()
                .map(|monomial| (monomial, F::random(&mut rng)))
                .collect();
            let form = MultivariatePolynomial::new(&terms);
            if !form.is_zero() {
                break form;
            }
        })
        .collect()
}

impl<const N: usize, F: FiniteField + KnownOrder> Certificate<N, F> {
    /// The text form, `specialization-certificate-v1`, with polynomials rendered under
    /// [`ORDER`] by [`polynomial_to_string`] and the variables named as given.
    pub fn to_json(&self, variables: &[&str]) -> Json {
        assert_eq!(variables.len(), N, "one name per variable");
        let render = |p: &MultivariatePolynomial<N, F>| {
            Json::string(polynomial_to_string(p, variables, ORDER))
        };
        let characteristic = F::characteristic_u128().expect("a prime field's characteristic");
        Json::object([
            ("schema", Json::string(SCHEMA)),
            ("name", Json::string(&self.name)),
            ("source", Json::string(&self.source)),
            (
                "paper",
                Json::string("ePrint 2026/3151, Corollaries 3.5 and 3.7"),
            ),
            ("characteristic", Json::int(characteristic as i128)),
            (
                "variables",
                Json::Array(variables.iter().map(|v| Json::string(*v)).collect()),
            ),
            ("order", Json::string("grevlex, x1 > ... > xn")),
            (
                "degrees",
                Json::Array(self.degrees.iter().map(|d| Json::int(*d)).collect()),
            ),
            (
                "system",
                Json::Array(self.system.iter().map(render).collect()),
            ),
            (
                "basis",
                Json::Array(self.basis.iter().map(render).collect()),
            ),
            (
                "cofactors",
                Json::Array(
                    self.cofactors
                        .iter()
                        .map(|row| Json::Array(row.iter().map(render).collect()))
                        .collect(),
                ),
            ),
        ])
    }

    /// Read the text form. The field and variable count are the caller's: a mismatch with the
    /// text's `characteristic` or `variables` is an error.
    ///
    /// # Errors
    /// [`CertificateError::Text`].
    pub fn from_json(json: &Json) -> Result<Self, CertificateError> {
        let text = |what: &str| CertificateError::Text(what.to_string());
        if json.get("schema").and_then(Json::as_str) != Some(SCHEMA) {
            return Err(text("not a specialization-certificate-v1"));
        }
        let characteristic = json
            .get("characteristic")
            .and_then(Json::as_int)
            .ok_or_else(|| text("no characteristic"))?;
        if Some(characteristic as u128) != F::characteristic_u128() {
            return Err(CertificateError::Text(format!(
                "characteristic {characteristic} is not the field's"
            )));
        }
        let names: Vec<&str> = json
            .get("variables")
            .ok_or_else(|| text("no variables"))?
            .items()
            .iter()
            .map(|v| v.as_str().ok_or_else(|| text("a variable is not a string")))
            .collect::<Result<_, _>>()?;
        let names: [&str; N] = names.as_slice().try_into().map_err(|_| {
            CertificateError::Text(format!("{} variables for N = {N}", names.len()))
        })?;
        let parse = |item: &Json| -> Result<MultivariatePolynomial<N, F>, CertificateError> {
            let s = item
                .as_str()
                .ok_or_else(|| text("a polynomial is not a string"))?;
            MultivariatePolynomial::parse(s, names)
                .map_err(|e| CertificateError::Text(format!("unparsable polynomial: {e}")))
        };
        let polynomials = |key: &str| -> Result<Vec<_>, CertificateError> {
            json.get(key)
                .ok_or_else(|| text(&format!("no {key}")))?
                .items()
                .iter()
                .map(parse)
                .collect()
        };
        let degrees = json
            .get("degrees")
            .ok_or_else(|| text("no degrees"))?
            .items()
            .iter()
            .map(|d| {
                d.as_int()
                    .filter(|d| *d > 0)
                    .map(|d| d as u64)
                    .ok_or_else(|| text("a degree is not a positive integer"))
            })
            .collect::<Result<Vec<u64>, _>>()?;
        let cofactors = json
            .get("cofactors")
            .ok_or_else(|| text("no cofactors"))?
            .items()
            .iter()
            .map(|row| row.items().iter().map(parse).collect::<Result<Vec<_>, _>>())
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            name: json
                .get("name")
                .and_then(Json::as_str)
                .unwrap_or_default()
                .to_string(),
            source: json
                .get("source")
                .and_then(Json::as_str)
                .unwrap_or_default()
                .to_string(),
            degrees,
            system: polynomials("system")?,
            basis: polynomials("basis")?,
            cofactors,
        })
    }
}

/// The report as a record, with monomials rendered under the given names.
pub fn report_json<const N: usize>(report: &Report<N>, variables: &[&str]) -> Json {
    let monomial = |m: &Monomial<N>| {
        let mut text = String::new();
        for (i, &e) in m.exponents().iter().enumerate() {
            if e == 0 {
                continue;
            }
            if !text.is_empty() {
                text.push('*');
            }
            text.push_str(variables[i]);
            if e > 1 {
                text.push_str(&format!("^{e}"));
            }
        }
        if text.is_empty() {
            text.push('1');
        }
        Json::string(text)
    };
    let ints = |v: &[i128]| Json::Array(v.iter().map(|x| Json::int(*x)).collect());
    let mut by_degree: BTreeMap<u64, Vec<Json>> = BTreeMap::new();
    for generator in &report.initial_ideal {
        by_degree
            .entry(generator.degree())
            .or_default()
            .push(monomial(generator));
    }
    Json::object([
        (
            "schema",
            Json::string("specialization-certificate-report-v1"),
        ),
        ("certifies", Json::Bool(report.certifies())),
        (
            "failures",
            Json::Array(
                report
                    .failures()
                    .iter()
                    .map(|f| Json::string(f.as_str()))
                    .collect(),
            ),
        ),
        ("hilbert_function", ints(&report.hilbert_values)),
        ("froberg_series", ints(&report.froberg.values)),
        (
            "froberg_vanishes_from",
            report.froberg.vanishes_from.map_or(Json::Null, Json::int),
        ),
        (
            "hilbert_matches_froberg",
            Json::Bool(report.hilbert_matches_froberg),
        ),
        (
            "quotient_dimension",
            report.quotient_dimension.map_or(Json::Null, Json::int),
        ),
        (
            "s_polynomials",
            report.s_polynomials.as_ref().map_or(Json::Null, |e| {
                Json::object([
                    ("pairs_reduced", Json::size(e.pairs_reduced)),
                    ("pairs_coprime", Json::size(e.pairs_coprime)),
                    (
                        "pairs_above_truncation",
                        Json::size(e.pairs_above_truncation),
                    ),
                    ("truncated_at", e.truncated_at.map_or(Json::Null, Json::int)),
                    ("all_reduce_to_zero", Json::Bool(e.failed.is_none())),
                ])
            }),
        ),
        (
            "froberg_inequality_applies",
            report
                .froberg_inequality
                .as_ref()
                .map_or(Json::Null, |e| Json::Bool(e.applies)),
        ),
        (
            "weakly_reverse_lexicographic",
            Json::Bool(report.wrl.holds()),
        ),
        (
            "wrl_monomials_examined",
            Json::int(report.wrl.monomials_examined),
        ),
        (
            "initial_ideal_generators_by_degree",
            Json::object(
                report
                    .wrl
                    .generators_by_degree
                    .iter()
                    .map(|(d, c)| (d.to_string(), Json::size(*c))),
            ),
        ),
        (
            "initial_ideal",
            Json::object(
                by_degree
                    .into_iter()
                    .map(|(d, monomials)| (d.to_string(), Json::Array(monomials))),
            ),
        ),
    ])
}

// --- monomial helpers -------------------------------------------------------------------------

/// True if `p` is nonzero and every monomial has degree `degree`.
fn is_form_of_degree<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    degree: u64,
) -> bool {
    !p.is_zero() && p.terms().keys().all(|m| m.degree() == degree)
}

/// True if `a` divides `b`.
fn divides<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents().iter().zip(b.exponents()).all(|(x, y)| x <= y)
}

/// True if `a` and `b` share no variable.
fn coprime<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents()
        .iter()
        .zip(b.exponents())
        .all(|(x, y)| *x == 0 || *y == 0)
}

/// `a / b` as a polynomial with one term, for `b | a`.
fn monomial_quotient<const N: usize, F: FiniteField>(
    a: &Monomial<N>,
    b: &Monomial<N>,
) -> MultivariatePolynomial<N, F> {
    let mut exponents = [0u32; N];
    for (i, slot) in exponents.iter_mut().enumerate() {
        *slot = a.exponents()[i] - b.exponents()[i];
    }
    MultivariatePolynomial::new(&[(Monomial::new(&exponents), F::one())])
}

/// A monomial as text in the variables `x1 … xN`, for a message.
fn monomial_text<const N: usize>(monomial: &Monomial<N>) -> String {
    let factors: Vec<String> = monomial
        .exponents()
        .iter()
        .enumerate()
        .filter(|(_, &e)| e > 0)
        .map(|(i, &e)| {
            if e == 1 {
                format!("x{}", i + 1)
            } else {
                format!("x{}^{e}", i + 1)
            }
        })
        .collect();
    if factors.is_empty() {
        "1".to_string()
    } else {
        factors.join("*")
    }
}

/// The minimal generating set of the monomial ideal `generators` span.
pub fn minimal_generators<const N: usize>(generators: &[Monomial<N>]) -> Vec<Monomial<N>> {
    let mut sorted: Vec<Monomial<N>> = generators.to_vec();
    sorted.sort_by_key(|m| (m.degree(), *m));
    sorted.dedup();
    let mut minimal: Vec<Monomial<N>> = Vec::new();
    for candidate in sorted {
        if !minimal.iter().any(|kept| divides(kept, &candidate)) {
            minimal.push(candidate);
        }
    }
    minimal
}

/// `binomial(n + d − 1, d)`, saturating.
fn monomial_count(variables: usize, degree: u64) -> u64 {
    if variables == 0 {
        return u64::from(degree == 0);
    }
    let (n, k) = (
        degree + variables as u64 - 1,
        degree.min(variables as u64 - 1),
    );
    let mut result: u128 = 1;
    for step in 0..k {
        result = result.saturating_mul((n - step) as u128) / (step as u128 + 1);
        if result > u64::MAX as u128 {
            return u64::MAX;
        }
    }
    result as u64
}

/// Every monomial of degree `degree` in `N` variables, in decreasing lexicographic order of
/// exponent vectors.
pub fn monomials_of_degree<const N: usize>(degree: u64) -> Vec<Monomial<N>> {
    let mut out = Vec::with_capacity(monomial_count(N, degree).min(1 << 24) as usize);
    let mut exponents = [0u32; N];
    fill_monomials(&mut out, &mut exponents, 0, degree as u32);
    out
}

fn fill_monomials<const N: usize>(
    out: &mut Vec<Monomial<N>>,
    exponents: &mut [u32; N],
    position: usize,
    remaining: u32,
) {
    if N == 0 {
        if remaining == 0 {
            out.push(Monomial::new(exponents));
        }
        return;
    }
    if position == N - 1 {
        exponents[position] = remaining;
        out.push(Monomial::new(exponents));
        return;
    }
    for e in (0..=remaining).rev() {
        exponents[position] = e;
        fill_monomials(out, exponents, position + 1, remaining - e);
    }
    exponents[position] = 0;
}

#[cfg(test)]
mod tests {
    use super::{
        check, froberg_series, minimal_generators, monomials_of_degree, produce, random_forms,
        weakly_reverse_lexicographic, Certificate, CertificateError, CheckOptions, GrobnerRoute,
        ORDER,
    };
    use crate::{
        fields::Zp31,
        grobner::{benchmark_systems::homogeneous_mq, f4},
        Monomial, MultivariatePolynomial,
    };

    type F = Zp31;
    type Poly<const N: usize> = MultivariatePolynomial<N, F>;

    fn parse2(text: &str) -> Poly<2> {
        MultivariatePolynomial::parse(text, ["x", "y"]).unwrap()
    }

    fn monomials<const N: usize>(exponents: &[[u32; N]]) -> Vec<Monomial<N>> {
        exponents.iter().map(|e| Monomial::new(e)).collect()
    }

    /// `⟨x² + y², xy⟩` in two variables: basis `{x² + y², xy, y³}`, all checkable by hand.
    fn hand_certificate() -> Certificate<2, F> {
        let (f1, f2) = (parse2("x^2 + y^2"), parse2("x*y"));
        // y³ = y·f1 − x·f2.
        Certificate {
            name: "hand".into(),
            source: "the module tests".into(),
            degrees: vec![2, 2],
            system: vec![f1.clone(), f2.clone()],
            basis: vec![f1, f2, parse2("y^3")],
            cofactors: vec![
                vec![parse2("1"), parse2("0")],
                vec![parse2("0"), parse2("1")],
                vec![parse2("y"), parse2("30*x")],
            ],
        }
    }

    /// Fröberg's series for two quadrics in two variables is `(1 + z)²`, and for three it
    /// truncates at degree two.
    #[test]
    fn test_froberg_series() {
        let two = froberg_series(2, &[2, 2], 5).unwrap();
        assert_eq!(two.values, vec![1, 2, 1, 0, 0, 0]);
        assert_eq!(two.vanishes_from, Some(3));
        // (1 − z²)³ / (1 − z)² = (1 + z)²(1 − z²) = 1 + 2z + 0z² − 2z³ − z⁴: positive through
        // degree 1, zero at 2.
        let three = froberg_series(2, &[2, 2, 2], 5).unwrap();
        assert_eq!(three.values, vec![1, 2, 0, 0, 0, 0]);
        assert_eq!(three.vanishes_from, Some(2));
        // One quadric in two variables: positive forever.
        let one = froberg_series(2, &[2], 6).unwrap();
        assert_eq!(one.values, vec![1, 2, 2, 2, 2, 2, 2]);
        assert_eq!(one.vanishes_from, None);
    }

    /// Definition 2.1 by hand: `⟨x², xy, y³⟩` is weakly reverse lexicographic, `⟨x², y²⟩` is not.
    #[test]
    fn test_weakly_reverse_lexicographic_by_hand() {
        let wrl =
            weakly_reverse_lexicographic(&monomials::<2>(&[[2, 0], [1, 1], [0, 3]]), 1000).unwrap();
        assert!(wrl.holds(), "{:?}", wrl.failure);
        assert_eq!(wrl.generators_by_degree.get(&2), Some(&2));
        assert_eq!(wrl.generators_by_degree.get(&3), Some(&1));

        // In degree 2 the smallest generator is y², and xy ≻ y² is not in the ideal.
        let not = weakly_reverse_lexicographic(&monomials::<2>(&[[2, 0], [0, 2]]), 1000).unwrap();
        let failure = not.failure.expect("a witness");
        assert_eq!(failure.degree, 2);
        assert_eq!(failure.generator, Monomial::new(&[0, 2]));
        assert_eq!(failure.missing, Monomial::new(&[1, 1]));

        // A non-minimal generating set is minimalized first.
        let redundant =
            weakly_reverse_lexicographic(&monomials::<2>(&[[2, 0], [1, 1], [0, 3], [2, 1]]), 1000)
                .unwrap();
        assert!(redundant.holds());

        // The zero ideal holds vacuously.
        assert!(weakly_reverse_lexicographic::<2>(&[], 1000)
            .unwrap()
            .holds());
    }

    /// The budget refuses, and names the degree, rather than enumerating.
    #[test]
    fn test_wrl_budget_is_enforced() {
        let result = weakly_reverse_lexicographic(&monomials::<3>(&[[0, 0, 20]]), 10);
        assert_eq!(
            result,
            Err(CertificateError::WrlBudget {
                degree: 20,
                monomials: 231,
                limit: 10
            })
        );
    }

    /// The monomial enumeration is complete and in the order the docs promise.
    #[test]
    fn test_monomials_of_degree() {
        let all = monomials_of_degree::<3>(2);
        assert_eq!(all.len(), 6);
        assert_eq!(all[0], Monomial::new(&[2, 0, 0]));
        assert_eq!(all[5], Monomial::new(&[0, 0, 2]));
        assert_eq!(monomials_of_degree::<4>(5).len(), 56);
        assert_eq!(monomials_of_degree::<2>(0), vec![Monomial::one()]);
        assert_eq!(
            minimal_generators(&monomials::<2>(&[[2, 1], [2, 0], [2, 0], [0, 1]])),
            monomials::<2>(&[[0, 1], [2, 0]])
        );
    }

    /// The hand-made certificate passes every step, on both Gröbner routes.
    #[test]
    fn test_the_hand_certificate_checks() {
        let certificate = hand_certificate();
        let report = check(&certificate, &CheckOptions::default()).unwrap();
        assert!(report.certifies(), "{:?}", report.failures());
        assert_eq!(report.hilbert_values[..4], [1, 2, 1, 0]);
        assert_eq!(report.quotient_dimension, Some(4));
        let s = report.s_polynomials.as_ref().unwrap();
        // D_0 = 3: the pair (x²+y², xy) has lcm x²y of degree 3 and is reduced, (x²+y², y³) is
        // coprime, and (xy, y³) has lcm xy³ of degree 4, above the truncation.
        assert_eq!(s.truncated_at, Some(3));
        assert_eq!(s.pairs_coprime, 1);
        assert_eq!(s.pairs_reduced, 1);
        assert_eq!(s.pairs_above_truncation, 1);
        assert!(report.froberg_inequality.as_ref().unwrap().applies);
        assert_eq!(
            report.initial_ideal,
            monomials::<2>(&[[1, 1], [2, 0], [0, 3]])
        );
    }

    /// Each step catches the defect it is for.
    #[test]
    fn test_each_defect_is_caught() {
        let options = CheckOptions::default();

        // A wrong cofactor: the identity is re-multiplied, not trusted.
        let mut wrong = hand_certificate();
        wrong.cofactors[2][0] = parse2("x");
        let report = check(&wrong, &options).unwrap();
        assert_eq!(report.cofactors_failing, vec![2]);
        assert!(!report.certifies());

        // A basis of a larger ideal: cofactors cannot be written, and nothing else notices.
        let mut larger = hand_certificate();
        larger.system = vec![parse2("x^2 + y^2"), parse2("x*y + 3*y^2")];
        let report = check(&larger, &options).unwrap();
        assert!(!report.generators_not_reducing.is_empty() || !report.cofactors_failing.is_empty());
        assert!(!report.certifies());

        // Not a Gröbner basis: drop y³. The generators still reduce to zero and the cofactors
        // hold; the Hilbert series of ⟨x², xy⟩ is not Fröberg's, and S(x²+y², xy) = y³ does not
        // reduce to zero.
        let mut short = hand_certificate();
        short.basis.truncate(2);
        short.cofactors.truncate(2);
        let report = check(&short, &options).unwrap();
        assert!(!report.hilbert_matches_froberg);
        assert_eq!(report.s_polynomials.as_ref().unwrap().failed, Some((0, 1)));
        assert!(!report.froberg_inequality.as_ref().unwrap().applies);
        assert!(!report.certifies());

        // Not reduced: y² in x² + y² is fine, but x² + xy has a tail divisible by LM(xy).
        let mut unreduced = hand_certificate();
        unreduced.basis[0] = parse2("x^2 + x*y + y^2");
        unreduced.cofactors[0] = vec![parse2("1"), parse2("1")];
        let report = check(&unreduced, &options).unwrap();
        assert!(report.reduced.is_some());

        // Not monic.
        let mut scaled = hand_certificate();
        scaled.basis[2] = parse2("2*y^3");
        let report = check(&scaled, &options).unwrap();
        assert!(report.shape.is_some());

        // Not WRL: ⟨x², y²⟩ is a reduced Gröbner basis of itself with Fröberg's series.
        let squares = Certificate {
            name: "squares".into(),
            source: "the module tests".into(),
            degrees: vec![2, 2],
            system: vec![parse2("x^2"), parse2("y^2")],
            basis: vec![parse2("x^2"), parse2("y^2")],
            cofactors: vec![
                vec![parse2("1"), parse2("0")],
                vec![parse2("0"), parse2("1")],
            ],
        };
        let report = check(&squares, &options).unwrap();
        assert!(report.hilbert_matches_froberg);
        assert!(report.grobner());
        assert!(!report.wrl.holds());
        assert!(!report.certifies());
    }

    /// `produce` builds a certificate that `check` accepts, and its basis is F4's.
    #[test]
    fn test_produce_then_check_on_homogeneous_mq() {
        for seed in 0..3u64 {
            let system = homogeneous_mq::<4, F>(seed);
            let certificate = produce("mq-4", "homogeneous_mq", &system, &[2, 2, 2, 2], 1000)
                .expect("a certificate");
            let report = check(&certificate, &CheckOptions::default()).unwrap();
            assert!(
                report.shape.is_none()
                    && report.reduced.is_none()
                    && report.generators_not_reducing.is_empty()
                    && report.cofactors_failing.is_empty()
                    && report.grobner(),
                "seed {seed}: {:?}",
                report.failures()
            );
            // The reduced Gröbner basis is unique, so the tracked Buchberger and F4 must agree.
            let mut ours = certificate.basis.clone();
            let mut theirs = f4(&system, ORDER).unwrap();
            let key = |p: &Poly<4>| format!("{:?}", p);
            ours.sort_by_key(key);
            theirs.sort_by_key(key);
            assert_eq!(ours, theirs, "seed {seed}");
        }
    }

    /// An overdetermined type: more forms than variables truncates the series, and the producer
    /// stops at the truncation degree rather than running every pair.
    #[test]
    fn test_produce_on_an_overdetermined_type() {
        let system = random_forms::<3, F>(&[2, 2, 2, 2, 2], 7);
        assert_eq!(system.len(), 5);
        let certificate = produce("over", "random_forms", &system, &[2; 5], 1000).unwrap();
        let report = check(&certificate, &CheckOptions::default()).unwrap();
        assert!(
            report.hilbert_matches_froberg,
            "{:?}",
            report.hilbert_values
        );
        assert!(report.grobner());
        // (1 − z²)⁵ / (1 − z)³ = 1 + 3z + 1z² − …: the quotient dies at degree 3.
        assert_eq!(report.froberg.vanishes_from, Some(3));
        assert_eq!(report.quotient_dimension, Some(5));
    }

    /// The text form round-trips.
    #[test]
    fn test_json_round_trip() {
        let certificate = hand_certificate();
        let json = certificate.to_json(&["x", "y"]);
        let text = json.to_json();
        assert!(text.contains("\"specialization-certificate-v1\""));
        let back =
            Certificate::<2, F>::from_json(&crate::util::Json::parse(&text).unwrap()).unwrap();
        assert_eq!(back, certificate);

        // The wrong field is refused.
        let wrong = Certificate::<2, crate::fields::Zp32003>::from_json(
            &crate::util::Json::parse(&text).unwrap(),
        );
        assert!(matches!(wrong, Err(CertificateError::Text(_))));
    }

    /// The S-polynomial route alone, and the Fröberg route alone.
    #[test]
    fn test_single_routes() {
        let certificate = hand_certificate();
        let s_only = check(
            &certificate,
            &CheckOptions {
                route: GrobnerRoute::SPolynomials,
                ..CheckOptions::default()
            },
        )
        .unwrap();
        assert!(s_only.froberg_inequality.is_none() && s_only.certifies());
        let f_only = check(
            &certificate,
            &CheckOptions {
                route: GrobnerRoute::FrobergInequality,
                ..CheckOptions::default()
            },
        )
        .unwrap();
        assert!(f_only.s_polynomials.is_none() && f_only.certifies());
    }
}
