//! Using a Hilbert prediction to decide how many pairs a degree is worth, without betting the
//! answer on it.
//!
//! M22-C. The prediction is the one M22-B measured: for a sequence of forms of degrees `d_i` in `n`
//! variables, the positive truncation of `Π(1 − z^{d_i}) / (1 − z)^n` predicts `H(d)`, and
//! `dim I_d = dim R_d − H(d)` bounds how many independent degree-`d` relations exist at all. If the
//! basis in hand already accounts for `dim L_d` of them, then at most
//!
//! ```text
//! N_d = predicted dim I_d − dim L_d
//! ```
//!
//! new leading monomials can appear at degree `d`. That is Sakata–Takagi's `SelectPairLimited`
//! quantity, and on Fukuoka type III `n = 10`'s top forms it is 20, 65, 20 at degrees 2, 3, 4 —
//! exactly the measured minimal-generator counts.
//!
//! # The two halves are not the same kind of claim
//!
//! `dim L_d` is **exact**: it is the Hilbert function of the current leading-term ideal, computed by
//! [`HilbertSeries`]'s closed-form recursion from the
//! monomials in hand. `predicted dim I_d` is a **prediction**, and M22-B measured it exact on
//! random and genuine overdetermined MQ systems and wrong on every structured one — in the
//! dangerous direction on the inhomogeneous ones. So `N_d` inherits the prediction's error, and no
//! completeness claim may rest on it.
//!
//! # How completeness is preserved
//!
//! Neither prediction mode discards a pair (the count route, [`HilbertSelection::CertifiedZeros`],
//! is the exception, and drops only what a count has certified):
//!
//! - [`HilbertSelection::CertifiedLimited`] caps the *batch*. The pairs it does not take stay
//!   **pending**, and since the lcm degree is primary under every schedule they are the next thing
//!   selected. A wrong `N_d` therefore costs batches, never correctness, and the algorithm is as
//!   complete as it was with a fixed cap — which is what M22-A's measurements were taken with.
//! - [`HilbertSelection::Deferred`] moves the rest of the degree out of the pending set and
//!   proceeds to the next degree. Those pairs are **promoted back** before the computation can end
//!   ([`PairQueue::promote_deferred`](crate::grobner::PairQueue::promote_deferred)), they stay
//!   visible to Gebauer–Möller while deferred, and they are not recorded as processed, so the chain
//!   criterion cannot use one as a witness. It is a decision about *when*, not *whether*.
//!
//! So this module does not need certification to be correct. Certification is available anyway —
//! see [`super::certify`] — because the plan's §8.3 asks for the result to be established
//! independently of the strategy having run, and because reporting its cost is the only way to
//! answer §8.5's question honestly.
//!
//! # The homogeneous exception to constraint 1
//!
//! Constraint 1 (`docs/research/hilbert-functions.md` §5) forbids truncating degrees, and it was
//! stated for inhomogeneous input. On a **homogeneous** input the exception is exact, and
//! `HomogeneousStop` implements it: once the leading ideal of the basis in hand contains every
//! monomial of some degree `D` — its Hilbert function is zero at `D` — every pair of lcm degree
//! above `D` reduces to zero and the basis is complete through `D` (Lazard). The degree loop then
//! truncates there, which is what #2497 asks for: conventional F4 otherwise builds one batch at
//! `d_reg + 1` that yields nothing. The rule is exact, not a prediction — the count is computed
//! from the leading monomials in hand, and no regularity assumption is made — so it needs no
//! certification to be correct, only to be reported.

use crate::{
    grobner::hilbert::{monomials_of_degree, HilbertError, HilbertSeries, SemiregularSeries},
    FiniteField, Monomial, MultivariatePolynomial,
};

/// How a Hilbert prediction may influence pair selection.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum HilbertSelection {
    /// No prediction is computed. The baseline.
    #[default]
    Off,

    /// Compute the prediction and record how it compared, changing nothing about the computation.
    ///
    /// The diagnostic mode, and the one that makes "would this have helped?" answerable on an
    /// instance without risking the answer on it. A run under `Observe` is bit-identical to one
    /// under [`HilbertSelection::Off`]; only
    /// [`HilbertCounts`](super::statistics::HilbertCounts) differs.
    Observe,

    /// Cap each batch at `N_d + slack` pairs; the rest stay pending.
    ///
    /// Complete by construction — see the module docs. `slack` is the allowance the literature
    /// writes `e`, for dependencies and unexpected zero reductions; its published values are not
    /// assumed to transfer, which is why it is a parameter and why `examples/hilbert_driven.rs`
    /// sweeps it.
    CertifiedLimited { slack: usize },

    /// As [`HilbertSelection::CertifiedLimited`], but move the rest of the degree aside and proceed.
    ///
    /// The aggressive form, and the only one whose *order of work* differs from a plain cap: once a
    /// degree has yielded its predicted quota, its remaining pairs are deferred and the computation
    /// goes to the next degree. They are promoted back before the end, so this is still complete —
    /// what it buys is that by the time they are processed the basis is larger, so more of them are
    /// eliminated by a criterion and the rest reduce against more reducers.
    Deferred { slack: usize },

    /// Sub-batch each degree under a count cap, and drop the rest of a degree once the
    /// Hilbert count certifies it (#1080, Design D).
    ///
    /// Unlike the modes above this one **does** discard pairs, and only on a theorem: at a degree
    /// whose count of standard monomials meets `Π(1 − t^{d_i})/(1 − t)^n`, every remaining pair is
    /// a zero (`docs/research/hilbert-count-acceptance.md`, Theorems 1, 3 and 4). The route runs
    /// on conventional F4 under a degree-compatible order only, for input with no constant
    /// generator, and turns itself off at the first degree fall or mismatch, after which the run is
    /// plain F4. See [`super::count_route`].
    CertifiedZeros { slack: usize },
}

impl HilbertSelection {
    /// Every mode, for an ablation that should not need editing when one is added.
    pub const ALL: [Self; 5] = [
        Self::Off,
        Self::Observe,
        Self::CertifiedLimited { slack: 0 },
        Self::Deferred { slack: 0 },
        Self::CertifiedZeros { slack: 0 },
    ];

    /// A short name, for a table column.
    pub fn name(&self) -> String {
        match self {
            Self::Off => "off".to_string(),
            Self::Observe => "observe".to_string(),
            Self::CertifiedLimited { slack } => format!("limited+{}", slack),
            Self::Deferred { slack } => format!("deferred+{}", slack),
            Self::CertifiedZeros { slack } => format!("certified-zeros+{}", slack),
        }
    }

    /// True if the mode computes a prediction at all.
    pub fn is_active(&self) -> bool {
        !matches!(self, Self::Off)
    }

    /// True if the mode caps the batch by the prediction.
    ///
    /// False for [`Self::CertifiedZeros`], whose cap is the count route's and lapses with it.
    pub fn limits(&self) -> bool {
        matches!(self, Self::CertifiedLimited { .. } | Self::Deferred { .. })
    }

    /// True if the mode defers the remainder of a degree.
    pub fn defers(&self) -> bool {
        matches!(self, Self::Deferred { .. })
    }

    /// True if the mode drops pairs the Hilbert count certifies as zeros.
    pub fn certifies_zeros(&self) -> bool {
        matches!(self, Self::CertifiedZeros { .. })
    }

    /// The allowance, or zero for a mode that does not limit.
    pub fn slack(&self) -> usize {
        match self {
            Self::CertifiedLimited { slack }
            | Self::Deferred { slack }
            | Self::CertifiedZeros { slack } => *slack,
            _ => 0,
        }
    }
}

/// The degrees to expand the prediction over.
///
/// Generous: the model's degree of regularity for `m` quadratics in `n` variables is well under `n`
/// for the overdetermined case and can approach `n` for a square one, and a range that stops short
/// simply leaves `H` positive, which makes `N_d` large and the cap inert. Erring long costs a few
/// binomial coefficients once.
fn expansion_bound(variables: usize, degrees: &[u64]) -> u64 {
    let widest = degrees.iter().copied().max().unwrap_or(1);
    (variables as u64 + 1) * widest + 2
}

/// A Hilbert prediction for one system, and the exact bookkeeping to turn it into a per-degree cap.
#[derive(Clone, Debug)]
pub struct SelectionLimits {
    /// The predicted Hilbert function of the top-form system.
    predicted: SemiregularSeries,

    /// The number of variables.
    variables: usize,

    /// The allowance added to every cap.
    slack: usize,
}

impl SelectionLimits {
    /// The prediction for the generators of `system`, by their top degrees.
    ///
    /// The model is a statement about a homogeneous sequence, and these generators need not be
    /// homogeneous — so what this predicts is the Hilbert function of the system of **top forms**,
    /// and that is a different ideal. M22-B measured where the substitution is harmless (random and
    /// genuine overdetermined MQ) and where it is not (every structured system, and in the unsafe
    /// direction on the inhomogeneous ones). Nothing here relies on it being right.
    ///
    /// # Errors
    /// [`HilbertError::Overflow`] if a predicted coefficient leaves `i128`.
    pub fn new<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        slack: usize,
    ) -> Result<Self, HilbertError> {
        let degrees: Vec<u64> = system
            .iter()
            .filter(|p| !p.is_zero())
            .map(|p| p.degree())
            .collect();
        let bound = expansion_bound(N, &degrees);
        Ok(Self {
            predicted: SemiregularSeries::new(N, &degrees, bound)?,
            variables: N,
            slack,
        })
    }

    /// The model's degree of regularity, if the expansion reached it.
    pub fn degree_of_regularity(&self) -> Option<u64> {
        self.predicted.degree_of_regularity()
    }

    /// The predicted `dim I_degree`.
    ///
    /// # Errors
    /// [`HilbertError::Overflow`].
    pub fn predicted_ideal_dimension(&self, degree: u64) -> Result<i128, HilbertError> {
        Ok(monomials_of_degree(self.variables, degree)? - self.predicted.function(degree))
    }

    /// `N_degree + slack`, clamped to at least one, or `None` if the exact half could not be
    /// computed.
    ///
    /// `None` means **no limit**, which is the safe reading of a failed computation: a cap that
    /// cannot be computed must not be guessed at. `leads` are the leading monomials of the basis in
    /// hand, and `dim L_degree` is computed from them exactly.
    ///
    /// Clamped to one because a batch of no pairs makes no progress — see
    /// [`PairQueue::select_batch`](crate::grobner::PairQueue::select_batch) — so a predicted quota
    /// of zero becomes "take one and find out", which is the conservative action and not a
    /// violation of the prediction.
    pub fn cap<const N: usize>(&self, degree: u64, leads: &[Monomial<N>]) -> Option<usize> {
        let predicted = self.predicted_ideal_dimension(degree).ok()?;
        let known = HilbertSeries::of_monomial_ideal(leads)
            .ok()?
            .ideal_dimension(degree)
            .ok()?;
        let available = (predicted - known).max(0) as u128;
        let cap = available.saturating_add(self.slack as u128);
        Some(cap.clamp(1, usize::MAX as u128) as usize)
    }

    /// The predicted new leading monomials at `degree`, without the slack or the clamp.
    ///
    /// What a report compares against the observed count. `None` as [`Self::cap`].
    pub fn predicted_new_elements<const N: usize>(
        &self,
        degree: u64,
        leads: &[Monomial<N>],
    ) -> Option<i128> {
        let predicted = self.predicted_ideal_dimension(degree).ok()?;
        let known = HilbertSeries::of_monomial_ideal(leads)
            .ok()?
            .ideal_dimension(degree)
            .ok()?;
        Some((predicted - known).max(0))
    }
}

/// The homogeneous degree truncation (#2497): on a homogeneous input, once the leading ideal of
/// the basis in hand contains every monomial of some degree `D` — its Hilbert function is zero at
/// `D` — every pair of lcm degree above `D` reduces to zero and the basis is complete through `D`
/// (Lazard). The degree loop may truncate there instead of building a batch that yields nothing.
///
/// The argument is the one in the issue: an S-polynomial of degree above `D` is homogeneous, and
/// each of its terms is divisible by a leading monomial — every monomial of degree above `D` is
/// divisible by some degree-`D` monomial, and those are all in the leading ideal — so a full
/// reduction cannot leave a nonzero remainder. No prediction and no regularity assumption enter:
/// the count is the exact Hilbert function of the leading ideal in hand, and the stop is the
/// homogeneous exception to constraint 1 (`docs/research/hilbert-functions.md` §5), which forbids
/// truncating degrees on inhomogeneous input.
///
/// # Cost
///
/// The exact Hilbert series is recomputed only when the basis has grown since the previous
/// consultation — at most once per batch that added an element — and the scan stops at the
/// current degree. A series the recursion budget refuses disables the rule for the rest of the
/// run; it is an optimization and nothing may depend on it.
#[derive(Clone, Debug, Default)]
pub(crate) struct HomogeneousStop {
    /// The length of `leads` at the last series computation; a new lead invalidates the scan.
    leads_seen: usize,
    /// Degrees checked without a zero, valid while `leads_seen == leads.len()`.
    scanned: u64,
    /// The first degree at which the Hilbert function is zero, if one has been found.
    first_zero: Option<u64>,
    /// The series computation failed; the rule lapses for the rest of the run.
    disabled: bool,
}

impl HomogeneousStop {
    /// Whether the run may stop before selecting pairs at `degree`: true exactly when the leading
    /// ideal of `leads` covers every monomial of some degree below `degree`.
    ///
    /// Pairs at lcm degree `D` itself are still processed — the theorem covers the degrees above
    /// `D`, and the batch at `D` is part of establishing the basis is complete through it.
    pub(crate) fn consult<const N: usize>(&mut self, degree: u64, leads: &[Monomial<N>]) -> bool {
        if self.disabled {
            return false;
        }
        if leads.len() != self.leads_seen {
            // The ideal only grew, so an earlier zero stays a zero — but a new lead can create one
            // at a lower degree, so the scan restarts from the bottom.
            self.leads_seen = leads.len();
            self.scanned = 0;
            self.first_zero = None;
        }
        if let Some(zero) = self.first_zero {
            return zero < degree;
        }
        if self.scanned >= degree {
            return false;
        }
        let Ok(series) = HilbertSeries::of_monomial_ideal(leads) else {
            self.disabled = true;
            return false;
        };
        while self.scanned < degree {
            let current = self.scanned;
            match series.function(current) {
                Ok(0) => {
                    self.first_zero = Some(current);
                    return current < degree;
                }
                Ok(_) => self.scanned = current + 1,
                Err(_) => {
                    self.disabled = true;
                    return false;
                }
            }
        }
        false
    }

    /// The degree whose zero Hilbert count ended the run, once [`Self::consult`] has returned
    /// true.
    pub(crate) fn first_zero(&self) -> Option<u64> {
        self.first_zero
    }
}

#[cfg(test)]
mod tests {
    use super::{HilbertSelection, HomogeneousStop, SelectionLimits};
    use crate::{
        fields::Zp2147483647,
        grobner::{benchmark_systems::katsura, f4},
        poly::MonomialOrder,
        FiniteField, Monomial, MultivariatePolynomial,
    };

    type F = Zp2147483647;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn m<const N: usize>(exponents: [u32; N]) -> Monomial<N> {
        Monomial::new(&exponents)
    }

    /// `(x², y², z²)` in three variables has `H = 1, 3, 3, 1, 0`: the count reaches zero first at
    /// degree 4, so the stop fires for selections above 4 and never at or below it.
    #[test]
    fn test_the_homogeneous_stop_fires_only_above_the_first_zero() {
        let (x2, y2, z2) = (m([2, 0, 0]), m([0, 2, 0]), m([0, 0, 2]));
        let mut stop = HomogeneousStop::default();
        let leads = [x2, y2, z2];

        for degree in 1..=3u64 {
            assert!(!stop.consult(degree, &leads), "degree {}", degree);
        }
        // The degree of the zero itself is still processed: the scan only looks below it.
        assert!(!stop.consult(4, &leads));
        assert_eq!(stop.first_zero(), None);
        assert!(stop.consult(5, &leads));
        assert!(stop.consult(6, &leads));
        // Cached without a recomputation: the scan above 4 was never needed.
        assert_eq!(stop.first_zero(), Some(4));
    }

    /// A partial basis has no zero yet; the scan resumes where it stopped while nothing grew.
    #[test]
    fn test_the_homogeneous_stop_waits_for_the_basis_to_cover_a_degree() {
        let (x2, y2, z2) = (m([2, 0, 0]), m([0, 2, 0]), m([0, 0, 2]));
        let mut stop = HomogeneousStop::default();
        assert!(!stop.consult(2, &[x2]));
        assert!(!stop.consult(3, &[x2, y2]));
        assert_eq!(stop.first_zero(), None);
        // Growth restarts the scan, and the complete ideal reaches zero at 4 as above.
        assert!(!stop.consult(4, &[x2, y2, z2]));
        assert!(!stop.consult(4, &[x2, y2, z2]));
        assert!(stop.consult(5, &[x2, y2, z2]));
    }

    /// A new lead can create a zero at a *lower* degree than the one already found, and the
    /// restarting scan must find it: `(x², y², z²)` is zero first at 4, and adding `x`, `y` and
    /// `z` brings it down to 1.
    #[test]
    fn test_a_lower_zero_found_after_growth() {
        let (x2, y2, z2, x, y, z) = (
            m([2, 0, 0]),
            m([0, 2, 0]),
            m([0, 0, 2]),
            m([1, 0, 0]),
            m([0, 1, 0]),
            m([0, 0, 1]),
        );
        let mut stop = HomogeneousStop::default();
        assert!(!stop.consult(4, &[x2, y2, z2]));
        assert_eq!(stop.first_zero(), None);
        assert!(stop.consult(3, &[x2, y2, z2, x, y, z]));
        assert_eq!(stop.first_zero(), Some(1));
        assert!(stop.consult(2, &[x2, y2, z2, x, y, z]));
        assert!(!stop.consult(1, &[x2, y2, z2, x, y, z]));
    }

    /// A constant lead makes the ideal the unit ideal: the count is zero at degree 0, and every
    /// selection above it may stop.
    #[test]
    fn test_the_unit_ideal_stops_at_degree_zero() {
        let mut stop = HomogeneousStop::default();
        let one = [m([0, 0, 0])];
        assert!(!stop.consult(0, &one));
        assert!(stop.consult(1, &one));
        assert_eq!(stop.first_zero(), Some(0));
    }

    /// A series the budgets refuse disables the rule for the rest of the run instead of stopping
    /// anything: the truncation is an optimization, and a failed computation must not guess.
    #[test]
    fn test_a_refused_series_disables_the_rule() {
        let mut stop = HomogeneousStop::default();
        let huge = [m([u32::MAX / 2, 0, 0])];
        assert!(!stop.consult(2, &huge));
        assert!(!stop.consult(2, &huge));
        assert_eq!(stop.first_zero(), None);
    }

    /// The modes report what they are, and the default is off.
    #[test]
    fn test_the_modes() {
        assert_eq!(HilbertSelection::default(), HilbertSelection::Off);
        assert!(!HilbertSelection::Off.is_active());
        assert!(HilbertSelection::Observe.is_active());
        assert!(!HilbertSelection::Observe.limits());
        assert!(HilbertSelection::CertifiedLimited { slack: 3 }.limits());
        assert!(!HilbertSelection::CertifiedLimited { slack: 3 }.defers());
        assert!(HilbertSelection::Deferred { slack: 1 }.defers());
        assert!(HilbertSelection::Deferred { slack: 1 }.limits());
        assert_eq!(HilbertSelection::CertifiedLimited { slack: 3 }.slack(), 3);
        assert_eq!(HilbertSelection::Off.slack(), 0);
        assert_eq!(HilbertSelection::ALL.len(), 5);
        assert_eq!(HilbertSelection::Deferred { slack: 2 }.name(), "deferred+2");
        let zeros = HilbertSelection::CertifiedZeros { slack: 2 };
        assert_eq!(zeros.name(), "certified-zeros+2");
        assert!(zeros.is_active() && zeros.certifies_zeros());
        assert!(!zeros.limits() && !zeros.defers());
        assert_eq!(zeros.slack(), 2);
        assert!(!HilbertSelection::Deferred { slack: 2 }.certifies_zeros());
    }

    /// With nothing known, the cap at a degree is the whole predicted ideal dimension.
    #[test]
    fn test_the_cap_with_an_empty_basis() {
        // Twenty quadratics in ten variables: the Fukuoka type III shape.
        let system: Vec<MultivariatePolynomial<10, F>> = (0..20)
            .map(|i| {
                let mut exponents = [0u32; 10];
                exponents[i % 10] = 1;
                exponents[(i + 1) % 10] += 1;
                MultivariatePolynomial::new(&[(Monomial::new(&exponents), F::new(1))])
            })
            .collect();
        let limits = SelectionLimits::new(&system, 0).expect("in range");

        // `d_reg` for 20 quadratics in 10 variables, which M22-B measured at 4.
        assert_eq!(limits.degree_of_regularity(), Some(4));

        // dim R_2 = 55 and the model leaves 35, so twenty relations are available at degree two.
        assert_eq!(limits.predicted_ideal_dimension(2).unwrap(), 20);
        let empty: Vec<Monomial<10>> = Vec::new();
        assert_eq!(limits.cap(2, &empty), Some(20));
        assert_eq!(limits.predicted_new_elements(2, &empty), Some(20));
    }

    /// The quota falls as the basis grows, and reaches zero once the degree is accounted for.
    ///
    /// The exact half of `N_d` is the Hilbert function of the leading-term ideal in hand, so the
    /// quota is a *remaining* count rather than a total — which is what makes it usable as a cap
    /// part-way through a degree. Driven here with real leading monomials from a real basis.
    #[test]
    fn test_the_quota_falls_as_the_basis_grows() {
        let system: Vec<MultivariatePolynomial<5, F>> = katsura::<5, F>();
        let limits = SelectionLimits::new(&system, 0).expect("in range");
        let basis = f4(&system, GREVLEX).expect("within limits");
        let leads: Vec<Monomial<5>> = basis.iter().map(|p| p.leading_monomial(GREVLEX)).collect();

        for degree in 1..=6u64 {
            let empty: Vec<Monomial<5>> = Vec::new();
            let before = limits
                .predicted_new_elements(degree, &empty)
                .expect("computable");
            let after = limits
                .predicted_new_elements(degree, &leads)
                .expect("computable");
            assert!(
                after <= before,
                "degree {}: the quota rose from {} to {} as the basis grew",
                degree,
                before,
                after
            );
        }

        // With the finished basis in hand nothing is left to find at any degree.
        for degree in 1..=6u64 {
            assert_eq!(
                limits.predicted_new_elements(degree, &leads),
                Some(0),
                "degree {}",
                degree
            );
        }
    }

    /// The slack is added to the quota.
    #[test]
    fn test_the_slack_is_added() {
        let system: Vec<MultivariatePolynomial<5, F>> = katsura::<5, F>();
        let empty: Vec<Monomial<5>> = Vec::new();
        let none = SelectionLimits::new(&system, 0).expect("in range");
        let some = SelectionLimits::new(&system, 7).expect("in range");
        let (a, b) = (none.cap(3, &empty).unwrap(), some.cap(3, &empty).unwrap());
        assert_eq!(b, a + 7);
    }

    /// Above the degree of regularity the quota is zero, so the cap clamps to one.
    ///
    /// The prediction says nothing is left there. Clamping rather than returning zero is what keeps
    /// a batch of no pairs — which makes no progress — from being requested, and it is the
    /// conservative action: take one pair and find out.
    #[test]
    fn test_above_the_degree_of_regularity() {
        let system: Vec<MultivariatePolynomial<5, F>> = katsura::<5, F>();
        let limits = SelectionLimits::new(&system, 0).expect("in range");
        let dreg = limits.degree_of_regularity().expect("katsura-5 reaches it");

        // The leading-term ideal of the finished basis contains everything at and above d_reg, so
        // nothing is available there.
        let basis = f4(&system, GREVLEX).expect("within limits");
        let leads: Vec<Monomial<5>> = basis.iter().map(|p| p.leading_monomial(GREVLEX)).collect();
        assert_eq!(limits.predicted_new_elements(dreg + 1, &leads), Some(0));
        assert_eq!(limits.cap(dreg + 1, &leads), Some(1));
    }
}
