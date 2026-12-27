//! Results and evidence for routes seeking one base-field point.

mod orchestrate;
pub use orchestrate::{solve, solve_batch, solve_with_control, Options};
use std::{convert::Infallible, time::Duration};

use super::{
    transform::{satisfies_on, SliceOutcome},
    SolveError, SolveStatistics,
};
use crate::{FiniteField, KnownOrder, MultivariatePolynomial};

/// Why a route stopped without establishing an answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Stop {
    Budget,
    BoundReached,
    Inapplicable,
    /// A lifted candidate failed at least one original generator.
    Rejected,
}

/// What a complete computation established about the original system.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Certificate {
    /// The ideal contains one.
    Inconsistent,
    /// The system has no point over the base field.
    NoBaseFieldPoint,
}

/// A candidate checked against every original generator after lifting.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerifiedPoint<const N: usize, F>([F; N]);

impl<const N: usize, F> VerifiedPoint<N, F> {
    pub fn point(&self) -> &[F; N] {
        &self.0
    }
}

/// A route declares its ability to certify absence in its return type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Outcome<const N: usize, F, C> {
    Found(VerifiedPoint<N, F>),
    NoneCertified(C),
    Unknown(Stop),
}

/// An incomplete search can return a witness or stop, even if its subproblem
/// was solved exhaustively. There is no value of the certificate type.
///
/// ```compile_fail
/// use zeebra::{fields::Zp13, grobner::first_point::{Certificate, Incomplete}};
/// let _: Incomplete<2, Zp13> = Incomplete::NoneCertified(Certificate::Inconsistent);
/// ```
///
/// ```compile_fail
/// use zeebra::grobner::first_point::{Certificate, Stop};
/// let _: Certificate = Stop::BoundReached.into();
/// ```
pub type Incomplete<const N: usize, F> = Outcome<N, F, Infallible>;

/// A route complete for the original system, including any transformation.
pub type Complete<const N: usize, F> = Outcome<N, F, Certificate>;

impl<const N: usize, F: FiniteField, C> Outcome<N, F, C> {
    /// Pass the caller's generators and the candidate in the caller's coordinates.
    pub fn verify(original: &[MultivariatePolynomial<N, F>], candidate: [F; N]) -> Self {
        Self::verify_on(original, candidate, 1)
    }

    /// [`Self::verify`], substituting on a team of `workers`.
    pub(crate) fn verify_on(
        original: &[MultivariatePolynomial<N, F>],
        candidate: [F; N],
        workers: usize,
    ) -> Self {
        if satisfies_on(original, &candidate, workers) {
            Self::Found(VerifiedPoint(candidate))
        } else {
            Self::Unknown(Stop::Rejected)
        }
    }
}

impl<const N: usize, F: KnownOrder> Incomplete<N, F> {
    /// A single slice can establish a witness but cannot rule out other slices.
    pub fn from_slice(
        original: &[MultivariatePolynomial<N, F>],
        result: SliceOutcome<N, F>,
    ) -> Self {
        match result {
            SliceOutcome::Witness(point) => Self::verify(original, point),
            SliceOutcome::EmptySlice | SliceOutcome::SliceInconsistent => {
                Self::Unknown(Stop::BoundReached)
            }
        }
    }
}

impl<const N: usize, F> From<Incomplete<N, F>> for Complete<N, F> {
    fn from(result: Incomplete<N, F>) -> Self {
        match result {
            Incomplete::Found(point) => Self::Found(point),
            Incomplete::Unknown(reason) => Self::Unknown(reason),
            Incomplete::NoneCertified(never) => match never {},
        }
    }
}

/// One entry in the ordered history, including unsuccessful routes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Attempt<const N: usize, F> {
    pub route: &'static str,
    pub outcome: Complete<N, F>,
    pub wall: Duration,
    /// Peak resident bytes, if measured.
    pub peak_bytes: Option<u64>,
}

/// The answer and all attempts in execution order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report<const N: usize, F> {
    pub outcome: Complete<N, F>,
    pub attempts: Vec<Attempt<N, F>>,
    /// The error the complete route stopped with, when the outcome is `Unknown` and that route
    /// returned one: the [`SolveError`] `solve_one` would have returned.
    pub error: Option<SolveError>,
    /// What the pipeline did: the probe's record, and the complete route's statistics when it
    /// ran.
    pub statistics: SolveStatistics,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp13 as F,
        grobner::{
            benchmark_systems::planted,
            transform::{satisfies, solve_slice, Specialization},
            PlannedSolveOptions,
        },
        FiniteField,
    };
    use rand::{rngs::StdRng, SeedableRng};

    #[test]
    fn verifies_the_lifted_point_against_every_generator() {
        let point = [F::new(2), F::new(3), F::new(4), F::new(5)];
        let system = planted::<4, F>(&point);
        let mut wrong = point;
        wrong[3] = F::new(6);
        assert_eq!(
            Incomplete::verify(&system, wrong),
            Incomplete::Unknown(Stop::Rejected)
        );
        let Complete::Found(verified) = Complete::from(Incomplete::verify(&system, point)) else {
            panic!("planted point must verify");
        };
        assert_eq!(verified.point(), &point);
    }

    #[test]
    fn exhausting_one_slice_cannot_certify_absence() {
        let system = [MultivariatePolynomial::<2, F>::parse("x*y - 6", ["x", "y"]).unwrap()];
        assert!(satisfies(&system, &[F::new(2), F::new(3)]));
        let slice = Specialization::new(&[(0, F::new(0))]).unwrap();
        let (result, _) = solve_slice(
            &system,
            &slice,
            &PlannedSolveOptions::default(),
            &mut StdRng::seed_from_u64(2),
        );
        let attempt = Incomplete::from_slice(&system, result.unwrap());
        assert_eq!(
            Complete::from(attempt),
            Complete::Unknown(Stop::BoundReached)
        );
    }
}
