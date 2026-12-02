//! `F4Verification`: the independent check of the result, and the opt-in Monte Carlo mode.

use std::time::Duration;

use crate::grobner::f4::monte_carlo::MonteCarloZeros;

/// The independent check of the result, and the opt-in Monte Carlo mode.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Verification {
    /// Check the returned basis independently before returning it.
    ///
    /// Off by default: the algorithm's completeness does not rest on it, and the check is
    /// `|G|²/2` normal forms. On when a caller wants the plan's §8.3 establishment of the result
    /// rather than an inference from the strategy having run — and whenever a measurement needs
    /// §8.5's total-including-the-check figure. A failed check is
    /// [`F4Error::CertificationFailed`], never a returned basis.
    ///
    /// [`F4Limits::max_wall_time`] does not bound the check; [`Self::max_certify_time`] does.
    ///
    /// [`F4Error::CertificationFailed`]: crate::grobner::F4Error::CertificationFailed
    /// [`F4Limits::max_wall_time`]: crate::grobner::F4Limits::max_wall_time
    pub certify: bool,

    /// The most wall time [`Self::certify`]'s check may take, or `None` for no limit.
    ///
    /// The certificate's own budget, separate from [`F4Limits::max_wall_time`]: its clock starts
    /// when the check does, so verification time is never charged to the computation's budget, nor
    /// the computation's to the check's. Checked before every normal form on every worker, so a
    /// stop overshoots by at most one reduction per worker. Running out is
    /// [`F4Error::CertificationTimeBudgetExceeded`], which carries how far the check got and is
    /// never a rejection. Ignored unless [`Self::certify`] is set.
    ///
    /// [`F4Error::CertificationTimeBudgetExceeded`]: crate::grobner::F4Error::CertificationTimeBudgetExceeded
    /// [`F4Limits::max_wall_time`]: crate::grobner::F4Limits::max_wall_time
    pub max_certify_time: Option<Duration>,

    /// #1184's opt-in Monte Carlo zero skipping on conventional F4. See [`MonteCarloZeros`].
    ///
    /// `None` at every preset. Only [`f4_monte_carlo`] accepts `Some`; the exact entry points
    /// refuse it with [`F4Error::InvalidOptions`], so a probabilistic basis is never returned where
    /// an exact one is promised.
    ///
    /// [`F4Error::InvalidOptions`]: crate::grobner::F4Error::InvalidOptions
    /// [`MonteCarloZeros`]: crate::grobner::MonteCarloZeros
    /// [`f4_monte_carlo`]: crate::grobner::f4::f4_monte_carlo
    pub monte_carlo: Option<MonteCarloZeros>,
}

impl F4Verification {
    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            certify: false,
            max_certify_time: None,
            monte_carlo: None,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self::baseline()
    }
}

impl Default for F4Verification {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
