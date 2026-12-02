//! `F4Diagnostics`: what a run measures about itself, all off at every preset.

/// What a run measures about itself, all off at every preset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Diagnostics {
    /// Record how long each stage of each batch took, into [`F4Statistics::stages`].
    ///
    /// Off by default, and the only reason it is a flag rather than always on: the shipping path
    /// should contain no timing at all. When it is set, the clock is read four times per *batch* —
    /// not per row or per row operation — so it attributes cost at a granularity that does not
    /// distort what it measures.
    ///
    /// [`F4Statistics::stages`]: crate::grobner::F4Statistics::stages
    pub measure_stages: bool,

    /// Replay every divisibility test in symbolic preprocessing against a 32-bit divisor mask,
    /// and count what the mask would have decided (#331).
    ///
    /// Measurement only: the mask is consulted **after** the answer is known and cannot reach the
    /// return value, so a run with this set returns the same basis bit for bit. What it costs is a
    /// second walk of the basis per divisor lookup, so the durations from such a run are not
    /// quotable — the counters are exact and machine-independent, which is the trade
    /// [`Self::count_interreduction`] already makes.
    ///
    /// Three counters come back on [`F4Statistics`]: the tests performed, how many answered
    /// negative, and how many of *those* a mask with input-calibrated thresholds would have settled
    /// without an exponent comparison. The third over the first is the figure that decides whether
    /// a divmask is worth putting on every monomial; see `crate::grobner::f4::divmask`.
    ///
    /// [`F4Statistics`]: crate::grobner::F4Statistics
    pub measure_divmask: bool,

    /// Count the operations final interreduction's reductions perform, into
    /// [`F4Statistics::interreduction`].
    ///
    /// Separate from [`Self::measure_stages`] because the two have incomparable costs. That flag
    /// reads a clock four times a batch; this one increments a counter **once per reducer per term
    /// popped**, which is the innermost loop in F4, and it was measured at **36%** on
    /// `mq-random-10` where `measure_stages` costs 3.8%–11.5%.
    ///
    /// So a run cannot report both a trustworthy stage split and these counters, and the two are
    /// taken by separate runs. The counters are exact and machine-independent, which is what makes
    /// a slower run an acceptable price for them; the durations from such a run are not quotable.
    ///
    /// Setting this implies the split that `measure_stages` records, so it does not need both.
    ///
    /// [`F4Statistics::interreduction`]: crate::grobner::F4Statistics::interreduction
    pub count_interreduction: bool,

    /// Break the work down by the degree it was done at, into
    /// [`F4Statistics::degrees`].
    ///
    /// Off by default, and a flag for the same reason [`Self::measure_stages`] is: the shipping
    /// path should contain no profiling. What it costs when on is a map insertion per batch and one
    /// scan of each matrix's column vector — per *batch*, not per row — so it does not distort the
    /// measurement it takes. The rank attribution the profile is built on is free either way, since
    /// it is arithmetic on counters the elimination already returns.
    ///
    /// [`F4Statistics::degrees`]: crate::grobner::F4Statistics::degrees
    pub profile_degrees: bool,
}

impl F4Diagnostics {
    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            measure_stages: false,
            measure_divmask: false,
            count_interreduction: false,
            profile_degrees: false,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self::baseline()
    }
}

impl Default for F4Diagnostics {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
