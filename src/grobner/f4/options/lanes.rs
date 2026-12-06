//! `F4Lanes`: which delayed-reduction lanes ([`crate::linalg::lane`]) elimination may run in.

/// Which delayed-reduction lanes ([`crate::linalg::lane`]) elimination may run in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Lanes {
    /// #1183: run a structured batch's serial forward pass in the 31-bit lane
    /// ([`crate::linalg::lane`]) when the field is a prime between
    /// [`crate::linalg::lane::MAX_LANE_PRIME`] and 2^31 and the backend is [`Backend::Adaptive`],
    /// whose echelon form the lane reproduces entry for entry. Worker passes and the
    /// Faugère–Lachartre order are unchanged. The signature engine's lane is
    /// [`signature_prime31_lane`](Self::signature_prime31_lane).
    ///
    /// Off at every preset: forced on, it costs Noon-6 and Noon-8 7–9% at one worker
    /// (`research/1273-lane31-default/`). [`forward_lane_min_reuse`](Self::forward_lane_min_reuse)
    /// is its per-batch rule (#1308), whose bench-host read is open.
    ///
    /// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
    pub prime31_lane: bool,

    /// #1409: run a structured batch's serial forward pass in the 64-bit lane (`u128` cells, one
    /// reduction per column; see [`crate::linalg::lane`]) when the field offers it, a prime from
    /// 2^32 up such as Goldilocks, and the backend is [`Backend::Adaptive`]. The echelon form is
    /// the same entry for entry. Off at every preset.
    ///
    /// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
    pub prime64_lane: bool,

    /// #1308: with [`prime31_lane`](Self::prime31_lane) or [`prime64_lane`](Self::prime64_lane)
    /// set, a batch's serial forward pass takes the lane only when the batch before it did at
    /// least this many row operations per matrix row. A run's first batch then never does.
    /// Putting pivots in lane form is a pass over them, which only rows that are reduced many
    /// times repay: Noon does a few operations per row, Katsura and dense MQ hundreds. `0` admits
    /// every batch.
    pub forward_lane_min_reuse: usize,

    /// #945, #1123: under [`GradedEngine::Adaptive`], set `SigF4Options::small_prime_lane` on the
    /// signature engine the dispatcher runs: its batches reduce in `u32` delayed-reduction lanes
    /// when the field is a prime at most [`crate::linalg::lane::MAX_LANE_PRIME`]. Conventional F4
    /// does not read it.
    ///
    /// Off at every preset.
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub small_prime_lane: bool,

    /// #1123: the signature engine uses either lane only on a batch with at least this many matrix
    /// entries, targets and reducers together; smaller batches stay on the field route. `0`
    /// admits every batch. Passed to `SigF4Options::lane_min_entries` under Adaptive.
    pub min_entries: usize,

    /// #1273: under [`GradedEngine::Adaptive`], set `SigF4Options::prime31_lane` on the signature
    /// engine the dispatcher runs, for a prime between [`crate::linalg::lane::MAX_LANE_PRIME`] and
    /// 2^31. Each batch takes the lane or not by the engine's reuse rule
    /// (`SigF4Options::prime31_lane_min_reuse`), and the basis is unchanged. Conventional F4
    /// ignores it.
    ///
    /// On at [`recommended`](Self::recommended); off at [`baseline`](Self::baseline).
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub signature_prime31_lane: bool,

    /// #1408: under [`GradedEngine::Adaptive`], set `SigF4Options::prime64_lane` on the signature
    /// engine the dispatcher runs, for a prime from 2^32 up whose field offers the 64-bit lane
    /// (`u128` cells; see [`crate::linalg::lane`]). Each batch takes the lane or not by the
    /// engine's reuse rule (`SigF4Options::prime64_lane_min_reuse`), and the basis is unchanged.
    /// Conventional F4 ignores it.
    ///
    /// Off at every preset.
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub signature_prime64_lane: bool,

    /// #1607: under [`GradedEngine::Adaptive`], set `SigF4Options::band` on the signature engine
    /// the dispatcher runs: a batch in the 31-bit lane reduces its targets four to a sweep at one
    /// worker. The basis and every counter are unchanged. Conventional F4 ignores it.
    ///
    /// On at [`recommended`](Self::recommended), the default, since #1610; off at
    /// [`baseline`](Self::baseline).
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub signature_band: bool,

    /// #1641: under [`GradedEngine::Adaptive`], set `SigF4Options::band_cascade` on the signature
    /// engine the dispatcher runs: above one worker, where that engine takes its parallel cascade,
    /// a claim is four adjacent targets swept together. Needs
    /// [`signature_band`](Self::signature_band). The basis and every counter are unchanged.
    /// Conventional F4 ignores it.
    ///
    /// On at [`F4Options::recommended`], off at [`F4Options::baseline`].
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub signature_band_cascade: bool,

    /// #1655: under [`GradedEngine::Adaptive`], set `SigF4Options::interreduction_team` on the
    /// signature engine the dispatcher runs: its final interreduction sweeps the minimal elements
    /// on the call's workers. The basis and every counter are unchanged. Conventional F4 ignores
    /// it.
    ///
    /// On at [`F4Options::recommended`], off at [`F4Options::baseline`].
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub signature_interreduction_team: bool,
}

impl F4Lanes {
    /// [`forward_lane_min_reuse`](Self::forward_lane_min_reuse) at every preset (#1308).
    pub const FORWARD_LANE_MIN_REUSE: usize = 40;

    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            prime31_lane: false,
            prime64_lane: false,
            forward_lane_min_reuse: Self::FORWARD_LANE_MIN_REUSE,
            small_prime_lane: false,
            min_entries: 0,
            signature_prime31_lane: false,
            signature_prime64_lane: false,
            signature_band: false,
            signature_band_cascade: false,
            signature_interreduction_team: false,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            // #1273: see `research/1273-lane31-default/`.
            signature_prime31_lane: true,
            // #1610: see `docs/research/m39-b-band.md` and `research/1610-m39-integration/`.
            signature_band: true,
            // #1641: see `docs/research/1641-cascade-band.md`.
            signature_band_cascade: true,
            // #1655: see `docs/research/m40-n-interreduction-team.md`.
            signature_interreduction_team: true,
            ..Self::baseline()
        }
    }
}

impl Default for F4Lanes {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
