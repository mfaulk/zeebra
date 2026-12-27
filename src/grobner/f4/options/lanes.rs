//! `F4Lanes`: which delayed-reduction lanes ([`crate::linalg::lane`]) elimination may run in.

use crate::grobner::sigf4::SignatureTuning;

/// Which delayed-reduction lanes ([`crate::linalg::lane`]) elimination may run in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Lanes {
    /// #1183: run a structured batch's serial forward pass in the 31-bit lane
    /// ([`crate::linalg::lane`]) when the field is a prime between
    /// [`crate::linalg::lane::MAX_LANE_PRIME`] and 2^31 and the backend is [`Backend::Adaptive`],
    /// whose echelon form the lane reproduces entry for entry. Worker passes and the
    /// Faugère–Lachartre order are unchanged. The signature engine's lane is
    /// [`prime31_lane`](crate::grobner::sigf4::SignatureTuning::prime31_lane).
    ///
    /// Forced on every batch it costs Noon-6 and Noon-8 7–9% at one worker
    /// (`research/1273-lane31-default/`); [`forward_lane_min_reuse`](Self::forward_lane_min_reuse)
    /// is its per-batch rule (#1308). On at [`recommended`](Self::recommended) since M46's pinned
    /// read (`docs/research/m46-r-rules.md`), off at [`baseline`](Self::baseline).
    ///
    /// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
    pub prime31_lane: bool,

    /// #1409: run a structured batch's serial forward pass in the 64-bit lane (`u128` cells, one
    /// reduction per column; see [`crate::linalg::lane`]) when the field offers it, a prime from
    /// 2^32 up such as Goldilocks, and the backend is [`Backend::Adaptive`]. The echelon form is
    /// the same entry for entry. On at [`recommended`](Self::recommended) since M46's pinned read
    /// (`docs/research/m46-r-rules.md`), off at [`baseline`](Self::baseline).
    ///
    /// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
    pub prime64_lane: bool,

    /// #1817: run a structured batch's serial forward pass in the 9-limb lane (72-byte cells, one
    /// reduction per cell read; see [`crate::linalg::lane::wide`]) when the field is offered one
    /// ([`WideLane::offered`](crate::linalg::lane::wide::WideLane::offered)), a 4-limb Montgomery
    /// prime field with a modulus from 2^192 such as BN254's and BLS12-381's scalar fields, and
    /// the backend is [`Backend::Adaptive`]. The echelon form is the same entry for entry. Worker
    /// passes and the Faugère–Lachartre order are unchanged. The signature engine's switch is
    /// [`wide_lane`](crate::grobner::sigf4::SignatureTuning::wide_lane). Off at every preset.
    ///
    /// [`Backend::Adaptive`]: crate::linalg::echelon::Backend::Adaptive
    pub wide_lane: bool,

    /// #1308: with [`prime31_lane`](Self::prime31_lane), [`prime64_lane`](Self::prime64_lane) or
    /// [`wide_lane`](Self::wide_lane) set, a batch's serial forward pass takes the lane only when the batch before it did at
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
    /// On at every preset, under the reuse rule of
    /// [`SignatureTuning::small_prime_lane_min_reuse`](crate::grobner::sigf4::SignatureTuning::small_prime_lane_min_reuse);
    /// the presets follow
    /// [`SMALL_PRIME_LANE_BY_DEFAULT`](crate::grobner::sigf4::SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT)
    /// (#1843).
    ///
    /// [`GradedEngine::Adaptive`]: crate::grobner::GradedEngine::Adaptive
    pub small_prime_lane: bool,

    /// #1123: the signature engine uses either lane only on a batch with at least this many matrix
    /// entries, targets and reducers together; smaller batches stay on the field route. `0`
    /// admits every batch. Passed to `SigF4Options::lane_min_entries` under Adaptive.
    pub min_entries: usize,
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
            wide_lane: false,
            forward_lane_min_reuse: Self::FORWARD_LANE_MIN_REUSE,
            small_prime_lane: SignatureTuning::small_prime_lane_defaults(
                SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT,
            )
            .0,
            min_entries: 0,
        }
    }

    /// #1817: whether a batch's serial forward pass may take the 9-limb lane:
    /// [`wide_lane`](Self::wide_lane) under [`forward_lane_min_reuse`](Self::forward_lane_min_reuse)'s
    /// rule, given the batch before's row operations and rows.
    pub(crate) fn forward_wide(&self, previous: Option<(usize, usize)>) -> bool {
        self.wide_lane
            && match previous {
                None => self.forward_lane_min_reuse == 0,
                Some((operations, rows)) => {
                    operations >= self.forward_lane_min_reuse.saturating_mul(rows)
                }
            }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            prime31_lane: true,
            prime64_lane: true,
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
