//! `F4Pairs`: which critical pairs reach a matrix, in what order, and how many at once.

use crate::grobner::{
    f4::hilbert_driven::HilbertSelection,
    pairs::{PairCriteria, PairSchedule},
};

/// Whether symbolic preprocessing keeps a repeated pair multiple (#831).
///
/// Two pairs in one batch often share a half: `(i, j)` and `(i, k)` with equal lcms both seed the
/// row `(lcm / lm(g_i)) * g_i`. The two seeds are the same polynomial, so the second adds nothing
/// to the row space the batch reduces, and the batch's candidates — fully reduced rows of that
/// space with new leading monomials — are unchanged. Both pairs' S-polynomials still lie in the
/// span: each is the difference of two retained rows. The test is on the exact
/// `(basis_index, multiplier)` identity, never on the leading monomial alone, so two different
/// elements with an equal lead are both kept.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PairMultiples {
    /// Seed both halves of every pair, repeats included. The pre-#831 behaviour.
    Every,

    /// Seed each distinct `(basis_index, multiplier)` once. Under benchlock at `9d3e45a7` (#841),
    /// Katsura-11 over 2^31−1 took 0.80x the F4 call serially and 0.91x on 16 workers, and MQ10
    /// 0.89–0.97x, mostly from forward elimination; small controls did not move.
    #[default]
    Distinct,
}

/// Which critical pairs reach a matrix, in what order, and how many at once.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct F4Pairs {
    /// Which criteria may discard a critical pair before a matrix is built. See [`PairCriteria`].
    pub criteria: PairCriteria,

    /// In what order the pairs of one degree are taken. See [`PairSchedule`].
    ///
    /// A schedule discards nothing, so this cannot change the basis — only which pairs share a
    /// matrix, and then only when [`Self::max_pairs_per_batch`] caps the batch.
    pub schedule: PairSchedule,

    /// Whether a Hilbert prediction may influence how many pairs a degree contributes to one
    /// batch. See [`HilbertSelection`].
    ///
    /// **Not a criterion, and not a completeness risk.** Neither limiting mode discards a pair:
    /// a capped batch leaves the rest pending, and a deferred degree's pairs are promoted back
    /// before the computation can end. A wrong prediction therefore costs batches and never the
    /// answer — which is asserted over the correctness corpus, because the prediction is wrong on
    /// exactly the systems this milestone is about. The exception is the research mode
    /// [`HilbertSelection::CertifiedZeros`], which drops pairs only once a Hilbert count has
    /// certified them as zeros.
    pub hilbert: HilbertSelection,

    /// Whether symbolic preprocessing seeds a repeated pair multiple once. See [`PairMultiples`].
    ///
    /// [`PairMultiples::Distinct`] at [`recommended`](Self::recommended);
    /// [`PairMultiples::Every`] at [`baseline`](Self::baseline).
    pub pair_multiples: PairMultiples,

    /// On a homogeneous input, truncate the degree loop once the leading ideal of the basis in
    /// hand covers every monomial of some degree (#2497).
    ///
    /// Exact, and not a prediction: when the Hilbert function of the leading ideal in hand is
    /// zero at a degree `D`, every pair of lcm degree above `D` reduces to zero (Lazard), so the
    /// pairs F4 would otherwise select there — one batch at `d_reg + 1`, on the rows #2431 read —
    /// can only reduce to zero. Pairs at degree `D` and below are still processed. On at
    /// [`recommended`](Self::recommended); off at [`baseline`](Self::baseline), where it is the
    /// comparison point for ablations. The stop itself is `hilbert_driven::HomogeneousStop`.
    pub homogeneous_stop: bool,

    /// The largest batch of critical pairs to reduce at once, or `None` for every pair at the
    /// lowest available degree.
    ///
    /// Capping the batch bounds the matrix, at the cost of the batching that makes F4 worthwhile.
    /// `Some(1)` degenerates to one S-polynomial per matrix, which is useful for testing and is
    /// otherwise a slow way to run Buchberger.
    pub max_pairs_per_batch: Option<usize>,

    /// Above 32 variables, whether the pair update reads the leading monomials as support lists
    /// (#1939). See [`PairQueue::with_sparse_leads`](crate::grobner::PairQueue::with_sparse_leads).
    ///
    /// Discards and selects exactly the pairs the full-width update does, so the basis cannot
    /// change. On at [`recommended`](Self::recommended) since #2244's guard read; off at
    /// [`baseline`](Self::baseline).
    pub sparse_leads: bool,

    /// #2754: where [`sparse_leads`](Self::sparse_leads) serves under Gebauer–Möller and the
    /// product criterion, pair a new element only with the elements whose lead no other lead
    /// divides (`G_min`), as Becker–Weispfenning's `UPDATE` does. See
    /// [`PairQueue::with_minimal_pairs`](crate::grobner::PairQueue::with_minimal_pairs).
    ///
    /// The same reduced basis; the pair set can differ in which partner an equal-lcm class keeps.
    /// On at [`recommended`](Self::recommended); off at [`baseline`](Self::baseline).
    pub minimal_pairs: bool,
}

impl F4Pairs {
    /// This group at [`F4Options::baseline`].
    ///
    /// [`F4Options::baseline`]: crate::grobner::F4Options::baseline
    pub fn baseline() -> Self {
        Self {
            criteria: PairCriteria::PRODUCT_ONLY,
            schedule: PairSchedule::DegreeThenLcm,
            hilbert: HilbertSelection::Off,
            pair_multiples: PairMultiples::Every,
            homogeneous_stop: false,
            max_pairs_per_batch: None,
            sparse_leads: false,
            minimal_pairs: false,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            criteria: PairCriteria::ALL,
            pair_multiples: PairMultiples::Distinct,
            homogeneous_stop: true,
            sparse_leads: true,
            minimal_pairs: true,
            ..Self::baseline()
        }
    }
}

impl Default for F4Pairs {
    /// [`recommended`](Self::recommended).
    fn default() -> Self {
        Self::recommended()
    }
}
