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

/// The order a structured batch's elimination does its passes in (#816).
///
/// Both orders produce the same candidate rows, coefficient for coefficient, when batch rows are
/// reduced: those are the reduced row echelon form of one row space restricted to the columns no
/// reducer leads, which is unique. They differ in how much work reaching it takes.
///
/// Applies under [`ReductionStrategy::Structured`] only, and only to the generic route: a
/// characteristic-two batch the packed route takes is unaffected (see [`Gf2Elimination`]).
///
/// [`Gf2Elimination`]: crate::grobner::Gf2Elimination
/// [`ReductionStrategy::Structured`]: crate::grobner::ReductionStrategy::Structured
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BatchOrder {
    /// Head-reduce each pair row against reducer and discovered pivots in one forward pass, then
    /// clear pivot columns from the candidates. A pair row that becomes a pivot keeps its entries
    /// in reducer columns right of its lead, and every later row it reduces inherits them.
    #[default]
    Forward,

    /// Sweep every pair row against the whole reducer block first, giving
    /// `D' = D - C A^-1 B` on the columns no reducer leads, then eliminate `D'` alone.
    ///
    /// Pair rows never meet each other until every reducer column is gone, so pair-against-pair
    /// work is confined to the columns of `D'` and the backward pass never touches a reducer
    /// column. Both passes take workers under [`ParallelForward`], behind the forward order's
    /// gate. Opt-in: 1.23-1.28x the 16-worker forward order on `katsura-11` but 0.94-0.98x on
    /// `cyclic-7` (`docs/research/residual-split.md` §8).
    ///
    /// [`ParallelForward`]: crate::grobner::ParallelForward
    FaugereLachartre,
}

impl BatchOrder {
    /// Every order, for tests and measurements that sweep them.
    pub const ALL: [Self; 2] = [Self::Forward, Self::FaugereLachartre];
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

    /// The order a structured batch's elimination runs its passes in. See [`BatchOrder`].
    ///
    /// [`BatchOrder::Forward`] at both [`baseline`](Self::baseline) and
    /// [`recommended`](Self::recommended).
    pub batch_order: BatchOrder,

    /// Whether symbolic preprocessing seeds a repeated pair multiple once. See [`PairMultiples`].
    ///
    /// [`PairMultiples::Distinct`] at [`recommended`](Self::recommended);
    /// [`PairMultiples::Every`] at [`baseline`](Self::baseline).
    pub pair_multiples: PairMultiples,

    /// The largest batch of critical pairs to reduce at once, or `None` for every pair at the
    /// lowest available degree.
    ///
    /// Capping the batch bounds the matrix, at the cost of the batching that makes F4 worthwhile.
    /// `Some(1)` degenerates to one S-polynomial per matrix, which is useful for testing and is
    /// otherwise a slow way to run Buchberger.
    pub max_pairs_per_batch: Option<usize>,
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
            batch_order: BatchOrder::Forward,
            pair_multiples: PairMultiples::Every,
            max_pairs_per_batch: None,
        }
    }

    /// This group at [`F4Options::recommended`].
    ///
    /// [`F4Options::recommended`]: crate::grobner::F4Options::recommended
    pub fn recommended() -> Self {
        Self {
            criteria: PairCriteria::ALL,
            pair_multiples: PairMultiples::Distinct,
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
