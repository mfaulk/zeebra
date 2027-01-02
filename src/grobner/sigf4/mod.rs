//! Signature-compatible F4 (#857, RFC `docs/research/signature-f4-rfc.md` design 1), the default
//! graded engine: batched F4-RB under Schreyer shifted signatures, sig-lead-ratio rewriting, Koszul
//! and zero-row syzygies plus the product criterion, regular elimination, then interreduction.
//! [`dispatch`] routes [`crate::grobner::f4_signature`] and the default graded route here.
//!
//! Correctness rests on Lairez Thm 62 (Algorithm 8): every row is reduced only by rows of strictly
//! smaller signature, a batch's rows are processed in increasing signature order, and its results
//! join the basis only after the batch. The reduced basis is unique, so the output must equal
//! [`crate::grobner::f4()`]'s coefficient for coefficient. Under graded-lex a run may instead
//! end in conventional F4 over its elements (#1140, `lead_ideal.rs`), which returns the same
//! basis because the elements lie in the input ideal.
//!
//! The crate re-exports the entry points and option types. `research-sigf4` makes this module
//! public and compiles its research knobs; the census and replay submodules have features of
//! their own.

#[cfg(feature = "research-adjacent")]
pub mod adjacent;
mod batch;
#[cfg(test)]
mod capacity_tests;
pub mod capture;
#[cfg(feature = "research-sigf4")]
pub mod carry;
#[cfg(test)]
mod cascade_tests;
#[cfg(feature = "research-cell-depth")]
pub mod cell_depth;
mod claim;
#[cfg(test)]
mod keep_unreached_tests;
#[cfg(feature = "research-promotion-reach")]
pub mod promotion_reach;
#[cfg(test)]
mod ranked_tests;
#[cfg(feature = "research-symbolic-rounds")]
pub mod round_clock;
// Keep the harness's public path and its test-only configuration (#1886).
#[cfg(feature = "research-sigf4")]
#[path = "../external/signature_corpus.rs"]
pub mod corpus;
#[cfg(all(test, feature = "external-runners", not(feature = "research-sigf4")))]
#[path = "../external/signature_corpus.rs"]
mod corpus;
pub mod dispatch;
pub use batch::{SignatureAttempt, SignatureBatch, SignatureBatchObserver};
mod engine;
#[cfg(test)]
#[path = "tests/equality_corpus.rs"]
mod equality_corpus;
#[cfg(feature = "research-sigf4")]
pub mod handover;
#[cfg(feature = "research-run-test")]
pub mod row_sketch;
#[cfg(feature = "research-run-test")]
pub mod run_test;
pub mod signature;
pub mod sketch;
#[cfg(test)]
mod stage_tests;
mod stages;
mod step_wall;
mod symbolic_team;
mod table;
#[cfg(test)]
mod tests;

use std::time::Duration;

pub use engine::checkpoint::{
    sig_f4_checkpointed, sig_f4_resumable, SigF4Checkpoint, SigF4ResumableError, SigF4Resumed,
};
pub use stages::SignatureStages;

#[cfg(any(test, feature = "research-sigf4"))]
use crate::grobner::column_basis::ColumnBasis;
use crate::{
    fields::KnownOrder,
    grobner::{
        f4::{F4Error, F4Limits, F4Options, F4Parallel, ParallelForward, ParallelSymbolic},
        randomized_output_check, OutputCheckOutcome, ProbabilisticBasis, ProbabilisticGuarantee,
        ProbabilisticRoute,
    },
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

/// Signature-engine tuning independent of budgets and worker selection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SignatureTuning {
    /// Assert the signature discipline on every row operation and re-verify each new element's
    /// signature invariants. Expensive; for tests.
    pub check_signatures: bool,
    /// Accept `GradedLexicographic`. Off by default: on non-trivial systems the engine there
    /// exhausts memory past every budget but wall time, or runs far slower than conventional F4
    /// (#961), and the dispatcher never routes it there. A refusal is
    /// [`SigF4Error::Unsupported`]. Set it only to study #961 or on systems known to be small.
    pub allow_graded_lex: bool,
    /// #1850: send a bilinear input with more generators than variables, whose generators each
    /// hold a part of the variables ([`DispatchFeatures::partial_bilinear`](dispatch::DispatchFeatures::partial_bilinear)) to
    /// the shipping F4 ([`ShippingReason::Bilinear`](dispatch::ShippingReason::Bilinear)). On
    /// overdetermined Kipnis-Shamir MinRank the signature engine ran 5-370 times slower than
    /// conventional F4; on the seeded bilinear family, which the rule leaves alone, it ran up to
    /// 11 times faster. The basis is unchanged. On by default since M45's pinned read
    /// (`docs/research/m45-s-dispatch.md`).
    pub bilinear_conventional: bool,
    /// #1858: send a bilinear input of at least 14 variables with sparse degree-two parts and at
    /// least 6/5 generators a variable
    /// ([`DispatchFeatures::sparse_bilinear`](dispatch::DispatchFeatures::sparse_bilinear))
    /// to the shipping F4
    /// ([`ShippingReason::SparseBilinear`](dispatch::ShippingReason::SparseBilinear)).
    /// On the seeded bilinear family of that shape conventional F4 ran up to 430 times faster
    /// than the signature route, which on some rows did not finish in 120 s. The basis is
    /// unchanged. Off by default (M42 freezes the defaults).
    pub sparse_bilinear_conventional: bool,
    /// #2459: [`sparse_bilinear_conventional`](Self::sparse_bilinear_conventional)'s rule from
    /// [`DispatchFeatures::SPARSE_BILINEAR_MIN_WORKERS`](dispatch::DispatchFeatures::SPARSE_BILINEAR_MIN_WORKERS)
    /// workers and at no count below
    /// ([`DispatchFeatures::sparse_bilinear_parallel`](dispatch::DispatchFeatures::sparse_bilinear_parallel)).
    /// The one cell M45's read lost under the unconditioned rule is a one-worker cell,
    /// `bilinear-7x7-s3-m17-d50` at 2.10 of the signature route, and the same row is the rule's
    /// from five workers (`docs/research/m46-r-rules.md`). The basis is unchanged. On by
    /// default since M46's pinned read, off at [`F4Options::baseline`](crate::grobner::F4Options::baseline).
    pub sparse_bilinear_parallel: bool,
    /// #1878: hold [`sparse_high_degree`](Self::sparse_high_degree)'s rule from degree 3
    /// ([`DispatchFeatures::sparse_cubic`](dispatch::DispatchFeatures::sparse_cubic)), sending a
    /// sparse cubic input to the shipping F4 at every worker count
    /// ([`ShippingReason::SparseCubic`](dispatch::ShippingReason::SparseCubic)). On Poseidon2 at
    /// KoalaBear, whose round equations are cubic, conventional F4 took the basis three times
    /// faster than the signature engine at eight workers and 1.5-1.9 times slower at one; on the
    /// coupled AIR chain the signature engine did not finish at any count. The basis is unchanged.
    /// On by default since #1895.
    pub sparse_cubic: bool,
    /// Narrow [`sparse_cubic`](Self::sparse_cubic) at one worker to inputs with a linear
    /// generator
    /// ([`DispatchFeatures::sparse_cubic_linear`](dispatch::DispatchFeatures::sparse_cubic_linear)).
    /// A sparse cubic input without one, which is Poseidon2 at KoalaBear's shape, then keeps the
    /// signature engine at one worker, where it took the basis 1.8 times faster than conventional
    /// F4; the coupled AIR chain, which has linear generators, still goes to the shipping F4 at
    /// every count. From two workers the rule is unchanged, and so is the basis. On by default
    /// since #1878 (`docs/research/m43-r-adoption.md`).
    pub sparse_cubic_linear: bool,
    /// #1140, graded-lex only: once a signature degree adds no new minimal lead, finish with
    /// conventional F4 over the elements at minimal leads and the inputs, instead of completing
    /// the signature basis. The basis is the same. On by default.
    pub lead_ideal_stop: bool,
    /// #1538: after a finished signature degree with work left, if the elements at minimal leads
    /// have pairwise coprime leads, reduce the inputs by them and stop once every input reduces to
    /// zero. Those elements are then a Gröbner basis of the input ideal, so the basis is the same.
    /// Checked only when a new minimal lead has arrived; the check's products are counted in
    /// [`SigF4Statistics::coprime_stop_products`]. Off by default (M42 freezes the defaults).
    pub coprime_stop: bool,
    /// #2459: a dispatch rule that sets [`coprime_stop`](Self::coprime_stop) for an input the
    /// dispatcher keeps on the signature route and that has more nonzero generators than
    /// appearing variables
    /// ([`DispatchFeatures::overdetermined`](dispatch::DispatchFeatures::overdetermined)), and
    /// for no other. A square system's check can only cost: M45's two rows over the bound with
    /// the unconditioned switch, Chandrasekhar-H 13 and Katsura-12, are square, and the stop has
    /// fired only on planted overdetermined input (`docs/research/m46-r-rules.md`). No effect
    /// under the forced signature engine, which reads no features. The basis is unchanged. On
    /// by default since M46's pinned read, off at
    /// [`F4Options::baseline`](crate::grobner::F4Options::baseline).
    pub coprime_stop_on_overdetermined: bool,
    /// #1183: reduce each batch in the 31-bit lane (`u32` values, `u64` cells; see
    /// [`crate::linalg::lane`]) when the field is a prime above
    /// [`crate::linalg::lane::MAX_LANE_PRIME`] and below 2^31; ignored otherwise. Every row is
    /// unchanged. Which batches take it is [`prime31_lane_min_reuse`](Self::prime31_lane_min_reuse)'s
    /// rule. On by default (#1273).
    pub prime31_lane: bool,
    /// #1273: the 31-bit lane's per-batch rule. A batch takes the lane when the batch before it
    /// predicts at least this many coefficient products per matrix entry and per worker: the
    /// earlier batch's products per entry and per target, times this batch's targets. Putting a
    /// batch in lane form costs one serial pass over its entries, which only reuse repays; Noon's
    /// batches spend about one product per entry and lose 10% of the run to the lane, and a team
    /// shares the products the pass repays. A run's first batch never takes it. `0` forces the
    /// lane on every batch. 4 by default.
    pub prime31_lane_min_reuse: u32,
    /// #1408: reduce each batch in the 64-bit lane (`u64` values, `u128` cells, one reduction per
    /// column; see [`crate::linalg::lane`]) when the field offers one, a prime from
    /// [`crate::linalg::lane::MIN_LANE64_PRIME`] = 2^32 up such as Goldilocks; ignored otherwise.
    /// Every row is unchanged. Which batches take it is
    /// [`prime64_lane_min_reuse`](Self::prime64_lane_min_reuse)'s rule. Off by default.
    pub prime64_lane: bool,
    /// #1408: the 64-bit lane's per-batch rule, read as
    /// [`prime31_lane_min_reuse`](Self::prime31_lane_min_reuse) is. `0` forces the lane on every
    /// batch. 4 by default.
    pub prime64_lane_min_reuse: u32,
    /// #1817: reduce each batch in the 9-limb lane (72-byte cells, one reduction per cell read;
    /// see [`crate::linalg::lane::wide`]) when the field is offered one
    /// ([`WideLane::offered`](crate::linalg::lane::wide::WideLane::offered)): a 4-limb Montgomery
    /// prime field with a modulus from 2^192 and a top limb under the lane's bound, such as
    /// BN254's and BLS12-381's scalar fields; ignored otherwise. The pivots stay field rows and
    /// only the working row changes, so every row, counter and basis is unchanged, on either
    /// cascade and at any [`workers`](SigF4Options::workers). The final interreduction stays in
    /// the field. Which batches take it is
    /// [`wide_lane_min_reuse`](Self::wide_lane_min_reuse)'s rule. Off by default.
    pub wide_lane: bool,
    /// #1817: the 9-limb lane's per-batch rule, read as
    /// [`prime31_lane_min_reuse`](Self::prime31_lane_min_reuse) is. The lane converts no row;
    /// what the rule keeps out is a batch with little reuse, whose working row is scanned at 72
    /// bytes a column for few products. `0` forces the lane on every batch. 4 by default.
    pub wide_lane_min_reuse: u32,
    /// #1843: the small-prime lane's per-batch rule ([`SigF4Options::small_prime_lane`]), read as
    /// [`prime31_lane_min_reuse`](Self::prime31_lane_min_reuse) is: a batch takes the lane only
    /// when the batch before it predicts at least this many coefficient products per matrix entry
    /// and per worker, so a run's first batch never does. `0` admits every batch the lane's other
    /// gate (`SigF4Options::lane_min_entries`) admits. Read only when the small-prime lane is on.
    /// [`SMALL_PRIME_LANE_MIN_REUSE`](Self::SMALL_PRIME_LANE_MIN_REUSE) (4) by default, following
    /// [`SMALL_PRIME_LANE_BY_DEFAULT`](Self::SMALL_PRIME_LANE_BY_DEFAULT).
    pub small_prime_lane_min_reuse: u32,
    /// #1407: on a batch that reduces in the field (no lane), find each row's nonzero columns by
    /// scanning its cells and not by marking a touched word per coefficient product. Every row is
    /// unchanged. A batch scans when the batch before it spent at least one product per four
    /// columns on each target; Noon's wide, sparse batches do not, and keep the touched words.
    /// A run's first batch never scans. On by default.
    pub column_scan: bool,
    /// #1434: answer the reducer search from an index over the basis's leads when a column has
    /// many elements left to scan. The reducer chosen is the scan's, so every batch is unchanged.
    /// Off, the search scans every element added since the column's cached search. On by default.
    pub lead_index: bool,
    /// #1240: hold each signature-basis term as its run-wide monomial-table id and its
    /// coefficient, in place of the monomial, coefficient and additive hash. Every batch and basis
    /// is unchanged. On by default (`docs/research/m37-id-terms-default.md`); off restores the
    /// full terms, which #933's symbolic replay needs.
    pub id_terms: bool,
    /// #1415: hold a batch's reducer row as its columns and a reference to its basis element's
    /// coefficients, in place of a `(column, coefficient)` copy of every term; a batch that
    /// reduces in a lane builds each lane row without first holding the whole block as field
    /// rows. Every batch, counter and basis is unchanged, and the live budget still charges a
    /// row at its field form. Needs [`id_terms`](Self::id_terms), whose coefficients are an
    /// array of their own; without it the switch does nothing. On by default
    /// (`docs/research/m37-reducer-row-coefficients.md`).
    pub shared_coefficients: bool,
    /// #1595: a sparse reducer row in the 31-bit lane holds its columns, in two bytes each when
    /// the batch has at most 2^16 columns, and reads its basis element's coefficients, in place of
    /// a `u32` column and value per entry. Every batch, counter and basis is unchanged. Needs
    /// [`shared_coefficients`](Self::shared_coefficients). Off by default
    /// (`docs/research/shared-lane-reducers.md`).
    pub shared_lane_reducers: bool,
    /// #1571, #1840: run the column-space final interreduction's sweep in a narrow lane when the
    /// field offers one: the small lane (`u16` values, `u32` cells) at a prime up to
    /// [`crate::linalg::lane::MAX_LANE_PRIME`], the 31-bit lane (`u32` values, `u64` cells) above
    /// it and below 2^31; ignored otherwise. Independent of
    /// [`small_prime_lane`](SigF4Options::small_prime_lane), which is the batches'. The reduced
    /// basis and every counter are unchanged. Off by default.
    pub interreduction_lane: bool,
    /// #1949: when [`interreduction_lane`](Self::interreduction_lane) is enabled, require this
    /// many nonzeros per column on average before packing the small-prime sweep. Zero (default)
    /// admits every matrix. The 31-bit sweep and the elimination batches ignore this setting.
    pub interreduction_lane_min_column_entries: usize,
    /// #2459: take the interreduction sweep's lane, either one, only for a matrix at least
    /// [`INTERREDUCTION_LANE_MIN_FILL_PERCENT`](Self::INTERREDUCTION_LANE_MIN_FILL_PERCENT) full,
    /// with [`interreduction_lane`](Self::interreduction_lane) itself left off.
    /// [`interreduction_lane_min_column_entries`](Self::interreduction_lane_min_column_entries)
    /// gates the small lane alone, so at a 31-bit prime such as BabyBear the lane ran on Noon's
    /// sparse matrix whatever the gate, which is the row that blocked it in M45
    /// (`docs/research/m46-r-rules.md`). The reduced basis and every counter are unchanged. On
    /// by default since M46's pinned read, off at
    /// [`F4Options::baseline`](crate::grobner::F4Options::baseline).
    pub interreduction_lane_by_occupancy: bool,
    /// #1655: sweep the column-space final interreduction's minimal elements on
    /// [`workers`](SigF4Options::workers) threads, and build each reduced element there. No element's
    /// sweep reads another's result, so the reduced basis and every counter are unchanged; the
    /// matrix is freed between blocks of elements, not after each. Ignored at one worker and for
    /// a field that cannot cross threads. On by default (`docs/research/m40-n-interreduction-team.md`).
    pub interreduction_team: bool,
    /// #1806: run each new element's pair loop on [`workers`](SigF4Options::workers) threads
    /// against the syzygy store as a block of elements began, then settle on the calling thread,
    /// in order, the pairs that store did not answer. Entries a block's inserts drop are marked
    /// and removed once the block ends (#1874). The queue, the store, every batch and the basis
    /// are the serial loop's, and so is every count but the lengths of the store's scans. Ignored
    /// at one worker. On by default (`docs/research/m43-k-adoption.md`).
    pub pairs_team: bool,
    /// #1607: reduce a batch's targets four to a sweep against each pivot read, where the
    /// batch reduces in the 31-bit lane ([`prime31_lane`](Self::prime31_lane)) and at least
    /// [`band_min_sparse_percent`](Self::band_min_sparse_percent) of its reducer block's
    /// entries are in rows stored sparse. Each target takes the row operations it takes
    /// alone, so every batch, counter and basis is unchanged: at one worker the serial pass is
    /// swept, and with more, design 2's pass against the reducer block. Ignored under
    /// [`parallel_cascade`](SigF4Options::parallel_cascade) and [`sketch_zeros`](SigF4Options::sketch_zeros).
    /// On by default since #1610 (`docs/research/m39-b-band.md`).
    pub band: bool,
    /// #1607: the share of a reducer block's entries, in percent, that must be in rows stored
    /// sparse for [`band`](Self::band) to sweep the batch. `0`, the default since #2772, sweeps
    /// every lane batch: the band reads each dense pivot entry once for four targets, which cut
    /// elimination 1.6x on dense MQ-14 at BabyBear (`docs/research/m49-d-dense-band.md`). It was
    /// 50 from #1607 to 0.13.0.
    pub band_min_sparse_percent: u32,
    /// #1641: carry [`band`](Self::band) into [`parallel_cascade`](SigF4Options::parallel_cascade). A
    /// worker's claim is then four adjacent targets, swept together in both of the cascade's
    /// passes, on the batches `band` would sweep. Each target takes the row operations it takes
    /// alone, so every batch, counter and basis is unchanged. Needs `band`; a batch the cascade
    /// abandons at a promotion is redone as without it. On by default
    /// (`docs/research/1641-cascade-band.md`).
    pub band_cascade: bool,
    /// #2250: the targets in a [`band_cascade`](Self::band_cascade) claim, 4 or 8. Eight rows
    /// take one 64-byte cell per column, so a pivot entry's read-modify-write serves a whole cache
    /// line and each pivot row is read once per eight targets. Every batch, counter and basis is
    /// unchanged; the serial pass and phase A keep four. Any other value panics when a batch
    /// bands. Defaults to 4: eight read 0.950x on bilinear 8x8 at BabyBear, one pair, with no
    /// guard row read (`docs/research/2250-band-rows.md`).
    pub band_width: usize,
    /// #1649: under [`parallel_cascade`](SigF4Options::parallel_cascade), at a batch in which the serial
    /// pass promotes a reducer row (#961), reduce the promoted rows against the cascade's rows,
    /// in signature order, before giving the batch up. When none of them ends as an element the
    /// cascade's rows are the serial pass's and are kept; otherwise the batch is abandoned and
    /// redone on one thread, as without the switch. Every batch, counter and basis is unchanged.
    /// On by default (`docs/research/1649-keep-cascade.md`).
    pub keep_cascade: bool,
    /// #1918: under [`parallel_cascade`](SigF4Options::parallel_cascade), a batch given up at a
    /// promotion (#961) keeps the cascade's rows that no promotion reaches, and the serial pass
    /// that redoes it reduces only the others. Going through the rows in signature order, a
    /// target is reduced again when the cascade applied to it a row the pass has reduced again,
    /// or when its cascade row has an entry at the lead of an element the pass has made of a
    /// promoted row or of a target reduced again; every other target is the cascade's row, which
    /// is the serial pass's (`docs/research/1918-keep-unreached.md` §2). Every batch's rows,
    /// every outcome counter and the basis are unchanged; product counts differ. The cascade
    /// records which earlier targets each row applied, one index per application. Under
    /// [`check_signatures`](Self::check_signatures) each kept row is also reduced and compared.
    /// Off by default.
    pub keep_unreached: bool,
    /// #2156: under [`parallel_cascade`](SigF4Options::parallel_cascade), give a batch with a
    /// promotion (#961) to no serial pass. When an element announces a lead whose reducer row the
    /// serial pass would promote, that row joins the cascade at its signature, and a free worker
    /// takes the least row available. Every batch's rows, every outcome counter and the basis are
    /// the serial pass's; product counts and the claim counters differ. Takes precedence over
    /// [`keep_cascade`](Self::keep_cascade) where both apply. Off by default: it read 1.18× the
    /// kept cascade on BabyBear Eco-14 at eight workers (`docs/research/2242-2244-default-flips.md`).
    /// That loss was phase A run unbanded and is removed (`docs/research/2242-ranked-phase-a.md`);
    /// the default waits on a pinned guard read.
    pub ranked_cascade: bool,
    /// #2277: a dispatch rule that sets [`ranked_cascade`](Self::ranked_cascade) for an input the
    /// dispatcher keeps on the signature route and whose
    /// [`DispatchFeatures::bilinear`](dispatch::DispatchFeatures::bilinear) holds, and for no
    /// other. On the seeded bilinear 4x12 row the ranked cascade took 0.52-0.64 of the kept
    /// cascade's wall, while its one blocking guard, BabyBear Eco-14, is not bilinear
    /// (`docs/research/m45-s-signature.md`). No effect under the forced signature engine, which
    /// reads no features. The basis is unchanged. On by default since M45's combined read
    /// (#2277): 0.569 and 0.524 of the kept cascade's call on the
    /// held-out BabyBear 4x12 row at 8 and 32 workers, nine pairs. Off in
    /// [`F4Options::baseline`](crate::grobner::F4Options::baseline).
    pub ranked_on_bilinear: bool,
    /// #1652: above one worker, build symbolic preprocessing's rounds on the team. Each round's
    /// reducer searches run on the calling thread in the serial order; its rows are read by the
    /// workers against the monomial table, and what the table cannot answer yet is looked up after
    /// each piece on one thread in row order (`docs/research/1653-round-table.md`), so every id,
    /// column, row, counter and basis is the serial stage's. At one worker, or without
    /// [`id_terms`](Self::id_terms), the stage is the serial one. On by default
    /// (`docs/research/1652-parallel-symbolic.md`).
    pub parallel_symbolic: bool,
    /// #1805, narrow is not small: an input in fewer than
    /// [`SIGNATURE_MIN_VARIABLES`](dispatch::SIGNATURE_MIN_VARIABLES) variables goes to the
    /// shipping F4 as [`ShippingReason::Small`](dispatch::ShippingReason::Small) only under
    /// [`SIGNATURE_SMALL_TEAM_TERMS`](dispatch::SIGNATURE_SMALL_TEAM_TERMS) terms. Every basis is
    /// unchanged. On by default
    /// (`docs/research/m42-r-row-sized-rules.md`).
    pub narrow_by_terms: bool,
    /// #1769, the dispatcher's rule for an attempt that is abandoned or lost: do not start the
    /// signature engine on a sparse input of high degree
    /// ([`DispatchFeatures::sparse_high_degree`](dispatch::DispatchFeatures::sparse_high_degree)),
    /// and run conventional F4 from the start
    /// ([`ShippingReason::SparseHighDegree`](dispatch::ShippingReason::SparseHighDegree)). The
    /// basis is unchanged. On by default
    /// (`docs/research/m42-r-row-sized-rules.md`).
    pub sparse_high_degree: bool,
    /// #1759: with a memory ceiling stated, a spent live share does not stop a signature batch.
    /// From there the batch reads the process's resident size as it runs and stops on
    /// [`ResourcePolicy::watched_resident_limit`](crate::grobner::ResourcePolicy::watched_resident_limit),
    /// and a batch may start up to
    /// [`watched_batch_limit`](crate::grobner::ResourcePolicy::watched_batch_limit). The
    /// dispatcher falls back from that stop as it does from a spent share. Without a ceiling it
    /// changes nothing. On by default
    /// (`docs/research/m42-r-row-sized-rules.md`).
    pub resident_live_share: bool,
}

impl SignatureTuning {
    /// #1843: whether the small-prime lane is on at every preset, under its reuse rule. On since
    /// M43 package L's pinned read (`docs/research/m43-l-adoption.md`).
    /// `SigF4Options::small_prime_lane`, `F4Lanes::small_prime_lane` and
    /// [`small_prime_lane_min_reuse`](Self::small_prime_lane_min_reuse) all default through
    /// [`small_prime_lane_defaults`](Self::small_prime_lane_defaults).
    pub const SMALL_PRIME_LANE_BY_DEFAULT: bool = true;

    /// #1843: the reuse threshold the small-prime lane ships under, #1273's frozen value.
    pub const SMALL_PRIME_LANE_MIN_REUSE: u32 = 4;

    /// #2459: the share of its cells, in percent, the interreduction matrix must fill for
    /// [`interreduction_lane_by_occupancy`](Self::interreduction_lane_by_occupancy) to take a
    /// lane. The rows the lane paid on are 59% to 69% full (dense MQ, MinRank) and the rows it
    /// cost on 2% to 3% (Noon); Katsura, where it does nothing either way, is 46% and stays out
    /// (`docs/research/m46-r-rules.md` §3).
    pub const INTERREDUCTION_LANE_MIN_FILL_PERCENT: usize = 50;

    /// The default of `small_prime_lane` and of
    /// [`small_prime_lane_min_reuse`](Self::small_prime_lane_min_reuse) when the lane is
    /// `admitted` by default: on under the rule, or off with the threshold at 0, where setting
    /// the lane alone forces it on every batch as it has since #945.
    pub const fn small_prime_lane_defaults(admitted: bool) -> (bool, u32) {
        if admitted {
            (true, Self::SMALL_PRIME_LANE_MIN_REUSE)
        } else {
            (false, 0)
        }
    }
}

impl Default for SignatureTuning {
    fn default() -> Self {
        Self {
            allow_graded_lex: false,
            band: true,
            band_cascade: true,
            band_width: 4,
            band_min_sparse_percent: 0,
            bilinear_conventional: true,
            sparse_bilinear_conventional: false,
            sparse_bilinear_parallel: true,
            check_signatures: false,
            column_scan: true,
            coprime_stop: false,
            coprime_stop_on_overdetermined: true,
            id_terms: true,
            interreduction_lane: false,
            interreduction_lane_min_column_entries: 0,
            interreduction_lane_by_occupancy: true,
            interreduction_team: true,
            pairs_team: true,
            keep_cascade: true,
            keep_unreached: false,
            ranked_cascade: false,
            ranked_on_bilinear: true,
            lead_ideal_stop: true,
            lead_index: true,
            shared_lane_reducers: false,
            parallel_symbolic: true,
            prime31_lane: true,
            prime31_lane_min_reuse: 4,
            prime64_lane: false,
            prime64_lane_min_reuse: 4,
            wide_lane: false,
            wide_lane_min_reuse: 4,
            resident_live_share: true,
            small_prime_lane_min_reuse: Self::small_prime_lane_defaults(
                Self::SMALL_PRIME_LANE_BY_DEFAULT,
            )
            .1,
            shared_coefficients: true,
            sparse_high_degree: true,
            sparse_cubic: true,
            sparse_cubic_linear: true,
            narrow_by_terms: true,
        }
    }
}

/// Feature-gated controls for research runs and tests.
#[cfg(any(test, feature = "research-sigf4"))]
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(feature = "research-adjacent"), derive(Default))]
pub struct SignatureResearch {
    /// #1076: end the run at a fixed signature degree and finish with conventional F4
    /// ([`carry`]). `None`, the default, runs the signature basis to completion.
    #[cfg(feature = "research-sigf4")]
    pub carry: Option<carry::Carry>,
    /// #1075: keep each batch's rows as run-wide monomial ids for the next batch, and count or
    /// serve the rows it repeats. Serial runs only.
    #[cfg(feature = "research-adjacent")]
    pub adjacent: adjacent::AdjacentMode,
    /// #1075: the flat modes' arena budget, in run-wide ids; rows past it are built and not kept.
    #[cfg(feature = "research-adjacent")]
    pub adjacent_budget: usize,
    /// #1296: census every serial batch's runs into [`SigF4Statistics::run_test`], testing with
    /// this many combinations ([`run_test::combinations`] of the characteristic). Reduces extra
    /// combinations and turns lanes off, so never on in a timed run.
    #[cfg(feature = "research-run-test")]
    pub run_test: Option<usize>,
    /// #1184 item 2: follow every serial batch with [`row_sketch`]'s per-row zero test and count
    /// what it rules and costs into [`SigF4Statistics::row_sketch`]. Turns lanes off, so never on
    /// in a timed run.
    #[cfg(feature = "research-run-test")]
    pub row_sketch: bool,
    #[cfg(test)]
    pub(crate) adversary: Option<claim::Adversary>,
    /// The column-space interreduction's live-entry budget in place of the one
    /// [`max_live_bytes`](SigF4Options::max_live_bytes) pays for (#1291): tests lower it to force the
    /// fallback, and #1272's diagnostic raised it (`sig_f4_study --interreduction-live-gib`).
    /// Public under `research-sigf4` as `reference_pairs` is.
    #[cfg(any(test, feature = "research-sigf4"))]
    #[doc(hidden)]
    pub interreduction_live_entries: Option<usize>,
    /// Create pairs and compare ratios as before #1185: the oracle the engine's pair bookkeeping is
    /// checked against, and the control arm of #1185's read (`m34_matrix --reference-pairs`).
    #[cfg(any(test, feature = "research-sigf4"))]
    #[doc(hidden)]
    pub reference_pairs: bool,
    /// #1309's fault injection: settle the `k`-th nonzero row of the serial pass (0-based, counted
    /// over the run in settlement order) as a zero row, as a false pass of a randomized zero test
    /// would. The row is dropped before any later target of its batch can use it as a pivot.
    /// Refused with [`parallel_cascade`](SigF4Options::parallel_cascade), whose batches settle elsewhere.
    #[cfg(any(test, feature = "research-sigf4"))]
    #[doc(hidden)]
    pub false_zero: Option<usize>,
}

#[cfg(feature = "research-adjacent")]
impl Default for SignatureResearch {
    fn default() -> Self {
        Self {
            #[cfg(feature = "research-sigf4")]
            carry: None,
            #[cfg(feature = "research-adjacent")]
            adjacent: adjacent::AdjacentMode::Off,
            #[cfg(feature = "research-adjacent")]
            adjacent_budget: adjacent::FLAT_BUDGET,
            #[cfg(feature = "research-run-test")]
            run_test: None,
            #[cfg(feature = "research-run-test")]
            row_sketch: false,
            #[cfg(test)]
            adversary: None,
            #[cfg(any(test, feature = "research-sigf4"))]
            interreduction_live_entries: None,
            #[cfg(any(test, feature = "research-sigf4"))]
            reference_pairs: false,
            #[cfg(any(test, feature = "research-sigf4"))]
            false_zero: None,
        }
    }
}

/// Budgets and checks for a direct call to the signature engine (RFC §6).
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct SigF4Options {
    /// Tuning shared with adaptive F4 dispatch.
    pub tuning: SignatureTuning,
    /// Cooperative wall budget, checked between batches, between the elements a batch adds
    /// (after the first batch), and inside interreduction.
    pub max_wall_time: Option<Duration>,
    /// Limit on the signature basis, which may outgrow the reduced basis (RS §B.4).
    pub max_basis_elements: Option<usize>,
    /// Rows per batch matrix, targets plus reducers.
    pub max_matrix_rows: usize,
    /// Columns per batch matrix.
    pub max_matrix_columns: usize,
    /// [`crate::grobner::F4Limits::memory_ceiling`]: the resident size is read before each batch
    /// and at the stop points of final interreduction.
    pub memory_ceiling: Option<usize>,
    /// Run [`crate::grobner::f4::certify_f4_output`] on the result, on `workers` threads, and
    /// refuse a failure.
    pub certify: bool,
    /// The certificate's own wall budget, as [`crate::grobner::F4Verification::max_certify_time`]:
    /// a stop is [`F4Error::CertificationTimeBudgetExceeded`], never a rejection.
    pub max_certify_time: Option<Duration>,
    /// Threads for design 2's parallel pre-reduction against each batch's reducer block (RFC
    /// §6.1 item 1). `1` is design 1, fully serial. A field that is not `Send + Sync` runs the
    /// same pass serially.
    pub workers: usize,
    /// Finish each batch's cascade on `workers` threads under #902's "prereduce + claim" schedule
    /// (M31-S2, #904) instead of design 2's serial pass. Every result row equals design 1's.
    pub parallel_cascade: bool,
    /// Bytes one batch's elimination may hold as one worker's serial cascade holds them: its
    /// sparse rows, the pivot maps, one workspace and each final row.
    /// Crossing it abandons the batch with [`F4Error::TooManyLiveBytes`]. `None` is unbounded.
    ///
    /// The charge is the same at every `workers` and on either cascade (#1271), so a refusal does
    /// not depend on the team. Rows are charged in field form, and the workspace at the cells of
    /// the lane the field and options allow, whether or not a batch reduces in it (#1384): the
    /// 31-bit and 64-bit lanes' reuse rules are per worker. A schedule's own bytes are not charged and are reported as
    /// [`SigF4Statistics::claim_peak_scratch_bytes`]; this does not bound the process's memory.
    ///
    /// The final interreduction's matrix answers to it too (#1291): it holds at most the entries
    /// these bytes pay for over the field, and is refused, falling back to the polynomial route,
    /// past that.
    pub max_live_bytes: Option<usize>,
    /// #945: reduce each batch in `u32` delayed-reduction lanes ([`crate::linalg::lane`]) when
    /// the field is a prime at most [`crate::linalg::lane::MAX_LANE_PRIME`]; ignored otherwise.
    /// Every row is unchanged. Which batches take it is
    /// [`SignatureTuning::small_prime_lane_min_reuse`]'s rule. On by default
    /// ([`SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT`], #1843).
    pub small_prime_lane: bool,
    /// #1123: use a lane only on a batch with at least this many entries, targets and reducers
    /// together, known before any row is converted. `0`, the default, admits every batch.
    pub lane_min_entries: usize,
    /// Opt-in controls for experimental algorithms and diagnostics.
    #[cfg(any(test, feature = "research-sigf4"))]
    pub research: SignatureResearch,
    /// #1184: rule zero rows by a randomized sketch test in the serial cascade instead of
    /// reducing them ([`sketch::SketchZeros`]). `None` by default. Only [`sig_f4_monte_carlo`]
    /// accepts `Some`; the exact entry points refuse it, because the result is then a basis with
    /// a stated probability and not an exact one. Refused with
    /// [`parallel_cascade`](Self::parallel_cascade).
    pub sketch_zeros: Option<sketch::SketchZeros>,
    /// #1907: read the clocks entered once per pair or per query, which fill
    /// [`SignatureStages::criteria`]. Off by default; the clocks read once per batch or per
    /// element are always on. The dispatcher sets it from
    /// [`F4Diagnostics::measure_stages`](crate::grobner::F4Diagnostics::measure_stages).
    pub measure_stages: bool,
}

impl Default for SigF4Options {
    fn default() -> Self {
        Self {
            tuning: SignatureTuning::default(),
            max_wall_time: None,
            max_basis_elements: None,
            max_matrix_rows: 2_000_000,
            max_matrix_columns: 2_000_000,
            memory_ceiling: None,
            certify: false,
            max_certify_time: None,
            workers: 1,
            parallel_cascade: false,
            max_live_bytes: Some(crate::grobner::F4Options::default().limits.max_live_bytes),
            small_prime_lane: SignatureTuning::small_prime_lane_defaults(
                SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT,
            )
            .0,
            lane_min_entries: 0,
            #[cfg(any(test, feature = "research-sigf4"))]
            research: SignatureResearch::default(),
            sketch_zeros: None,
            measure_stages: false,
        }
    }
}

impl SigF4Options {
    /// Customize this preset with a closure, preserving the other settings.
    #[must_use]
    pub fn configured(mut self, configure: impl FnOnce(&mut Self)) -> Self {
        configure(&mut self);
        self
    }

    /// Defaults plus certification and the exhaustive signature checks.
    pub fn checked() -> Self {
        Self {
            certify: true,
            tuning: SignatureTuning {
                check_signatures: true,
                ..SignatureTuning::default()
            },
            ..Self::default()
        }
    }
}

/// Why the engine did not return a basis. A caller may fall back to the shipping F4 on any of
/// these (RFC §7).
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SigF4Error {
    /// The order is not graded, is graded-lex without the opt-in (#961), or does not match the
    /// ring's arity.
    Unsupported { reason: &'static str },
    /// A budget, a cancellation or certification, in the shipping F4's terms.
    Budget(F4Error),
}

impl std::fmt::Display for SigF4Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported { reason } => {
                write!(f, "unsupported by the signature engine: {reason}")
            }
            Self::Budget(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for SigF4Error {}

/// The plan §2.2 quantities, labelled as RFC §10.1 reports them, plus bookkeeping cost.
#[derive(Clone, Debug, Default)]
pub struct SigF4Statistics {
    /// Selection rounds under measure_stages, including any final refused batch.
    pub batch_series: Vec<SignatureBatch>,
    /// Counts with the same meaning in both exact F4 engines.
    pub common: crate::grobner::F4Work,
    /// The largest column degree of any round (#2498): the degree of a polynomial the round
    /// processed, which the round's signature degree can exceed on an inhomogeneous input. Read
    /// only under `measure_stages`, which is what pays the pass over a round's columns.
    pub max_column_degree: u64,
    /// Pending signatures generated from basis-element pairs (inputs excluded).
    pub pairs_created: usize,
    /// Pairs whose two multiples have equal signature: not regular, never queued.
    pub pairs_singular: usize,
    /// Rejected by the product criterion: coprime leading monomials (EF §12). A coprime pair's
    /// signature is also its Koszul signature, so this count is the coprime syzygy source too.
    pub rejected_product: usize,
    /// Rejected by the syzygy criterion, the dividing signature being a Koszul syzygy.
    pub rejected_koszul: usize,
    /// Rejected by the syzygy criterion, the dividing signature coming from a zero row.
    pub rejected_zero_row: usize,
    /// Rejected by the sig-lead-ratio rewrite criterion (EF Algorithm 3).
    pub rejected_rewrite: usize,
    /// Pending entries with a signature another entry already holds (one per signature, EF L6.6).
    pub rejected_duplicate: usize,
    /// Rows reduced as S-pair or input reductants.
    pub targets: usize,
    /// Of `targets`, the reducer rows reduced as targets of their own batch (#961).
    pub promoted_reducers: usize,
    /// Claim-cascade batches redone by design 1 because design 1 promotes a reducer row there.
    pub claim_promotion_fallbacks: usize,
    /// #1649: claim-cascade batches in which design 1 promotes a reducer row and whose rows were
    /// kept all the same, no promoted row having ended as an element
    /// ([`SignatureTuning::keep_cascade`]). Disjoint from `claim_promotion_fallbacks`.
    pub claim_promotion_kept: usize,
    /// #2156: claim-cascade batches in which design 1 promotes a reducer row and the promoted
    /// rows joined the cascade ([`SignatureTuning::ranked_cascade`]). Disjoint from
    /// `claim_promotion_fallbacks` and `claim_promotion_kept`.
    pub claim_promotion_ranked: usize,
    /// #1918: targets of batches given up at a promotion whose cascade rows were kept, no
    /// promotion reaching them ([`SignatureTuning::keep_unreached`]).
    pub claim_unreached_kept: usize,
    /// #1918: targets of those batches that the serial pass reduced again. With
    /// `claim_unreached_kept`, every target of a batch given up under the switch.
    pub claim_unreached_redone: usize,
    /// #1649: multiply-accumulates the parallel cascade spent on batches it then abandoned at a
    /// promotion, and on promoted rows reduced before such a batch was given up. None of them is
    /// in `coefficient_products`, which counts the redo.
    pub claim_discarded_products: u64,
    /// Reducer multiples built by symbolic preprocessing.
    /// Matrix entries built over the run's batches: reducer rows, their column lists and the
    /// targets. The same at every team.
    pub matrix_entries: u64,
    pub reducer_rows: usize,
    /// Targets that reduced to zero. Only targets are reduced, so this equals `zero_rows`.
    pub reductions_to_zero: usize,
    pub zero_rows: usize,
    /// Nonzero targets whose lead is singular top-reducible, discarded by EF Lemma 5.1.
    pub singular_rows: usize,
    /// `reductions_to_zero + singular_rows`: targets that added no basis element.
    pub rows_adding_no_rank: usize,
    /// Multiply-accumulates in batch elimination.
    pub coefficient_products: u64,
    pub products_on_zero_rows: u64,
    pub products_on_singular_rows: u64,
    /// #1123: batches whose reducer block ran in a lane, or whose working rows ran in the 9-limb
    /// lane (#1817).
    pub lane_batches: usize,
    /// #1607: target rows reduced in a band sweep ([`SignatureTuning::band`]).
    pub band_rows: usize,
    /// #1652: pieces of symbolic rounds the team read ([`SignatureTuning::parallel_symbolic`]).
    /// Zero with the switch off; it says which route ran and counts no work.
    pub symbolic_pieces: usize,
    /// #1407: batches reduced in the field by scanning columns
    /// ([`SignatureTuning::column_scan`]). Disjoint from `lane_batches`.
    pub scan_batches: usize,
    /// #1140: the run handed its elements at minimal leads to conventional F4 once a signature
    /// degree added no new lead, whether F4 kept exactly those leads, and the handoff's wall.
    pub lead_ideal_stop: bool,
    pub lead_ideal_complete: bool,
    pub lead_ideal_handoff: Duration,
    /// #1538 ([`SignatureTuning::coprime_stop`]): the run stopped with work queued, its minimal
    /// leads pairwise coprime and every input reduced to zero by the elements at them; the checks
    /// that reached the reduction, and the reducer products they spent, none of which is in
    /// `coefficient_products`.
    pub coprime_stop: bool,
    pub coprime_stop_checks: usize,
    pub coprime_stop_products: u64,
    /// #1076: the handoff [`SignatureResearch::carry`] made, if its boundary was reached.
    #[cfg(feature = "research-sigf4")]
    pub carry: Option<carry::CarryReport>,
    pub signature_basis_elements: usize,
    /// Elements whose lead an older element's lead already divided when they were inserted
    /// (#1146's oversized-basis measure).
    pub dominated_at_birth: usize,
    pub reduced_basis_elements: usize,
    /// Columns of the final interreduction matrix (0 when no matrix was needed).
    pub interreduction_columns: usize,
    /// Nonzero entries the interreduction matrix was built with.
    pub interreduction_nonzeros: usize,
    /// Live entries at the interreduction's high-water mark.
    pub interreduction_peak_nonzeros: usize,
    /// Rows of the interreduction matrix, and the multiply-accumulates its tails-only sweep spent
    /// (#1272). Both are 0 on the polynomial fallback, whose division route counts neither.
    pub interreduction_rows: usize,
    pub interreduction_products: u64,
    /// #1655: the threads the final interreduction's sweep ran on
    /// ([`SignatureTuning::interreduction_team`]); 0 when it ran on the calling thread alone.
    pub interreduction_team: usize,
    /// #1806: blocks of new elements whose pair loops ran on more than one thread
    /// ([`SignatureTuning::pairs_team`]).
    pub pairs_team_blocks: usize,
    /// Minimal syzygy signatures held at the end.
    pub syzygy_signatures: usize,
    pub peak_pending: usize,
    /// Signatures, ratios and masks on basis elements, the syzygy store and the peak queue.
    pub signature_metadata_bytes: usize,
    /// Terms the signature basis holds at the end, and the heap bytes holding them: monomials,
    /// coefficients and hashes by default, table ids and coefficients under
    /// [`SignatureTuning::id_terms`] (#1240).
    pub signature_basis_terms: usize,
    pub signature_basis_term_bytes: usize,
    /// Pair generation, the queue and every criterion: the bookkeeping RFC §5 leaves unpriced.
    pub bookkeeping: Duration,
    /// The part of `bookkeeping` spent hashing new elements' terms for the monomial table. Zero
    /// under [`SignatureTuning::id_terms`], which keeps no hashes.
    pub element_hashing: Duration,
    /// The part of `bookkeeping` spent selecting each batch's targets from the pending pairs;
    /// the rest is inserting new elements and creating their pairs.
    pub bookkeeping_select: Duration,
    /// #1907: the call outside `symbolic`, `elimination` and `interreduction`, by stage. Its two
    /// elimination parts are left zero here; [`Self::signature_stages`] fills them.
    pub remainder: SignatureStages,
    /// #1185: the criteria's and the pair store's work, counted.
    pub pair_work: PairWork,
    pub symbolic: Duration,
    pub elimination: Duration,
    /// The parts of `elimination` that run on the calling thread at every worker count (#1609):
    /// building a batch's rows, pivot map and lane block before its passes, and settling its
    /// outcomes in signature order after them. Less these and the three team clocks below,
    /// `elimination` is the serial pass.
    pub elimination_setup: Duration,
    pub elimination_settle: Duration,
    /// The wall of design 2's parallel pass against the reducer block (#1609), on the batches
    /// that take it: every batch above one worker without the parallel cascade, and with the
    /// cascade only a batch redone after a promotion, whose serial pass follows it.
    pub elimination_prereduce: Duration,
    pub interreduction: Duration,
    /// Whether final interreduction ran in the engine's column space (G2-2) rather than falling
    /// back to the polynomial route on a budget refusal.
    pub interreduction_in_columns: bool,
    pub total: Duration,
    /// Parallel cascade only: times a target waited for every earlier target's announcement, and
    /// for an earlier target's final row.
    pub claim_announcement_waits: u64,
    pub claim_final_waits: u64,
    /// #2457: reductions by a row's head, published at its announcement, before its final row.
    pub claim_head_pivots: u64,
    /// The most bytes any batch charged to [`SigF4Options::max_live_bytes`], on either cascade
    /// (the serial one since #962). The same at every worker count (#1271).
    pub claim_peak_live_bytes: usize,
    /// The most bytes any batch's schedule held beyond those: the workspaces past the first, the
    /// pre-reduced rows, the parallel cascade's coordination slots and the serial band's four-row
    /// accumulator. Never charged, and zero on one worker's serial cascade when no batch bands.
    /// An upper bound: a pre-reduced row is freed once finished.
    pub claim_peak_scratch_bytes: usize,
    /// Parallel cascade only: phase A's wall and the cascade pass's, summed over batches.
    pub claim_phase_a: Duration,
    pub claim_cascade: Duration,
    /// #1649: wall of reducing promoted rows against the cascade's rows
    /// ([`SignatureTuning::keep_cascade`]), summed over batches, kept or not.
    pub claim_promoted: Duration,
    /// Per completed batch, each target's outcome and exact row in signature order: the oracle
    /// Theorem 1 of #902 makes per-batch.
    #[cfg(test)]
    pub(crate) batch_trace: Vec<Vec<String>>,
    /// Per batch run, its signature degree.
    #[cfg(test)]
    pub(crate) batch_degrees: Vec<u64>,
    /// Every pending entry queued, in order, with its source (#1185's exactness oracle).
    #[cfg(test)]
    pub(crate) pair_trace: Vec<String>,
    /// Reducer searches the lead index answered (#1434).
    #[cfg(test)]
    pub(crate) lead_index_queries: u64,
    /// #1075's per-batch adjacent-round census, when [`SignatureResearch::adjacent`] asked for it.
    #[cfg(feature = "research-adjacent")]
    pub adjacent: Vec<adjacent::AdjacentBatch>,
    /// #1296's per-batch run-test census, when [`SignatureResearch::run_test`] asked for it.
    #[cfg(feature = "research-run-test")]
    pub run_test: Vec<run_test::RunTestBatch>,
    /// #1319: the same census under the cross-reducer policy, one run a batch.
    #[cfg(feature = "research-run-test")]
    pub run_test_cross: Vec<run_test::RunTestBatch>,
    /// #1184: what the Monte Carlo zero test did; zero throughout on the exact route.
    pub sketch: sketch::SketchStatistics,
    /// #1184 item 2's per-batch count, when [`SignatureResearch::row_sketch`] asked for it.
    #[cfg(feature = "research-run-test")]
    pub row_sketch: Vec<row_sketch::RowSketchBatch>,
    /// #1309: nonzero rows the serial pass settled, and the row [`SignatureResearch::false_zero`]
    /// turned into a zero row, if the run reached it.
    #[cfg(any(test, feature = "research-sigf4"))]
    pub nonzero_rows: usize,
    #[cfg(any(test, feature = "research-sigf4"))]
    pub false_zero: Option<FalseZero>,
    /// #1542: per serial batch, what it holds when its last target is reduced.
    #[cfg(any(test, feature = "research-sigf4"))]
    pub held: Vec<HeldBytes>,
}

impl SigF4Statistics {
    /// [`Self::remainder`] with elimination's two calling-thread parts beside it.
    pub fn signature_stages(&self) -> SignatureStages {
        SignatureStages {
            elimination_setup: self.elimination_setup,
            elimination_settle: self.elimination_settle,
            ..self.remainder
        }
    }
}

/// #1542's count: what one serial batch holds once its last target is reduced, as lengths times a
/// `size_of` (a `Vec`'s header included). The basis is the signature basis before the batch.
#[cfg(any(test, feature = "research-sigf4"))]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeldBytes {
    pub columns: usize,
    pub lane: bool,
    /// The row handles symbolic preprocessing handed to elimination, all held at its start.
    pub handles: usize,
    pub reducer_entries: usize,
    /// The reducer block: field rows, shared rows' columns, or lane rows.
    pub reducers: usize,
    /// Of `reducers`, the bytes that hold column indices of shared rows and sparse lane rows.
    pub reducer_indices: usize,
    pub target_entries: usize,
    pub targets: usize,
    /// Every target's final row, in the form kept (field or lane), and the entries of those that
    /// become elements, which settlement holds as field rows.
    pub finals: usize,
    pub element_entries: usize,
    /// The batch's columns as monomials, the two column maps and one workspace.
    pub fixed: usize,
    pub basis_terms: usize,
    pub basis: usize,
}

/// #1309: the row a fault injection settled as zero.
#[cfg(any(test, feature = "research-sigf4"))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FalseZero {
    /// The row's signature degree and generator index.
    pub degree: u64,
    pub index: u32,
    /// The row was input `index` itself (signature `lead(f_index) e_index`).
    pub input_row: bool,
    /// The row would have made a basis element; otherwise it was singular.
    pub element: bool,
    pub batch: usize,
}

/// #1185: where pair bookkeeping does its work, by criterion and data structure. Counts only, so a
/// run's figures do not depend on the machine.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PairWork {
    /// `(new, older)` pairs `insert` visits, singular ones included: `C(elements, 2)`.
    pub visited: u64,
    /// Koszul signatures offered to the syzygy store.
    pub koszul: signature::InsertWork,
    /// Koszul inserts skipped because the pair's own signature was already covered, which makes
    /// the insert a no-op.
    pub koszul_skipped: u64,
    /// Zero-row signatures offered to the syzygy store.
    pub zero_row: signature::InsertWork,
    /// The syzygy criterion at pair creation, on each pair that passes the product criterion.
    pub creation_queries: signature::ScanWork,
    /// The syzygy criterion at selection, once per distinct pending signature.
    pub selection_queries: signature::ScanWork,
    /// Pairs pushed to the pending queue.
    pub pushed: u64,
    /// The rewrite criterion: calls, same-index elements scanned, and the full divisibility tests
    /// the signature masks let through.
    pub rewriter_calls: u64,
    pub rewriter_scanned: u64,
    pub rewriter_divisibility: u64,
}

/// The reduced Gröbner basis under a graded `order`, by the signature engine. Same contract as
/// [`crate::grobner::f4()`].
///
/// # Errors
/// [`SigF4Error::Unsupported`] for a non-graded order, or for `GradedLexicographic` without
/// [`SignatureTuning::allow_graded_lex`] (#961); [`SigF4Error::Budget`] for a crossed budget.
#[cfg(any(test, feature = "research-sigf4"))]
pub fn sig_f4<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error> {
    sig_f4_reported(generators, order, &SigF4Options::default()).0
}

/// As [`sig_f4`] under `options`, with statistics returned even on refusal.
#[cfg(any(test, feature = "research-sigf4"))]
pub fn sig_f4_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error>,
    SigF4Statistics,
) {
    let mut statistics = SigF4Statistics::default();
    let result = engine::run(generators, order, options, &mut statistics);
    (result, statistics)
}

/// Run the exact signature engine with a policy consulted after each completed
/// queue round. The callback runs even with stage measurement off. A stop returns
/// `SigF4Error::Budget(F4Error::StoppedByObserver)` and no partial basis.
pub fn sig_f4_observed<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    observer: &mut dyn SignatureBatchObserver,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error>,
    SigF4Statistics,
) {
    let mut stats = SigF4Statistics::default();
    let result = engine::refuse_sketch(options).and_then(|()| {
        engine::run_as(
            generators,
            order,
            options,
            &mut stats,
            None,
            false,
            None,
            Some(observer),
        )
        .map(|basis| basis.into_polynomials())
    });
    (result, stats)
}

/// As [`sig_f4_reported`], with the basis as a [`ColumnBasis`] (#1342): the same elements in the
/// same order. When final interreduction stays in the engine's columns, its reduced rows are
/// returned as they are; a carry, a hand-off, an inconsistent input and the polynomial fallback
/// build polynomials and convert them. Certification reads a copy as polynomials.
#[cfg(any(test, feature = "research-sigf4"))]
pub fn sig_f4_columns_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) -> (Result<ColumnBasis<N, F>, SigF4Error>, SigF4Statistics) {
    let mut statistics = SigF4Statistics::default();
    if let Err(refusal) = engine::refuse_sketch(options) {
        return (Err(refusal), statistics);
    }
    let result = engine::run_as(
        generators,
        order,
        options,
        &mut statistics,
        None,
        true,
        None,
        None,
    );
    (result.map(|basis| basis.into_columns(order)), statistics)
}

/// The signature engine with [`SigF4Options::sketch_zeros`] required: zero rows of the serial
/// cascade are ruled by a randomized sketch test and not reduced (#1184).
///
/// Every returned element is in the input ideal. The basis is the reduced Gröbner basis with
/// probability at least `1 - guarantee.wrong_output_bound()`; the run's own bound,
/// [`SketchZeros::run_bound`](sketch::SketchZeros::run_bound), is fixed before the run by the cap
/// on tested nonzero rows. A falsely ruled row is not merely missing: its signature is recorded as
/// a syzygy signature and prunes later pairs, so the output can generate a leading ideal strictly
/// inside the true one. [`SketchZeros::output_check`](sketch::SketchZeros::output_check) runs the
/// randomized output check and recomputes exactly on a rejection; [`SigF4Options::certify`] runs
/// the exact certificate, and a dropped relation is then
/// [`F4Error::CertificationFailed`]. See `docs/guide/grobner-bases.md`, *Probabilistic bases*.
///
/// **One worker only** (#1496): the test runs in the serial cascade, and under the parallel
/// schedule most of a zero row's work is done before it could run. Above one worker the call is
/// refused; it never falls back to the exact engine.
///
/// # Errors
/// As [`sig_f4`]; [`SigF4Error::Unsupported`] without `options.sketch_zeros`, with a test
/// strength of zero or above [`sketch::MAX_SKETCHES`], with [`SigF4Options::workers`] above 1, or
/// with [`SigF4Options::parallel_cascade`].
pub fn sig_f4_monte_carlo<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) -> Result<ProbabilisticBasis<N, F, SigF4Statistics>, SigF4Error> {
    if options.workers > 1 {
        return Err(SigF4Error::Unsupported {
            reason: "sig_f4_monte_carlo runs on one worker only; set workers to 1 or use the \
                     exact sig_f4",
        });
    }
    let Some(configuration) = options.sketch_zeros else {
        return Err(SigF4Error::Unsupported {
            reason: "sig_f4_monte_carlo needs options.sketch_zeros",
        });
    };
    let Some(configuration) = configuration.resolved::<F>() else {
        return Err(SigF4Error::Unsupported {
            reason: "the sketch zero test needs between 1 and 8 sketch vectors",
        });
    };
    let sketched = SigF4Options {
        sketch_zeros: Some(configuration),
        ..options.clone()
    };
    let mut statistics = SigF4Statistics::default();
    let mut basis = engine::run_to(generators, order, &sketched, &mut statistics, None)?;
    let failures = statistics.sketch.failures;

    // The check's draws must not depend on the run's, so its seed is a separate stream of the
    // call's seed. A certified basis is already exact and is not checked again.
    let mut output_check = OutputCheckOutcome::NotRun;
    let repetitions = configuration.output_check;
    if repetitions > 0 && !options.certify {
        let seed = sketch::stream(configuration.seed, u64::MAX);
        if randomized_output_check(generators, &basis, order, seed, repetitions).accepted {
            output_check = OutputCheckOutcome::Accepted { repetitions };
        } else {
            let mut exact = options.clone();
            exact.sketch_zeros = None;
            #[cfg(any(test, feature = "research-sigf4"))]
            {
                exact.research.false_zero = None;
            }
            statistics = SigF4Statistics::default();
            basis = engine::run(generators, order, &exact, &mut statistics)?;
            output_check = OutputCheckOutcome::RejectedThenExact { repetitions };
        }
    }
    Ok(ProbabilisticBasis {
        basis,
        guarantee: ProbabilisticGuarantee {
            route: ProbabilisticRoute::Signature,
            seed: configuration.seed,
            seed_source: configuration.seed_source,
            atom: crate::grobner::f4::monte_carlo::atom::<F>(),
            run_bound: configuration.run_bound(),
            failures,
            output_check,
            certified: options.certify,
        },
        statistics,
    })
}

/// Conventional F4's options for a leg that finishes a signature run (#1076's carry, #1140's
/// handoff): shipping defaults on the engine's workers, under
/// `wall`. They name the conventional engine, so the dispatcher does not route the leg's seed
/// back to the signature engine (#2308).
fn conventional_options(options: &SigF4Options, wall: Option<Duration>) -> F4Options {
    let workers = options.workers.max(1);
    let limits = F4Limits {
        max_wall_time: wall,
        ..F4Limits::default()
    };
    F4Options {
        limits: match options.memory_ceiling {
            Some(ceiling) => {
                crate::grobner::ResourcePolicy::from_memory_ceiling(ceiling).f4_limits(limits)
            }
            None => limits,
        },
        parallel: F4Parallel {
            forward: if workers == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto {
                    max_workers: workers,
                }
            },
            symbolic: if workers == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto {
                    max_workers: workers,
                }
            },
        },
        ..F4Options::conventional()
    }
}

impl std::ops::Deref for SigF4Options {
    type Target = SignatureTuning;

    fn deref(&self) -> &Self::Target {
        &self.tuning
    }
}

impl std::ops::DerefMut for SigF4Options {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.tuning
    }
}

impl std::ops::Deref for SigF4Statistics {
    type Target = crate::grobner::F4Work;

    fn deref(&self) -> &Self::Target {
        &self.common
    }
}

impl std::ops::DerefMut for SigF4Statistics {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.common
    }
}
