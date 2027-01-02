//! The dispatch `GradedEngine::Adaptive`, the default, runs (#905, #1354): a pre-solve choice
//! between the shipping F4 and the signature engine. The rule reads only the order, the input's size, degrees, density and pure powers in
//! the top forms, the caller's worker cap and the field's width, never an instance name or digest,
//! so it costs one pass over
//! the generators' terms; it never hands a solve over midway (plan §4.2).
//!
//! The rule is asymmetric on purpose. Sending an input to the shipping F4 that the signature
//! engine would have won costs only the saving; sending Cyclic-7 the other way cost 4.6× (#904).
//! So the signature engine is taken only where every measured row favoured it.
//! `docs/research/m31-sigf4-dispatch.md` records the evidence for the M31 thresholds and
//! `docs/research/m32-adaptive-dispatch.md` for the worker-aware ones (#927).

use std::{
    ops::RangeInclusive,
    time::{Duration, Instant},
};

use super::{engine, SigF4Error, SigF4Options, SigF4Statistics};
use crate::{
    grobner::{
        column_basis::Output,
        f4::{
            f4_cancellable_reported, F4Error, F4Limits, F4Options, F4Reduction, F4Statistics,
            GradedEngine, HilbertSelection,
        },
        planning::monomials_up_to_degree,
    },
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

/// Fewer variables than this go to the shipping F4: such a solve is process startup on both
/// engines (katsura-4 runs 6 ms on every arm), and at 16 workers the signature engine's per-batch
/// thread team cost it 8% there (`docs/research/m31-baseline.md` §3.1).
pub const SIGNATURE_MIN_VARIABLES: usize = 6;

/// The widest spread of nonlinear generator degrees the signature engine is given. Cyclic-n
/// (degrees 2, …, n) outgrows its reduced basis 15–90× in signature elements and ran 2–37× slower
/// serially; every row with nonlinear degrees within one of each other ran faster.
pub const SIGNATURE_MAX_DEGREE_SPREAD: u64 = 1;

/// From this many workers a quadratic input in [`SIGNATURE_CROSSOVER_VARIABLES`] with fewer than
/// [`SIGNATURE_CROSSOVER_TERMS`] terms goes to the shipping F4. On MQ10 the shipping F4 scales 4.1–4.5× from one to 16 workers and the signature
/// engine 1.25×, its symbolic stage being serial; they cross at four.
pub const SIGNATURE_CROSSOVER_WORKERS: usize = 4;

/// Inside the crossover band, an input with fewer terms than this goes to the shipping F4 from
/// [`SIGNATURE_CROSSOVER_WORKERS`] workers; one with this many or more only from
/// [`SIGNATURE_CROSSOVER_WIDE_WORKERS`]. The midpoint of ladder MQ seeds 11 (107 terms, F4 faster
/// from 4 workers) and 13 (120, signature engine faster to 8), preregistered on #1141. On 20
/// held-out rows it picked the engine within 5% of the faster one on 53 of 60 cells, short of its
/// declared 90%, against 35 for the rule without it, and was shipped as the improvement it is, not
/// as a confirmed fit (`docs/research/m32-adaptive-dispatch.md`, #1141 addenda).
pub const SIGNATURE_CROSSOVER_TERMS: usize = 114;

/// From this many workers every input in the crossover band goes to the shipping F4, whatever its
/// term count. Wrong on two of the ten held-out seeds at `e98322f4` (14 and 24, where the
/// signature engine was still up to 1.40× faster at 16 workers) and, with the faster signature
/// engine of `65e0d01b`, on 11 of the same 20 cells by up to 1.77×; documented, not refitted
/// (#1141).
pub const SIGNATURE_CROSSOVER_WIDE_WORKERS: usize = 16;

/// The variable counts of quadratic inputs the worker crossover applies to. **Fitted to MQ10
/// alone** (#927): katsura-9 (9 variables) and katsura-11 and MQ11 (11) won at every worker
/// count, and no density, term count or degree feature separates MQ10 (95 terms, density 0.16)
/// from them. The band only ever moves an input to the shipping F4, so a miss loses the saving and
/// is never slower than the shipping F4 (`docs/research/m32-adaptive-dispatch.md`).
///
/// Inside the band the crossover also requires [`DispatchFeatures::infinity_witness`]. Ten
/// variables alone caught katsura-10 / GF(2³¹−1) and the dense mq-random-10 / Goldilocks, where the
/// signature engine is 0.55–0.60× the shipping F4 at 16 workers (#978). Both carry every square
/// in their top forms; MQ10's sparse ladder row lacks `x1²`, so its top forms are not regular.
pub const SIGNATURE_CROSSOVER_VARIABLES: RangeInclusive<usize> = 10..=10;

/// Signature inputs in fewer variables than this, and with fewer than
/// [`SIGNATURE_SMALL_TEAM_TERMS`] terms, run on at most [`SIGNATURE_SMALL_TEAM`] workers: noon-7,
/// noon-8 and katsura-9 ran 2–13% slower at 16 workers than at eight.
pub const SIGNATURE_SMALL_TEAM_VARIABLES: usize = 10;

/// The cap is for short calls, not narrow inputs (#1784). The rows it was set on are tens of
/// milliseconds and carry 56–90 terms; gamba's MinRank d = 3, q = 8 has seven variables but 28 dense
/// sextics, 48,048 terms, ran 443 s at one worker, and on a team of eight took 63 s where the forced
/// signature route took 19 s at 32 workers. An input with this many terms or more keeps the
/// caller's count. The threshold sits an order of magnitude above the capped rows; nothing between
/// them and MinRank has been measured.
pub const SIGNATURE_SMALL_TEAM_TERMS: usize = 1_000;

/// The team a small signature input runs on. Eight, not four: katsura-9's warm calls ran 2.9%
/// slower on four workers than on eight (#927's first Gate R read).
pub const SIGNATURE_SMALL_TEAM: usize = 8;

/// #1769: with [`SignatureTuning::sparse_high_degree`](super::SignatureTuning::sparse_high_degree)
/// set, an input whose nonlinear generators all have at least this degree, and which is sparse by
/// [`SIGNATURE_SPARSE_DENSITY`], goes to the shipping F4. Fitted to the Poseidon2 models
/// (`docs/research/m42-r-row-sized-rules.md`): at Goldilocks (degree 7) the shipping F4 was 3–21×
/// faster on every rung measured and the signature engine stopped on live bytes at R_P = 3. The
/// densest sparse row the signature engine won is cubic, so the threshold sits between; no sparse
/// input of degree 4 has been measured.
pub const SIGNATURE_SPARSE_MIN_DEGREE: u64 = 5;

/// An input is sparse for [`SIGNATURE_SPARSE_MIN_DEGREE`]'s rule when it holds fewer than one in
/// this many of the terms a dense input of its degrees would ([`DispatchFeatures::density`] under
/// 1%). The Poseidon2 models hold 0.02–0.08%; MinRank's dense sextics, which the signature engine
/// wins 5–10×, hold 100%.
pub const SIGNATURE_SPARSE_DENSITY: u64 = 100;

/// #1878: under [`SignatureTuning::sparse_cubic`](super::SignatureTuning::sparse_cubic), on by
/// default since #1895, [`SIGNATURE_SPARSE_MIN_DEGREE`]'s rule holds from this degree, at the same
/// density, from [`SIGNATURE_SPARSE_CUBIC_WORKERS`] workers. Poseidon2 at KoalaBear has cubic round
/// equations and holds 0.6-0.8% of a dense input's terms
/// (`docs/research/sparse-cubic-dispatch.md`). The cubic rows the signature engine wins, Noon
/// (4.5%) and Feistel-MiMC (2.6-6.7%), are denser. No sparse quartic has been measured.
pub const SIGNATURE_SPARSE_CUBIC_MIN_DEGREE: u64 = 3;

/// #1878: the fewest workers at which [`DispatchFeatures::sparse_cubic`] sends an input to the
/// shipping F4. One since #1895; it was two. The two families read disagree at one worker and no
/// feature read separates them, so the floor takes the bounded loss. On Poseidon2 R_P = 2-4 at
/// KoalaBear conventional F4 takes the basis 1.5-1.9 times longer than the signature engine at one
/// worker and is faster from two, three times so at eight. On the coupled AIR chain at BabyBear
/// the signature engine does not finish at any worker count where conventional F4 takes seconds
/// (`docs/research/1855-grobx-air-chain.md`).
pub const SIGNATURE_SPARSE_CUBIC_WORKERS: usize = 1;

/// With [`SignatureTuning::sparse_cubic_linear`](super::SignatureTuning::sparse_cubic_linear)
/// set, below this many workers [`DispatchFeatures::sparse_cubic`]'s rule takes only an input
/// with a linear generator ([`DispatchFeatures::sparse_cubic_linear`]). The two families that
/// disagree at one worker differ there: the coupled AIR chain has 32 linear generators among 314
/// at height 1 and 48 among 612 at height 2, and the Poseidon2 models at KoalaBear have none
/// (`docs/research/m43-r-frontier-routes.md`). Two is the floor [`SIGNATURE_SPARSE_CUBIC_WORKERS`]
/// had before #1895.
pub const SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS: usize = 2;

/// #1850: under [`SignatureTuning::bilinear_conventional`](super::SignatureTuning::bilinear_conventional)
/// a bilinear input whose generators hold under this share of the variables on average
/// (numerator, denominator) goes to the shipping F4
/// ([`DispatchFeatures::partial_bilinear`]). Between the rows it was fitted on: the
/// overdetermined Kipnis-Shamir rows hold 0.43-0.60 and conventional F4 won them 5-370x; the seeded
/// bilinear family holds nearly all its variables per generator and the signature engine won
/// it up to 11x, and two square Kipnis-Shamir rows hold 0.70-0.75 and the signature engine won
/// them by up to 1.7x (`docs/research/1850-minrank-dispatch.md`).
pub const SIGNATURE_BILINEAR_SHARE: (u64, u64) = (2, 3);

/// #1858: under [`SignatureTuning::sparse_bilinear_conventional`](super::SignatureTuning::sparse_bilinear_conventional)
/// a bilinear input whose generators' degree-two parts hold under this share of the variables on
/// average (numerator, denominator), with at least [`SIGNATURE_SPARSE_BILINEAR_EQUATIONS`]
/// generators a variable and [`SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES`] variables, goes to the
/// shipping F4 ([`DispatchFeatures::sparse_bilinear`]). Refit on the seeded bilinear family at 14
/// and 16 variables, m/n 1.2-1.5 (`docs/research/1858-sparse-bilinear-refit.md`): under 2/3
/// conventional F4 won every row at eight workers and all but one at one worker, by up to 430x
/// or past the signature route's 120 s budget; from 0.78 the signature route won 7 of 14
/// one-worker cells, by up to 3.6x.
pub const SIGNATURE_SPARSE_BILINEAR_SHARE: (u64, u64) = (2, 3);

/// #1858: the generators per variable (numerator, denominator) at and above which
/// [`DispatchFeatures::sparse_bilinear`] holds. Square rows, which the signature engine won at
/// every support, stay on it; `bilinear-7x7-s3-m17-d150` (1.21), which conventional F4 took
/// 3.6-10x faster, is taken.
pub const SIGNATURE_SPARSE_BILINEAR_EQUATIONS: (u64, u64) = (6, 5);

/// #1858: the fewest appearing variables at which [`DispatchFeatures::sparse_bilinear`] holds.
/// At 12 variables the calls took at most about a second and the faster engine at one worker
/// changed with the seed and the block split: the rule as first fitted lost up to 3.4x there.
pub const SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES: usize = 14;

/// Which engine the entry point ran, and why.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SignatureRoute {
    /// The signature engine, on [`SignatureDispatch::workers`] threads.
    Signature,
    /// The shipping F4, with exactly the caller's options.
    Shipping(ShippingReason),
}

/// Why the entry point ran the shipping F4.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum ShippingReason {
    /// Fewer than [`SIGNATURE_MIN_VARIABLES`] variables appear; under
    /// [`SignatureTuning::narrow_by_terms`](super::SignatureTuning::narrow_by_terms), in fewer
    /// than [`SIGNATURE_SMALL_TEAM_TERMS`] terms as well.
    Small,
    /// No generator is nonlinear: there is no signature work to save.
    Linear,
    /// The nonlinear degrees spread wider than [`SIGNATURE_MAX_DEGREE_SPREAD`].
    DegreeSpread,
    /// The order is graded-lex. The signature engine is correct there but not usable: on
    /// katsura-9, katsura-11 and MQ11 it passed 8 GiB where conventional F4 takes seconds, and on
    /// MQ10 its signature basis reached 34× the grevlex run's (#961). Only grevlex is routed to it.
    Order,
    /// Conventional F4 may eliminate this input bit-packed
    /// ([`DispatchFeatures::unit_characteristic_two`], with
    /// [`Gf2Elimination`](crate::grobner::Gf2Elimination) other than `Generic` under structured
    /// reduction of batch rows). The signature engine reduces in field arithmetic and has no
    /// packed pass, and no row has been measured where it beats the packed one (#1674).
    Packed,
    /// A quadratic input in [`SIGNATURE_CROSSOVER_VARIABLES`] with a solution at infinity
    /// ([`DispatchFeatures::infinity_witness`]) and either at least
    /// [`SIGNATURE_CROSSOVER_WIDE_WORKERS`] workers, or at least [`SIGNATURE_CROSSOVER_WORKERS`]
    /// and fewer than [`SIGNATURE_CROSSOVER_TERMS`] terms, where the shipping F4's parallel
    /// elimination outruns the signature engine's serial symbolic stage.
    WorkerCrossover,
    /// [`DispatchFeatures::sparse_high_degree`] under
    /// [`SignatureTuning::sparse_high_degree`](super::SignatureTuning::sparse_high_degree) (#1769):
    /// the signature engine's attempt on this shape was slower than the shipping F4 on every
    /// measured row and abandoned on the largest.
    SparseHighDegree,
    /// [`DispatchFeatures::sparse_cubic`] under
    /// [`SignatureTuning::sparse_cubic`](super::SignatureTuning::sparse_cubic) (#1878), on an
    /// input [`SparseHighDegree`](Self::SparseHighDegree) did not already take.
    SparseCubic,
    /// [`DispatchFeatures::partial_bilinear`] under
    /// [`SignatureTuning::bilinear_conventional`](super::SignatureTuning::bilinear_conventional)
    /// (#1850).
    Bilinear,
    /// [`DispatchFeatures::sparse_bilinear`] under
    /// [`SignatureTuning::sparse_bilinear_conventional`](super::SignatureTuning::sparse_bilinear_conventional)
    /// (#1858).
    SparseBilinear,
    /// The signature engine crossed one of its own size limits, which its signature basis and
    /// matrices can reach before the shipping F4's would, and the shipping F4 was run instead with
    /// the wall budget that remained.
    Fallback(F4Error),
}

/// How the signature engine finishes each batch's elimination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cascade {
    /// Design 2's serial cascade pass.
    Serial,
    /// #904's prereduce + claim cascade on the team.
    Parallel,
}

/// The features the rule read. Computed before any solve.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DispatchFeatures {
    /// Variables that appear in some generator.
    pub variables: usize,
    /// Nonzero generators.
    pub generators: usize,
    /// Least total degree over the nonlinear generators; 0 when there are none.
    pub min_nonlinear_degree: u64,
    pub max_degree: u64,
    /// Nonzero terms over the nonzero generators.
    pub terms: usize,
    /// Monomials of degree at most each nonzero generator's degree in `variables` variables,
    /// summed: the terms a fully dense input would have.
    pub monomials: u64,
    /// The caller's worker cap: the larger of the forward and symbolic caps in `F4Options`.
    pub workers: usize,
    /// Bits in the field element's in-memory representation.
    pub field_bits: u32,
    /// The first appearing variable `x_k` whose coordinate point `e_k` is a zero of every
    /// generator's top-degree form, i.e. no top form contains a pure power of `x_k`. Such a point
    /// is a solution at infinity, so the top forms are not a regular sequence (#978).
    pub infinity_witness: Option<usize>,
    /// The field has characteristic two and every coefficient of every generator is one. All
    /// arithmetic then stays in GF(2), so every matrix either engine builds has unit entries.
    pub unit_characteristic_two: bool,
    /// Every nonlinear generator is quadratic, and the appearing variables split into two blocks
    /// so that every degree-two term is a product of one variable from each block: no square and
    /// no product inside a block (#1850). Linear and constant terms are free. An affine bilinear
    /// system is of this shape, and so are the Kipnis-Shamir and support-minors modellings of
    /// MinRank.
    pub bilinear: bool,
    /// The variables each nonzero generator holds, summed over the generators (#1850). Over
    /// `generators * variables` it is the share of the variables a generator holds on average.
    pub generator_variables: usize,
    /// The variables each nonzero generator's top-degree form holds, summed (#1858). On a
    /// bilinear input it counts the variables of each generator's degree-two part, which an
    /// affine part does not widen.
    pub top_variables: usize,
    /// Generators of total degree one.
    pub linear_generators: usize,
}

impl DispatchFeatures {
    /// #2459: the fewest workers at which [`sparse_bilinear_parallel`](Self::sparse_bilinear_parallel)
    /// holds. Eight is the count M45 read [`sparse_bilinear`](Self::sparse_bilinear) at beside
    /// one, and every cell it fired on there was within 1.10 of the faster forced route. On the
    /// row that lost at one worker, `bilinear-7x7-s3-m17-d50`, conventional F4 took 2.11, 1.51,
    /// 1.25 and 1.06 of the signature route's call at one to four workers and 0.96, 0.85 and 0.71
    /// at five, six and eight (development figures, `docs/research/m46-r-rules.md`).
    pub const SPARSE_BILINEAR_MIN_WORKERS: usize = 8;

    /// `terms / monomials`; zero without a nonzero generator.
    pub fn density(&self) -> f64 {
        if self.monomials == 0 {
            0.0
        } else {
            self.terms as f64 / self.monomials as f64
        }
    }

    /// Every nonlinear generator has degree at least [`SIGNATURE_SPARSE_MIN_DEGREE`], and the
    /// input holds fewer than one in [`SIGNATURE_SPARSE_DENSITY`] of [`monomials`](Self::monomials).
    pub fn sparse_high_degree(&self) -> bool {
        self.min_nonlinear_degree >= SIGNATURE_SPARSE_MIN_DEGREE && self.sparse()
    }

    /// As [`sparse_high_degree`](Self::sparse_high_degree), from degree
    /// [`SIGNATURE_SPARSE_CUBIC_MIN_DEGREE`] and at least [`SIGNATURE_SPARSE_CUBIC_WORKERS`]
    /// [`workers`](Self::workers): every nonlinear generator has degree at least 3.
    pub fn sparse_cubic(&self) -> bool {
        self.min_nonlinear_degree >= SIGNATURE_SPARSE_CUBIC_MIN_DEGREE
            && self.workers >= SIGNATURE_SPARSE_CUBIC_WORKERS
            && self.sparse()
    }

    /// [`sparse_cubic`](Self::sparse_cubic), and either at least
    /// [`SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS`] [`workers`](Self::workers) or at least one linear
    /// generator ([`linear_generators`](Self::linear_generators)).
    pub fn sparse_cubic_linear(&self) -> bool {
        self.sparse_cubic()
            && (self.workers >= SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS || self.linear_generators > 0)
    }

    /// Fewer than one in [`SIGNATURE_SPARSE_DENSITY`] of [`monomials`](Self::monomials).
    fn sparse(&self) -> bool {
        (self.terms as u64).saturating_mul(SIGNATURE_SPARSE_DENSITY) < self.monomials
    }

    /// [`bilinear`](Self::bilinear), more generators than variables, and a generator holds under
    /// [`SIGNATURE_BILINEAR_SHARE`] of the variables on average
    /// ([`generator_variables`](Self::generator_variables)). The Kipnis-Shamir modelling of an
    /// overdetermined pencil is the shape: each equation holds the pencil's variables and one
    /// column of the kernel block.
    ///
    /// The generator count keeps square inputs on the signature engine at every worker count:
    /// `gen-phosphorylation-7@p31` (24 in 24, share 0.22) read 1.41 slower on conventional F4 at
    /// one worker and 1.12 at eight, while all 13 Kipnis-Shamir rows read have more generators
    /// than variables (`docs/research/m43-r-adoption.md` §2.3).
    pub fn partial_bilinear(&self) -> bool {
        let (numerator, denominator) = SIGNATURE_BILINEAR_SHARE;
        self.bilinear
            && self.generators > self.variables
            && (self.generator_variables as u64).saturating_mul(denominator)
                < (self.generators as u64)
                    .saturating_mul(self.variables as u64)
                    .saturating_mul(numerator)
    }

    /// [`bilinear`](Self::bilinear), the generators' top-degree forms hold under
    /// [`SIGNATURE_SPARSE_BILINEAR_SHARE`] of the variables on average
    /// ([`top_variables`](Self::top_variables)), there are at least
    /// [`SIGNATURE_SPARSE_BILINEAR_EQUATIONS`] generators a variable, and at least
    /// [`SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES`] variables. The seeded bilinear family with a
    /// sparse bilinear part and more equations than variables is the shape: its affine part holds
    /// every variable, so [`partial_bilinear`](Self::partial_bilinear) does not see it.
    pub fn sparse_bilinear(&self) -> bool {
        let (share_numerator, share_denominator) = SIGNATURE_SPARSE_BILINEAR_SHARE;
        let (equations_numerator, equations_denominator) = SIGNATURE_SPARSE_BILINEAR_EQUATIONS;
        let (generators, variables) = (self.generators as u64, self.variables as u64);
        self.bilinear
            && self.variables >= SIGNATURE_SPARSE_BILINEAR_MIN_VARIABLES
            && (self.top_variables as u64).saturating_mul(share_denominator)
                < generators
                    .saturating_mul(variables)
                    .saturating_mul(share_numerator)
            && generators.saturating_mul(equations_denominator)
                >= variables.saturating_mul(equations_numerator)
    }

    /// [`sparse_bilinear`](Self::sparse_bilinear) at
    /// [`SPARSE_BILINEAR_MIN_WORKERS`](Self::SPARSE_BILINEAR_MIN_WORKERS)
    /// [`workers`](Self::workers) or more (#2459).
    pub fn sparse_bilinear_parallel(&self) -> bool {
        self.workers >= Self::SPARSE_BILINEAR_MIN_WORKERS && self.sparse_bilinear()
    }

    /// More nonzero generators than appearing variables (#2459).
    pub fn overdetermined(&self) -> bool {
        self.generators > self.variables
    }
}

/// What [`f4_signature_reported`] decided, and what deciding cost: the engine, the cascade and the
/// team, each separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureDispatch {
    /// Populated only when the signature engine ran with stage measurement enabled.
    pub signature_attempt: Option<Box<super::SignatureAttempt>>,
    pub route: SignatureRoute,
    /// The signature engine's cascade; `None` when the shipping F4 was chosen before any solve. A
    /// size fallback keeps the cascade the signature engine ran with.
    pub cascade: Option<Cascade>,
    /// Workers the chosen engine was allowed: on the signature route the team, never more than
    /// [`DispatchFeatures::workers`]; on the shipping route the caller's cap, unchanged.
    pub workers: usize,
    /// Whether [`SignatureTuning::ranked_on_bilinear`](super::SignatureTuning::ranked_on_bilinear)
    /// fired: the switch is set, the route is the signature engine's and the input is
    /// [`bilinear`](DispatchFeatures::bilinear). A size fallback keeps it.
    pub ranked_on_bilinear: bool,
    /// Whether [`SignatureTuning::coprime_stop_on_overdetermined`](super::SignatureTuning::coprime_stop_on_overdetermined)
    /// fired: the switch is set, the route is the signature engine's and the input is
    /// [`overdetermined`](DispatchFeatures::overdetermined). A size fallback keeps it.
    pub coprime_stop_on_overdetermined: bool,
    pub features: DispatchFeatures,
    /// Wall time spent computing the features and the decisions.
    pub dispatch: Duration,
}

/// The decisions [`f4_signature`] takes for these generators under `options`, without solving.
///
/// # Errors
/// [`SigF4Error::Unsupported`] for every non-graded order (`Lexicographic`, `Weighted`, `Block`).
pub fn signature_route<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<SignatureDispatch, SigF4Error> {
    // The worker cap first, off the clock: an `Auto` cap reads the process's CPU count once per
    // process (about 100 µs of cgroup files, #752). M31's entry point paid it too, after its
    // clock, and the shipping F4 pays it on its first batch; it is not the rule's cost.
    let workers = caller_workers(options);
    let started = Instant::now();
    engine::graded(order)?;
    let features = scan_features(
        generators,
        workers,
        u32::try_from(8 * std::mem::size_of::<F>()).unwrap_or(u32::MAX),
    );
    let route = if features.min_nonlinear_degree == 0 {
        SignatureRoute::Shipping(ShippingReason::Linear)
    } else if features.variables < SIGNATURE_MIN_VARIABLES
        && (!options.signature.narrow_by_terms || features.terms < SIGNATURE_SMALL_TEAM_TERMS)
    {
        SignatureRoute::Shipping(ShippingReason::Small)
    } else if features.max_degree - features.min_nonlinear_degree > SIGNATURE_MAX_DEGREE_SPREAD {
        SignatureRoute::Shipping(ShippingReason::DegreeSpread)
    } else if order != MonomialOrder::GradedReverseLexicographic {
        SignatureRoute::Shipping(ShippingReason::Order)
    } else if features.unit_characteristic_two && options.reduction.packs_characteristic_two() {
        SignatureRoute::Shipping(ShippingReason::Packed)
    } else if (features.workers >= SIGNATURE_CROSSOVER_WIDE_WORKERS
        || (features.workers >= SIGNATURE_CROSSOVER_WORKERS
            && features.terms < SIGNATURE_CROSSOVER_TERMS))
        && features.max_degree == 2
        && SIGNATURE_CROSSOVER_VARIABLES.contains(&features.variables)
        && features.infinity_witness.is_some()
    {
        SignatureRoute::Shipping(ShippingReason::WorkerCrossover)
    } else if options.signature.sparse_high_degree && features.sparse_high_degree() {
        SignatureRoute::Shipping(ShippingReason::SparseHighDegree)
    } else if options.signature.sparse_cubic
        && features.sparse_cubic()
        && (!options.signature.sparse_cubic_linear || features.sparse_cubic_linear())
    {
        SignatureRoute::Shipping(ShippingReason::SparseCubic)
    } else if options.signature.bilinear_conventional && features.partial_bilinear() {
        SignatureRoute::Shipping(ShippingReason::Bilinear)
    } else if (options.signature.sparse_bilinear_conventional && features.sparse_bilinear())
        || (options.signature.sparse_bilinear_parallel && features.sparse_bilinear_parallel())
    {
        SignatureRoute::Shipping(ShippingReason::SparseBilinear)
    } else {
        SignatureRoute::Signature
    };
    let (cascade, workers) = if route == SignatureRoute::Signature {
        let team = signature_team(&features);
        let cascade = if team > 1 {
            Cascade::Parallel
        } else {
            Cascade::Serial
        };
        (Some(cascade), team)
    } else {
        (None, features.workers)
    };
    Ok(SignatureDispatch {
        signature_attempt: None,
        ranked_on_bilinear: route == SignatureRoute::Signature
            && options.signature.ranked_on_bilinear
            && features.bilinear,
        coprime_stop_on_overdetermined: route == SignatureRoute::Signature
            && options.signature.coprime_stop_on_overdetermined
            && features.overdetermined(),
        route,
        cascade,
        workers,
        features,
        dispatch: started.elapsed(),
    })
}

/// #2755: under this many exponents in all (terms × `N`) the scan runs on the calling thread. It
/// reads about one exponent a tenth of a nanosecond, so this is about half a millisecond of scan,
/// several times a team's start.
const SCAN_TEAM_MIN_EXPONENTS: usize = 1 << 22;

/// The input's features. Bit-identical to the three full-width walks #2642 replaced; the
/// reference is kept as `reference_scan` in the tests.
fn scan_features<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    workers: usize,
    field_bits: u32,
) -> DispatchFeatures {
    scan_features_on(generators, workers, field_bits, SCAN_TEAM_MIN_EXPONENTS)
}

/// [`scan_features`], on a team of `workers` once the input holds `team_min_exponents`
/// exponents. On a wide ring the scan is a read of every exponent from memory (#2753 §4: 0.6 ns a
/// term and variable on the AIR chain), so each generator is read once ([`GeneratorScan::of`]),
/// a team reads generators side by side, and the merge in generator order sees only each
/// generator's variables and products.
fn scan_features_on<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    workers: usize,
    field_bits: u32,
    team_min_exponents: usize,
) -> DispatchFeatures {
    let nonzero: Vec<&MultivariatePolynomial<N, F>> =
        generators.iter().filter(|p| !p.is_zero()).collect();
    let exponents = nonzero
        .iter()
        .map(|p| p.terms().len())
        .sum::<usize>()
        .saturating_mul(N);
    let scans = if workers > 1 && nonzero.len() > 1 && exponents >= team_min_exponents {
        F::run_concurrent(ScanJob {
            generators: &nonzero,
            workers,
        })
        .unwrap_or_else(|job| {
            job.generators
                .iter()
                .map(|&p| GeneratorScan::of(p))
                .collect()
        })
    } else {
        nonzero.iter().map(|&p| GeneratorScan::of(p)).collect()
    };
    let mut used = [false; N];
    // Variables with a pure power in some top form; a nonzero constant covers them all.
    let mut covered = [false; N];
    let mut degrees = Vec::with_capacity(scans.len());
    let mut unit = (F::ONE + F::ONE).is_zero();
    let mut blocks = Blocks::<N>::new();
    let mut features = DispatchFeatures {
        workers,
        field_bits,
        ..DispatchFeatures::default()
    };
    for scan in scans {
        let degree = scan.degree;
        features.generators += 1;
        features.terms += scan.terms;
        if degree == 0 {
            covered = [true; N];
        }
        unit = unit && scan.unit;
        for &k in &scan.covers {
            covered[k as usize] = true;
        }
        blocks.split &= !scan.square;
        for &(a, b) in &scan.products {
            blocks.apart(a as usize, b as usize);
        }
        features.generator_variables += scan.holds.len();
        features.top_variables += scan.top_variables;
        for &k in &scan.holds {
            used[k as usize] = true;
        }
        features.linear_generators += usize::from(degree == 1);
        degrees.push(degree);
        features.max_degree = features.max_degree.max(degree);
        if degree > 1
            && (features.min_nonlinear_degree == 0 || degree < features.min_nonlinear_degree)
        {
            features.min_nonlinear_degree = degree;
        }
    }
    features.variables = used.iter().filter(|&&u| u).count();
    features.infinity_witness = (0..N).find(|&k| used[k] && !covered[k]);
    features.unit_characteristic_two = unit && features.generators > 0;
    features.bilinear = blocks.split && features.max_degree == 2;
    features.monomials = degrees
        .iter()
        .map(|&d| monomials_up_to_degree(features.variables, d))
        .fold(0, u64::saturating_add);
    features
}

/// What the merge in [`scan_features_on`] needs of one nonzero generator.
struct GeneratorScan {
    terms: usize,
    degree: u64,
    /// Every coefficient is one.
    unit: bool,
    /// The variables it holds, ascending.
    holds: Vec<u32>,
    /// Variables its top-degree form holds.
    top_variables: usize,
    /// Variables with a pure power of the generator's degree.
    covers: Vec<u32>,
    /// Some term is the square of one variable.
    square: bool,
    /// `(a, b)` for each term `x_a x_b`, `a < b`, in term order.
    products: Vec<(u32, u32)>,
}

impl GeneratorScan {
    /// One pass over each monomial's nonzero exponents (`Monomial::support`, which skips zeros
    /// sixteen at a time). The degree is known only at the end, so each term's variables are kept
    /// and the top form and pure powers are read from them, not from the monomials again.
    fn of<const N: usize, F: FiniteField>(p: &MultivariatePolynomial<N, F>) -> Self {
        let mut holds = [false; N];
        // Each term's variables, term after term; `ends` holds each term's total and its end.
        let mut support: Vec<u32> = Vec::new();
        let mut ends: Vec<(u64, usize)> = Vec::with_capacity(p.terms().len());
        let mut pure: Vec<(u32, u64)> = Vec::new();
        let mut scan = Self {
            terms: p.terms().len(),
            degree: 0,
            unit: true,
            holds: Vec::new(),
            top_variables: 0,
            covers: Vec::new(),
            square: false,
            products: Vec::new(),
        };
        for (m, c) in p.terms() {
            scan.unit &= *c == F::ONE;
            let mut total = 0u64;
            let mut nonzeros = 0u32;
            let mut first = (0, 0);
            let mut second = (0, 0);
            for (k, e) in m.support() {
                total += u64::from(e);
                holds[k] = true;
                support.push(k as u32);
                nonzeros += 1;
                match nonzeros {
                    1 => first = (k as u32, e),
                    2 => second = (k as u32, e),
                    _ => {}
                }
            }
            match nonzeros {
                1 => {
                    pure.push((first.0, u64::from(first.1)));
                    scan.square |= first.1 == 2;
                }
                2 if first.1 == 1 && second.1 == 1 => scan.products.push((first.0, second.0)),
                _ => {}
            }
            scan.degree = scan.degree.max(total);
            ends.push((total, support.len()));
        }
        let mut top = [false; N];
        let mut start = 0;
        for &(total, end) in &ends {
            if total == scan.degree {
                for &k in &support[start..end] {
                    top[k as usize] = true;
                }
            }
            start = end;
        }
        scan.top_variables = top.iter().filter(|&&t| t).count();
        scan.holds = (0..N).filter(|&k| holds[k]).map(|k| k as u32).collect();
        scan.covers = pure
            .into_iter()
            .filter(|&(_, e)| e == scan.degree)
            .map(|(k, _)| k)
            .collect();
        scan
    }
}

/// [`GeneratorScan::of`] over the generators on a team, for a field that can cross threads.
struct ScanJob<'a, const N: usize, F: FiniteField> {
    generators: &'a [&'a MultivariatePolynomial<N, F>],
    workers: usize,
}

impl<const N: usize, F: FiniteField> crate::fields::ConcurrentJob<F> for ScanJob<'_, N, F> {
    type Output = Vec<GeneratorScan>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        crate::util::team::map(self.workers, self.generators.len(), |index| {
            GeneratorScan::of(self.generators[index])
        })
    }
}

/// The signature engine's team for an input with these features: the caller's count, held to
/// [`SIGNATURE_SMALL_TEAM`] on a short input, one in fewer than [`SIGNATURE_SMALL_TEAM_VARIABLES`]
/// variables and [`SIGNATURE_SMALL_TEAM_TERMS`] terms.
pub(crate) fn signature_team(features: &DispatchFeatures) -> usize {
    if features.variables < SIGNATURE_SMALL_TEAM_VARIABLES
        && features.terms < SIGNATURE_SMALL_TEAM_TERMS
    {
        features.workers.min(SIGNATURE_SMALL_TEAM)
    } else {
        features.workers
    }
}

/// The reduced Gröbner basis under a graded `order`, by the signature engine where the pre-solve
/// dispatch expects it to win and by the shipping F4 elsewhere. The output is the same reduced
/// basis [`crate::grobner::f4_with_options`] returns, coefficient for coefficient.
///
/// From `options` the signature engine takes the wall, basis-size and live-byte budgets, the
/// matrix limits scaled by its own default over F4's (10× at the presets, #1186),
/// [`F4Verification::certify`] with [`F4Verification::max_certify_time`], and a team of at most the
/// larger of the `parallel.forward` and `parallel.symbolic` caps, never more; more than one worker
/// runs its parallel cascade. The shipping route uses `options` unchanged.
///
/// # Performance caveat
/// The dispatch thresholds were fitted to the M31/M32 development corpus, eleven rows in five
/// families. Quadratic inputs go to the shipping F4 only at exactly ten variables and only with a
/// solution at infinity: from four workers under 114 terms, from 16 otherwise. The band was fitted
/// to MQ10 against MQ11 alone (#927) and narrowed by #978; the term count (#1141) agreed with the
/// faster engine on 53 of 60 held-out cells, short of its declared 90%. Other families are not
/// covered.
/// Measure your own systems before preferring this entry point; [`f4_signature_reported`] reports
/// which route ran, on how many workers. Graded-lex always runs the shipping F4
/// ([`ShippingReason::Order`], #961), and so does an input it may eliminate bit-packed
/// ([`ShippingReason::Packed`], #1674).
///
/// ```
/// use zeebra::{
///     fields::Zp32003,
///     grobner::{benchmark_systems::katsura, f4_signature, f4_with_options, F4Options},
///     MonomialOrder,
/// };
///
/// let system = katsura::<7, Zp32003>();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let options = F4Options::default();
/// let basis = f4_signature(&system, order, &options).unwrap();
/// assert_eq!(basis, f4_with_options(&system, order, &options).unwrap().0);
/// ```
///
/// # Errors
/// [`SigF4Error::Unsupported`] for a non-graded order, whatever the dispatch would choose;
/// [`SigF4Error::Budget`] for a crossed budget, a certification stop or a certification failure,
/// in the shipping F4's terms.
///
/// [`F4Verification::certify`]: crate::grobner::F4Verification::certify
/// [`F4Verification::max_certify_time`]: crate::grobner::F4Verification::max_certify_time
pub fn f4_signature<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error> {
    f4_signature_reported(generators, order, options).0
}

/// As [`f4_signature`], with the decisions taken and the dispatch's cost.
///
/// When the dispatch refuses the order, the report's route is [`SignatureRoute::Signature`]
/// with default features, no cascade and no workers: no engine ran.
pub fn f4_signature_reported<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error>,
    SignatureDispatch,
) {
    let (result, report, _) = dispatched(generators, order, options, false, None);
    (result.map(Output::into_polynomials), report)
}

/// What the engine that produced the result counted.
enum Work {
    /// Neither engine ran: the order was refused.
    Refused,
    Signature(Box<SigF4Statistics>),
    Shipping(Box<F4Statistics>),
}

fn dispatched<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    as_columns: bool,
    cancel: Option<&dyn Fn() -> bool>,
) -> (Result<Output<N, F>, SigF4Error>, SignatureDispatch, Work) {
    let started = Instant::now();
    let mut report = match signature_route(generators, order, options) {
        Ok(report) => report,
        Err(refusal) => {
            let report = SignatureDispatch {
                signature_attempt: None,
                route: SignatureRoute::Signature,
                cascade: None,
                workers: 0,
                ranked_on_bilinear: false,
                coprime_stop_on_overdetermined: false,
                features: DispatchFeatures::default(),
                dispatch: started.elapsed(),
            };
            return (Err(refusal), report, Work::Refused);
        }
    };
    if report.route != SignatureRoute::Signature {
        let (result, work) = shipping(generators, order, options, cancel);
        return (result, report, work);
    }
    let mut statistics = SigF4Statistics::default();
    let measured = options.diagnostics.measure_stages.then(Instant::now);
    let result = engine::run_as(
        generators,
        order,
        &routed_options::<F>(options, &report),
        &mut statistics,
        None,
        as_columns,
        cancel,
        None,
    );
    if let Some(clock) = measured {
        report.signature_attempt = Some(Box::new(super::SignatureAttempt {
            wall: clock.elapsed(),
            peak_live_bytes: statistics.claim_peak_live_bytes,
            stop: match &result {
                Err(SigF4Error::Budget(error)) => Some(*error),
                _ => None,
            },
            batches: std::mem::take(&mut statistics.batch_series),
        }));
    }
    match result {
        Err(SigF4Error::Budget(limit))
            if is_signature_size_limit(&limit)
                || (options.signature.resident_live_share && is_watched_resident_stop(&limit)) =>
        {
            let remaining = options
                .limits
                .max_wall_time
                .map(|budget| budget.saturating_sub(started.elapsed()));
            let fallback = F4Options {
                limits: F4Limits {
                    max_wall_time: remaining,
                    ..options.limits
                },
                ..options.clone()
            };
            report.route = SignatureRoute::Shipping(ShippingReason::Fallback(limit));
            let (result, work) = shipping(generators, order, &fallback, cancel);
            (result, report, work)
        }
        result => (result, report, Work::Signature(Box::new(statistics))),
    }
}

/// What [`crate::grobner::f4_reported`] returns before its return type is applied: the basis or the budget
/// crossed, and the work done.
pub(crate) type Reported<const N: usize, F> = (Result<Output<N, F>, F4Error>, F4Statistics);

/// [`GradedEngine::Adaptive`](crate::grobner::GradedEngine::Adaptive) for the conventional entry
/// points: `None` for an order the signature engine refuses, for a batch budget, or for a
/// Hilbert-driven pair mode, which then run conventional F4. Under `as_columns` the signature route's basis stays in rows (#1342).
pub(crate) fn adaptive_f4<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    as_columns: bool,
    cancel: Option<&dyn Fn() -> bool>,
) -> Option<Reported<N, F>> {
    engine::graded(order).ok()?;
    // Budgets counted in conventional F4's batches have no signature-engine meaning, and a
    // Hilbert-driven mode acts on conventional F4's pair queue.
    if options.limits.max_batches.is_some()
        || options.pairs.max_pairs_per_batch.is_some()
        || options.pairs.hilbert != HilbertSelection::Off
    {
        return None;
    }
    let (result, mut report, work) = dispatched(generators, order, options, as_columns, cancel);
    // Statistics carry a clock only under `measure_stages`, so two runs' compare equal.
    if !options.diagnostics.measure_stages {
        report.dispatch = Duration::ZERO;
    }
    let result = match result {
        Ok(basis) => Ok(basis),
        Err(SigF4Error::Budget(error)) => Err(error),
        Err(SigF4Error::Unsupported { .. }) => return None,
    };
    let mut statistics = match work {
        Work::Shipping(statistics) => *statistics,
        Work::Signature(work) => {
            statistics::conventional_terms::<F>(&work, options.diagnostics.measure_stages)
        }
        Work::Refused => return None,
    };
    statistics.graded_route = Some(report);
    Some((result, statistics))
}

/// The larger of the forward and symbolic worker caps in `options`.
fn caller_workers(options: &F4Options) -> usize {
    options
        .parallel
        .forward
        .max_workers()
        .max(options.parallel.symbolic.workers())
}

/// The signature engine's budgets, read from the shipping F4's options, on `workers` threads.
///
/// The live budget is the smaller of `max_live_bytes` and the live-entry allowance in bytes, so a
/// tightened `max_live_nonzeros` binds here too; at the presets the two are equal.
///
/// The matrix limits are scaled by the ratio of the signature engine's default to F4's (#1186):
/// the caller's limits are sized for conventional F4's matrices, and held to them unscaled the
/// signature engine stopped on Noon-10 at 200,000 rows, where it completes at 526,074. Under a
/// memory ceiling the ratio is the policy's (#1730).
pub(super) fn signature_options<F: FiniteField>(
    options: &F4Options,
    workers: usize,
) -> SigF4Options {
    let live = options
        .live_entry_allowance::<F>()
        .saturating_mul(F4Options::bytes_per_entry::<F>())
        .min(options.limits.max_live_bytes);
    let (max_matrix_rows, max_matrix_columns) =
        crate::grobner::ResourcePolicy::signature_matrix_caps(&options.limits);
    SigF4Options {
        max_wall_time: options.limits.max_wall_time,
        max_basis_elements: options.limits.max_basis_elements,
        max_matrix_rows,
        max_matrix_columns,
        memory_ceiling: options.limits.memory_ceiling,
        certify: options.verification.certify,
        max_certify_time: options.verification.max_certify_time,
        workers,
        parallel_cascade: workers > 1,
        max_live_bytes: Some(live),
        tuning: options.signature,
        small_prime_lane: options.lanes.small_prime_lane,
        lane_min_entries: options.lanes.min_entries,
        measure_stages: options.diagnostics.measure_stages,
        ..SigF4Options::default()
    }
}

/// [`signature_options`] for the team `report` decided, with the ranked cascade set where
/// [`SignatureDispatch::ranked_on_bilinear`] fired and the coprime stop where
/// [`SignatureDispatch::coprime_stop_on_overdetermined`] did.
pub(super) fn routed_options<F: FiniteField>(
    options: &F4Options,
    report: &SignatureDispatch,
) -> SigF4Options {
    let mut signature = signature_options::<F>(options, report.workers);
    signature.tuning.ranked_cascade |= report.ranked_on_bilinear;
    signature.tuning.coprime_stop |= report.coprime_stop_on_overdetermined;
    signature
}

/// Limits on quantities the signature engine holds more of than the shipping F4 does: its
/// signature basis outgrows the reduced one, and its batches are its own.
fn is_signature_size_limit(error: &F4Error) -> bool {
    matches!(
        error,
        F4Error::TooManyBasisElements { .. }
            | F4Error::TooManyRows { .. }
            | F4Error::TooManyColumns { .. }
            | F4Error::TooManyLiveBytes { .. }
            | F4Error::DegreeTooLarge { .. }
    )
}

/// #1759: under [`super::SignatureTuning::resident_live_share`] the resident size stops a batch
/// where the live share did, so the dispatcher leaves the signature route from it as well. The
/// conventional leg reads the resident size before its first batch.
fn is_watched_resident_stop(error: &F4Error) -> bool {
    matches!(error, F4Error::MemoryCeilingExceeded { limit, ceiling, .. }
        if *limit != crate::grobner::ResourcePolicy::from_memory_ceiling(*ceiling).resident_limit())
}

/// Conventional F4 with the graded-engine option cleared, so a shipping route never dispatches
/// again.
fn shipping<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    cancel: Option<&dyn Fn() -> bool>,
) -> (Result<Output<N, F>, SigF4Error>, Work) {
    let conventional = F4Options {
        reduction: F4Reduction {
            graded_engine: GradedEngine::Conventional,
            ..options.reduction
        },
        ..options.clone()
    };
    let (result, statistics) = f4_cancellable_reported(generators, order, &conventional, cancel);
    (
        result.map(Output::Polynomials).map_err(SigF4Error::Budget),
        Work::Shipping(Box::new(statistics)),
    )
}

/// #1850: a two-colouring of the variables, built one degree-two term at a time. A union-find
/// that keeps each variable's parity against its root; `split` turns false at a square or at a
/// product whose two variables are already in one block.
struct Blocks<const N: usize> {
    parent: [usize; N],
    parity: [bool; N],
    split: bool,
}

impl<const N: usize> Blocks<N> {
    fn new() -> Self {
        Self {
            parent: std::array::from_fn(|v| v),
            parity: [false; N],
            split: true,
        }
    }

    /// The root of `v` and `v`'s parity against it, compressing the path.
    fn find(&mut self, v: usize) -> (usize, bool) {
        let (mut root, mut parity) = (v, false);
        while self.parent[root] != root {
            parity ^= self.parity[root];
            root = self.parent[root];
        }
        let (mut at, mut along) = (v, parity);
        while at != root {
            let (next, step) = (self.parent[at], self.parity[at]);
            (self.parent[at], self.parity[at]) = (root, along);
            along ^= step;
            at = next;
        }
        (root, parity)
    }

    /// `a` and `b` belong to different blocks.
    fn apart(&mut self, a: usize, b: usize) {
        let ((ra, pa), (rb, pb)) = (self.find(a), self.find(b));
        if ra == rb {
            self.split &= pa != pb;
        } else {
            (self.parent[ra], self.parity[ra]) = (rb, pa == pb);
        }
    }
}

mod statistics;
#[cfg(test)]
mod tests;
