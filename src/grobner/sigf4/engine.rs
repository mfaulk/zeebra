//! The batched F4-RB main loop (RFC §9 design 1; Lairez Algorithm 8, EF Algorithm 4).

use std::{
    borrow::Cow,
    cmp::Ordering,
    collections::{BTreeMap, HashSet, VecDeque},
    mem::size_of,
    sync::{
        atomic::{AtomicUsize, Ordering as AtomicOrdering},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};

use super::sketch::{PivotRows, Verdict};
#[cfg(any(test, feature = "research-sigf4"))]
use super::HeldBytes;
use super::{
    claim::{Claim, Kind, Outcome, Stop},
    row_reuse::RowReuse,
    signature::{divides, mask, Signature, SyzygySource, SyzygyStore},
    symbolic_team,
    table::{hash, MonomialTable},
    SigF4Error, SigF4Options, SigF4Statistics, TablePrefetch,
};
use crate::{
    fields::{ConcurrentJob, PreparedFactor},
    grobner::{
        buchberger::{minimal_basis_for_interreduction, reduce_grobner_basis_until},
        column_basis::Output,
        divmask::rejects,
        f4::{
            certify_f4_output_with_workers, certify_f4_output_within,
            interreduce::{
                interreduce_by_matrix_with, MatrixInterreductionAborted,
                MatrixInterreductionMethod, MatrixInterreductionReport,
            },
            F4Error, F4Options,
        },
        resource_policy::ResidentWatch,
    },
    linalg::lane::{
        annihilator::RowRef, BandLead, BandRow, Lane, LaneBand, LaneRow, LaneWorkspace,
        SharedLaneColumns, BAND_ROWS,
    },
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

#[cfg(feature = "research-sigf4-replay")]
#[path = "symbolic_replay.rs"]
pub mod symbolic_replay;

#[path = "interreduce.rs"]
mod columns;

#[path = "coprime_stop.rs"]
mod coprime_stop;

#[path = "lead_ideal.rs"]
mod lead_ideal;

#[path = "lead_index.rs"]
mod lead_index;

#[path = "pairs_team.rs"]
mod pairs_team;

pub(super) const NONE: u32 = u32::MAX;

/// The reducer search scans at most this many elements added since a column's cached search
/// before it considers the lead index (#1434).
const SCAN_AT_MOST: u32 = 32;

/// A lead index entry visited costs about this many lead masks scanned: the index is asked only
/// when the elements to scan outnumber its mean entries per query this many times (#1434). Read
/// on x86-64 (`docs/research/m37-reducer-index.md` §5): Noon-9's symbolic stage is flat from 8 to
/// 16 and loses most of the index's gain at 32.
const VISIT_COST: u64 = 8;

/// #1273: one batch's reducer reuse, from which the next batch's is predicted. Putting a batch
/// in lane form costs one pass over its entries, and only products repay it.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct LaneReuse {
    pub(super) products: u64,
    pub(super) targets: u64,
    pub(super) entries: u64,
}

impl LaneReuse {
    /// Whether a batch of `targets` targets is predicted to spend at least `min_reuse` products
    /// per entry, at this batch's products per entry and per target. Nothing is predicted from an
    /// empty batch, so a run's first batch is admitted only at `min_reuse == 0`.
    pub(super) fn admits(self, targets: usize, min_reuse: u64) -> bool {
        let predicted = u128::from(self.products) * targets as u128;
        let needed = u128::from(min_reuse) * u128::from(self.targets) * u128::from(self.entries);
        min_reuse == 0 || (needed > 0 && predicted >= needed)
    }

    /// #1407: whether a batch over `ncols` columns should find its nonzero columns by scanning
    /// (`Workspace::scanning`) and not by a touched word per product. A scan visits up to `ncols`
    /// cells per target, and saves a load, an OR and a store per product, so it pays when the
    /// batch before spent at least one product per [`SCAN_CELLS_PER_PRODUCT`] columns on each
    /// target. Nothing is predicted from an empty batch, so a run's first batch never scans.
    pub(super) fn scans(self, ncols: usize) -> bool {
        self.targets > 0
            && u128::from(self.products) * u128::from(SCAN_CELLS_PER_PRODUCT)
                >= u128::from(self.targets) * ncols as u128
    }
}

/// #1407: how many scanned cells one product's saved bookkeeping pays for. Measured, not derived:
/// see `docs/research/reducer-column-scan.md`.
pub(super) const SCAN_CELLS_PER_PRODUCT: u64 = 4;

/// A row after reduction: its remaining entries in column order, and the products spent.
pub(super) type Reduced<F> = (Vec<(u32, F)>, u64);

/// A signed basis element: `(s(α), ᾱ)` with `ᾱ` monic and its terms in descending order.
struct Element<const N: usize, F> {
    sig: Signature<N>,
    lead: Monomial<N>,
    terms: Terms<N, F>,
}

/// An element's terms: by default each monomial with its coefficient and additive hash; under
/// [`super::SignatureTuning::id_terms`] (#1240) each monomial's run-wide table id beside its coefficient,
/// the monomial and hash read back from the table. Every term is a batch column, so already
/// interned. The coefficients are counted so that a batch's reducer rows can read them in place
/// ([`super::SignatureTuning::shared_coefficients`], #1415); nothing writes them after the element is made.
enum Terms<const N: usize, F> {
    Full {
        terms: Vec<(Monomial<N>, F)>,
        hashes: Vec<u64>,
    },
    Ids {
        ids: Vec<u32>,
        coeffs: Arc<[F]>,
    },
}

impl<const N: usize, F: FiniteField> Terms<N, F> {
    fn view(&self) -> View<'_, N, F> {
        match self {
            Terms::Full { terms, hashes } => View::Full(terms, hashes),
            Terms::Ids { ids, coeffs } => View::Ids(ids, coeffs),
        }
    }

    fn len(&self) -> usize {
        self.view().len()
    }

    /// The terms as `(monomial, coefficient)`, borrowed by default and built from the table
    /// under id-backed terms: for the low-traffic readers (materialization, checks, handoff).
    fn pairs<'a>(&'a self, table: &MonomialTable<N>) -> Cow<'a, [(Monomial<N>, F)]> {
        match self {
            Terms::Full { terms, .. } => Cow::Borrowed(terms),
            Terms::Ids { ids, coeffs } => Cow::Owned(
                ids.iter()
                    .zip(coeffs.iter())
                    .map(|(&id, &c)| (*table.mono(id), c))
                    .collect(),
            ),
        }
    }

    /// The full terms, for #933's symbolic replay, which reads monomials off its own threads
    /// without the table; it is not run under id-backed terms.
    #[cfg(feature = "research-sigf4-replay")]
    fn full(&self) -> &[(Monomial<N>, F)] {
        match self {
            Terms::Full { terms, .. } => terms,
            Terms::Ids { .. } => panic!("symbolic replay runs without SigF4Options::id_terms"),
        }
    }

    /// Heap bytes holding the terms.
    fn bytes(&self) -> usize {
        match self {
            Terms::Full { terms, hashes } => {
                terms.capacity() * size_of::<(Monomial<N>, F)>()
                    + hashes.capacity() * size_of::<u64>()
            }
            Terms::Ids { ids, coeffs } => {
                ids.capacity() * size_of::<u32>() + coeffs.len() * size_of::<F>()
            }
        }
    }

    /// Drops the terms and their storage; the element keeps its lead and signature.
    fn release(&mut self) {
        *self = match self {
            Terms::Full { .. } => Terms::Full {
                terms: Vec::new(),
                hashes: Vec::new(),
            },
            Terms::Ids { .. } => Terms::Ids {
                ids: Vec::new(),
                coeffs: Arc::from(Vec::new()),
            },
        };
    }

    /// The coefficients themselves, to hold beside the element: id-backed terms only.
    fn shared_coefficients(&self) -> Option<Arc<[F]>> {
        match self {
            Terms::Full { .. } => None,
            Terms::Ids { coeffs, .. } => Some(Arc::clone(coeffs)),
        }
    }

    /// Bytes of additive hashes, which [`SigF4Statistics::signature_metadata_bytes`] counts.
    fn hash_bytes(&self) -> usize {
        match self {
            Terms::Full { hashes, .. } => hashes.len() * size_of::<u64>(),
            Terms::Ids { .. } => 0,
        }
    }
}

/// Terms a [`TablePrefetch::Batched`] group hints before interning them (#1410).
const PREFETCH_BATCH: usize = 16;

/// A row source's terms, borrowed: an input's or an element's (`Terms`).
#[derive(Clone, Copy)]
enum View<'a, const N: usize, F> {
    Full(&'a [(Monomial<N>, F)], &'a [u64]),
    Ids(&'a [u32], &'a [F]),
}

impl<'a, const N: usize, F: FiniteField> View<'a, N, F> {
    fn len(self) -> usize {
        match self {
            View::Full(_, hashes) => hashes.len(),
            View::Ids(ids, _) => ids.len(),
        }
    }

    fn lead_hash(self, table: &MonomialTable<N>) -> u64 {
        match self {
            View::Full(_, hashes) => hashes[0],
            View::Ids(ids, _) => table.hash_of(ids[0]),
        }
    }

    /// `mult · lead`'s run-wide id and its batch-local id: [`Self::intern_times`]'s first term,
    /// for a caller that needs the id. `hm` must be `hash(mult)`.
    fn intern_lead(
        self,
        table: &mut MonomialTable<N>,
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
    ) -> (u32, u32) {
        let (m, h) = match self {
            View::Full(terms, hashes) => (terms[0].0 * *mult, hashes[0]),
            View::Ids(ids, _) => (*table.mono(ids[0]) * *mult, table.hash_of(ids[0])),
        };
        let id = table.find_or_insert(m, h.wrapping_add(hm));
        (id, table.local(id, work))
    }

    /// #1608: the rest of a row whose lead handle `row` holds, from the previous batch's handles
    /// when it built the row and by [`Self::intern_times`] otherwise; either way the row is kept
    /// for the next batch. `lead` is the lead's run-wide id and `source` the row's source word.
    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn intern_rest_reusing(
        self,
        reuse: &mut RowReuse,
        table: &mut MonomialTable<N>,
        (lead, source, reducer): (u32, u32, bool),
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
        row: &mut Vec<u32>,
    ) {
        let served = match reuse.find(lead, source, self.len()) {
            Some((handles, ids)) => {
                row.extend(
                    handles
                        .iter()
                        .map(|&h| table.local(ids[usize::from(h)], work)),
                );
                handles.len()
            }
            None => {
                self.intern_times(table, 1, mult, hm, work, row);
                0
            }
        };
        reuse.keep((lead, source, reducer), row, served, work.len());
    }

    /// The sparse row `(column(handle), coefficient)`, one handle per term in term order.
    #[inline]
    fn entries(self, handles: Vec<u32>, column: impl Fn(u32) -> u32) -> Vec<(u32, F)> {
        match self {
            View::Full(terms, _) => handles
                .into_iter()
                .zip(terms)
                .map(|(h, (_, c))| (column(h), *c))
                .collect(),
            View::Ids(_, coeffs) => handles
                .into_iter()
                .zip(coeffs)
                .map(|(h, c)| (column(h), *c))
                .collect(),
        }
    }

    /// Term `k`'s monomial.
    fn mono(self, table: &MonomialTable<N>, k: usize) -> Monomial<N> {
        match self {
            View::Full(terms, _) => terms[k].0,
            View::Ids(ids, _) => *table.mono(ids[k]),
        }
    }

    /// [`View::intern_times`] for the symbolic-split instrument (#939): the products of the terms
    /// from `from` on go to `scratch`, then each is interned, with a clock on each half. The
    /// products are read from the terms inside the first clock and nothing else is built per
    /// row (#1576), so under id-backed terms that clock holds the table reads of each term's
    /// monomial and hash, which the shipping path does inside its interning. Packed keys and
    /// prefetching are not taken here.
    #[cfg(feature = "research-sigf4-split")]
    #[allow(clippy::too_many_arguments)]
    fn intern_times_split(
        self,
        table: &mut MonomialTable<N>,
        from: usize,
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
        row: &mut Vec<u32>,
        scratch: &mut Vec<(Monomial<N>, u64)>,
        split: &mut super::SymbolicSplit,
    ) {
        let clock = Instant::now();
        scratch.clear();
        match self {
            View::Full(terms, hashes) => scratch.extend(
                terms[from..]
                    .iter()
                    .zip(&hashes[from..])
                    .map(|((m, _), &h)| (*m * *mult, h.wrapping_add(hm))),
            ),
            View::Ids(ids, _) => scratch.extend(
                ids[from..]
                    .iter()
                    .map(|&id| (*table.mono(id) * *mult, table.hash_of(id).wrapping_add(hm))),
            ),
        }
        let products = Instant::now();
        row.extend(scratch.iter().map(|&(m, h)| table.intern(m, h, work)));
        split.interning += products.elapsed();
        split.multiply += products - clock;
        split.terms += scratch.len() as u64;
    }

    /// Interns `mult · term` for each term from `from` on, pushing each one's batch-local id.
    /// `hm` must be `hash(mult)`.
    #[inline]
    fn intern_times(
        self,
        table: &mut MonomialTable<N>,
        from: usize,
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
        row: &mut Vec<u32>,
    ) {
        match self {
            View::Full(terms, hashes) => {
                let (terms, hashes) = (&terms[from..], &hashes[from..]);
                match table.prefetch_mode() {
                    TablePrefetch::Off => {
                        for ((m, _), &h) in terms.iter().zip(hashes) {
                            row.push(table.intern(*m * *mult, h.wrapping_add(hm), work));
                        }
                    }
                    TablePrefetch::Rolling(d) => {
                        for &h in hashes.iter().take(d) {
                            table.prefetch_home(h.wrapping_add(hm));
                        }
                        for (k, ((m, _), &h)) in terms.iter().zip(hashes).enumerate() {
                            if let Some(&ahead) = hashes.get(k + d) {
                                table.prefetch_home(ahead.wrapping_add(hm));
                            }
                            row.push(table.intern(*m * *mult, h.wrapping_add(hm), work));
                        }
                    }
                    TablePrefetch::Batched => {
                        for (terms, hashes) in terms
                            .chunks(PREFETCH_BATCH)
                            .zip(hashes.chunks(PREFETCH_BATCH))
                        {
                            for &h in hashes {
                                table.prefetch_home(h.wrapping_add(hm));
                            }
                            for ((m, _), &h) in terms.iter().zip(hashes) {
                                row.push(table.intern(*m * *mult, h.wrapping_add(hm), work));
                            }
                        }
                    }
                }
            }
            View::Ids(ids, _) => match table.pack(mult) {
                None => {
                    let ids = &ids[from..];
                    match table.prefetch_mode() {
                        TablePrefetch::Off => {
                            for &id in ids {
                                row.push(table.intern_times(id, mult, hm, work));
                            }
                        }
                        // A term's home slot needs its entry's hash, so the entry is hinted
                        // twice as far ahead as the slot.
                        TablePrefetch::Rolling(d) => {
                            for &id in ids.iter().take(2 * d) {
                                table.prefetch_entry(id);
                            }
                            for &id in ids.iter().take(d) {
                                table.prefetch_home(table.hash_of(id).wrapping_add(hm));
                            }
                            for (k, &id) in ids.iter().enumerate() {
                                if let Some(&far) = ids.get(k + 2 * d) {
                                    table.prefetch_entry(far);
                                }
                                if let Some(&near) = ids.get(k + d) {
                                    table.prefetch_home(table.hash_of(near).wrapping_add(hm));
                                }
                                row.push(table.intern_times(id, mult, hm, work));
                            }
                        }
                        TablePrefetch::Batched => {
                            for chunk in ids.chunks(PREFETCH_BATCH) {
                                for &id in chunk {
                                    table.prefetch_entry(id);
                                }
                                for &id in chunk {
                                    table.prefetch_home(table.hash_of(id).wrapping_add(hm));
                                }
                                for &id in chunk {
                                    row.push(table.intern_times(id, mult, hm, work));
                                }
                            }
                        }
                    }
                }
                Some(key) => {
                    for &id in &ids[from..] {
                        row.push(table.intern_times_packed(id, mult, key, hm, work));
                    }
                }
            },
        }
    }
}

#[cfg(feature = "research-adjacent")]
impl<const N: usize, F: FiniteField> super::adjacent::RowTerms<N> for View<'_, N, F> {
    fn len(self) -> usize {
        View::len(self)
    }

    /// [`View::intern_times`] with the prefetch off: the same lookup a term, hashed or packed
    /// (#1608). The table's prefetch modes are not honoured here.
    #[inline]
    fn intern_range(
        self,
        table: &mut MonomialTable<N>,
        (from, to): (usize, usize),
        mult: &Monomial<N>,
        hm: u64,
        work: &mut Vec<u32>,
        out: &mut Vec<u32>,
        kept: &mut Vec<u32>,
    ) {
        match self {
            View::Full(terms, hashes) => {
                for ((m, _), &h) in terms[from..to].iter().zip(&hashes[from..to]) {
                    let id = table.find_or_insert(*m * *mult, h.wrapping_add(hm));
                    kept.push(id);
                    out.push(table.local(id, work));
                }
            }
            View::Ids(ids, _) => match table.pack(mult) {
                None => {
                    for &id in &ids[from..to] {
                        let (id, local) = table.intern_times_id(id, mult, hm, work);
                        kept.push(id);
                        out.push(local);
                    }
                }
                Some(key) => {
                    for &id in &ids[from..to] {
                        let (id, local) = table.intern_times_packed_id(id, mult, key, hm, work);
                        kept.push(id);
                        out.push(local);
                    }
                }
            },
        }
    }
}

/// What a pending signature reduces: an input, or `mult·element` (the pair's larger half), where
/// `mult = sig / s(element)` and the smaller half is `(lcm / lm(other))·other`. Multipliers are
/// recomputed when the batch reads them, which keeps a pending entry at a third of its size.
#[derive(Clone, Copy, Debug)]
enum Source {
    Input(u32),
    Pair { element: u32, other: u32 },
}

#[derive(Clone, Copy)]
struct Pending<const N: usize> {
    sig: Signature<N>,
    source: Source,
}

/// Ascending by signature, ties in arrival order. Outside the engine so that it is compiled once
/// per `N` (#1546).
fn sort_pending<const N: usize>(entries: &mut [Pending<N>], order: MonomialOrder) {
    entries.sort_by(|a, b| a.sig.cmp_in(&b.sig, order));
}

/// One row of a batch matrix: `mult · source` with signature `sig`.
struct Row<const N: usize> {
    sig: Signature<N>,
    mult: Monomial<N>,
    source: RowSource,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RowSource {
    Input(usize),
    Element(u32),
}

/// #1608's source word: an input index with the top bit set, or a basis element id.
fn reuse_source(source: RowSource) -> u32 {
    match source {
        RowSource::Input(i) => i as u32 | 1 << 31,
        RowSource::Element(id) => id,
    }
}

/// #1075's buffer key for a row source: inputs with the top bit set, elements by id.
#[cfg(feature = "research-adjacent")]
fn source_key(source: RowSource) -> super::adjacent::SourceKey {
    match source {
        RowSource::Input(i) => i as u64 | 1 << 63,
        RowSource::Element(id) => u64::from(id),
    }
}

struct Engine<'a, const N: usize, F: FiniteField> {
    order: MonomialOrder,
    options: &'a SigF4Options,
    inputs: Vec<Vec<(Monomial<N>, F)>>,
    input_hashes: Vec<Vec<u64>>,
    basis: Vec<Element<N, F>>,
    /// `mask(lead)` per basis element, apart from the elements so the reducer scan reads eight
    /// bytes per element.
    lead_masks: Vec<u64>,
    /// The leads, indexed for the reducer search's fresh lookups (#1434).
    lead_index: lead_index::LeadIndex<N>,
    /// The lead index's entries visited and queries answered, for the reducer search's choice.
    index_work: (u64, u64),
    /// Per signature index, the elements in insertion order with their signature masks.
    by_index: Vec<Vec<(u64, u32)>>,
    /// Per element, its place in the sig-lead ratio order (`ratio_cmp`), equal ratios sharing
    /// one: comparing two ratios is one integer comparison (Roune–Stillman 2012 §3.4).
    ratio_rank: Vec<u32>,
    /// The elements in ascending ratio order, to place the next one.
    by_ratio: Vec<u32>,
    /// #1806: each element's signature and lead apart from its terms, for the team's pair loops;
    /// filled only under [`SignatureTuning::pairs_team`](super::SignatureTuning::pairs_team).
    pair_keys: Vec<(Signature<N>, Monomial<N>)>,
    syzygies: SyzygyStore<N>,
    queue: BTreeMap<QueueKey, Vec<Pending<N>>>,
    pending: usize,
    /// Elements inserted with a lead no earlier lead divides (#1140).
    new_leads: usize,
    /// Every column monomial of the run, with its least-ratio reducer search cached.
    table: MonomialTable<N>,
    /// Under id-backed terms, the current batch's run-wide id per column (#1240).
    column_ids: Vec<u32>,
    wall: Option<(Instant, Duration)>,
    /// The batch before this one, for the 31-bit lane's rule.
    lane_reuse: LaneReuse,
    /// #1184: the Monte Carlo zero test's state for this call, when the options carry one.
    sketch: Option<super::sketch::SketchRun>,
    stats: &'a mut SigF4Statistics,
    #[cfg(feature = "research-sigf4-usage")]
    usage: super::usage::UsageLog<N>,
    #[cfg(feature = "research-reuse")]
    reuse: Option<crate::grobner::reuse_census::ReuseCensus<N, Signature<N>>>,
    #[cfg(feature = "research-reuse")]
    tail_store: Option<super::tail_store::TailStoreCensus<N>>,
    #[cfg(feature = "research-adjacent")]
    adjacent: Option<super::adjacent::Adjacent<N>>,
    /// #1638: the store calls and clocks of the insertion round under way.
    #[cfg(feature = "research-stage-census")]
    stage_round: Option<super::stage_census::RoundLog<N>>,
    /// #1637: the outcomes of a cascade the batch being redone was abandoned with.
    #[cfg(feature = "research-abandon-census")]
    abandoned: Option<Vec<super::abandon_census::Outcome<F>>>,
    row_reuse: Option<RowReuse>,
    live_watch: Option<Arc<ResidentWatch>>,
    /// The workers this batch runs on: [`team_for`] of the work before it.
    team: usize,
    /// Matrix entries built by the batches so far.
    work: u64,
}

#[cfg(feature = "research-sigf4-variants")]
type QueueKey = (u32, u64);
#[cfg(not(feature = "research-sigf4-variants"))]
type QueueKey = u64;

fn queue_degree(key: QueueKey) -> u64 {
    #[cfg(feature = "research-sigf4-variants")]
    return key.1;
    #[cfg(not(feature = "research-sigf4-variants"))]
    key
}

pub(super) fn run<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    stats: &mut SigF4Statistics,
) -> Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error> {
    refuse_sketch(options)?;
    run_to(generators, order, options, stats, None)
}

/// The exact entry points' refusal of [`SigF4Options::sketch_zeros`] (#1184).
pub(super) fn refuse_sketch(options: &SigF4Options) -> Result<(), SigF4Error> {
    match options.sketch_zeros {
        Some(_) => Err(SigF4Error::Unsupported {
            reason: "sketch_zeros is accepted only by sig_f4_monte_carlo, whose result says it \
                     is probabilistic",
        }),
        None => Ok(()),
    }
}

/// A stopped prefix (#1324): the degree finished, the signature basis's size, and the carry's
/// seed for a conventional leg the caller runs.
pub(super) type Exported<const N: usize, F> = (u64, usize, Vec<MultivariatePolynomial<N, F>>);

/// As [`run`]. With `exported` given, a run that reaches `research.carry`'s boundary fills
#[cfg_attr(not(feature = "research-sigf4"), allow(unused_variables))]
pub(super) fn run_to<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    stats: &mut SigF4Statistics,
    exported: Option<&mut Option<Exported<N, F>>>,
) -> Result<Vec<MultivariatePolynomial<N, F>>, SigF4Error> {
    run_as(generators, order, options, stats, exported, false, None).map(Output::into_polynomials)
}

/// [`run_to`] with the column-space interreduction's rows left as they are under `as_columns`
/// (#1342). Every other route returns polynomials whatever the flag.
#[cfg_attr(not(feature = "research-sigf4"), allow(unused_variables))]
pub(super) fn run_as<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    stats: &mut SigF4Statistics,
    exported: Option<&mut Option<Exported<N, F>>>,
    as_columns: bool,
    cancel: Option<&dyn Fn() -> bool>,
) -> Result<Output<N, F>, SigF4Error> {
    let started = Instant::now();
    #[cfg(feature = "research-sigf4-split")]
    let inputs_clock = Instant::now();
    graded(order)?;
    if order == MonomialOrder::GradedLexicographic && !options.allow_graded_lex {
        return Err(SigF4Error::Unsupported {
            reason: "graded-lex needs SigF4Options::allow_graded_lex (#961)",
        });
    }

    let mut inputs: Vec<Vec<(Monomial<N>, F)>> = Vec::new();
    for p in generators.iter().filter(|p| !p.is_zero()) {
        let terms = sorted_monic(p, order);
        if !inputs.contains(&terms) {
            inputs.push(terms);
        }
    }
    if inputs.is_empty() {
        return Ok(Output::Polynomials(Vec::new()));
    }
    if options.sketch_zeros.is_some() && options.parallel_cascade {
        return Err(SigF4Error::Unsupported {
            reason: "the sketch zero test runs in the serial cascade only",
        });
    }
    #[cfg(any(test, feature = "research-sigf4"))]
    if options.research.false_zero.is_some() && options.parallel_cascade {
        return Err(SigF4Error::Unsupported {
            reason: "a #1309 false zero is injected in the serial pass only",
        });
    }
    #[cfg(feature = "research-sigf4-variants")]
    let _variant = {
        if options.research.variant != Default::default()
            && (options.workers > 1 || options.parallel_cascade)
        {
            return Err(SigF4Error::Unsupported {
                reason: "a #1194 variant runs on one worker",
            });
        }
        super::variants::Scope::new(options.research.variant)
    };

    let mut engine = Engine {
        order,
        options,
        by_index: vec![Vec::new(); inputs.len()],
        ratio_rank: Vec::new(),
        pair_keys: Vec::new(),
        by_ratio: Vec::new(),
        syzygies: if options.syzygy_levels {
            SyzygyStore::with_levels(inputs.len())
        } else {
            SyzygyStore::new(inputs.len())
        },
        basis: Vec::new(),
        lead_masks: Vec::new(),
        lead_index: lead_index::LeadIndex::default(),
        index_work: (0, 0),
        queue: BTreeMap::new(),
        pending: 0,
        new_leads: 0,
        table: MonomialTable::new(options.packed_keys).with_prefetch(options.table_prefetch),
        column_ids: Vec::new(),
        wall: options.max_wall_time.map(|budget| (started, budget)),
        input_hashes: inputs
            .iter()
            .map(|terms| terms.iter().map(|(m, _)| hash(m)).collect())
            .collect(),
        inputs,
        lane_reuse: LaneReuse::default(),
        sketch: options.sketch_zeros.map(super::sketch::SketchRun::new),
        stats,
        #[cfg(feature = "research-sigf4-usage")]
        usage: Default::default(),
        // Design 1 only: design 2's parallel pass and the claim cascade count products otherwise.
        #[cfg(feature = "research-reuse")]
        reuse: (options.research.reuse_census && options.workers <= 1 && !options.parallel_cascade)
            .then(Default::default),
        #[cfg(feature = "research-reuse")]
        tail_store: options.research.tail_store_census.then(Default::default),
        #[cfg(feature = "research-adjacent")]
        adjacent: super::adjacent::Adjacent::new(
            options.research.adjacent,
            options.research.adjacent_budget,
        ),
        #[cfg(feature = "research-stage-census")]
        stage_round: None,
        #[cfg(feature = "research-abandon-census")]
        abandoned: None,
        row_reuse: RowReuse::new(options.row_reuse, options.max_live_bytes),
        live_watch: live_watch(options),
        team: team_for(options, 0),
        work: 0,
    };
    #[cfg(feature = "research-sigf4-split")]
    {
        engine.stats.split.inputs = inputs_clock.elapsed();
    }
    for i in 0..engine.inputs.len() {
        let sig = Signature::new(engine.inputs[i][0].0, i as u32);
        engine.push(Pending {
            sig,
            source: Source::Input(i as u32),
        });
    }

    let wall = options.max_wall_time.map(|budget| (Instant::now(), budget));
    let mut inconsistent = false;
    let mut stop = lead_ideal::LeadIdealStop::new(order, options.lead_ideal_stop);
    let mut early = None;
    let mut coprime = coprime_stop::CoprimeStop::new(options.coprime_stop);
    #[cfg(feature = "research-sigf4")]
    let mut carried: Option<(u64, Vec<MultivariatePolynomial<N, F>>)> = None;
    #[cfg(feature = "research-sigf4")]
    let mut carry_stop = options.research.carry.map(super::carry::CarryStop::new);
    if cancel.is_some_and(|stop| stop()) {
        return Err(SigF4Error::Budget(F4Error::StoppedByObserver));
    }
    while let Some(key) = engine.queue.keys().next().copied() {
        // Position-over-term orders the queue by generator index before signature degree.
        let degree = queue_degree(key);
        if let Some((clock, budget)) = wall {
            if engine.stats.batches > 0 && clock.elapsed() >= budget {
                return Err(SigF4Error::Budget(F4Error::TimeBudgetExceeded {
                    degree,
                    elapsed_millis: millis(clock.elapsed()),
                    budget_millis: millis(budget),
                }));
            }
        }
        let resident_stop = if engine.live_watch.is_some() {
            crate::grobner::ResourcePolicy::watched_batch_stop(options.memory_ceiling)
        } else {
            crate::grobner::ResourcePolicy::resident_stop(options.memory_ceiling)
        };
        if let Some(stop) = resident_stop {
            return Err(SigF4Error::Budget(stop));
        }
        // #1505: a pair multiplies a signature by at most a lead, and both have degree at most the
        // highest batch degree so far, so twice that bounds every exponent the batch can create.
        let limit = u64::from(u32::MAX / 2);
        if degree > limit {
            return Err(SigF4Error::Budget(F4Error::DegreeTooLarge {
                degree,
                limit,
            }));
        }
        let entries = engine
            .queue
            .remove(&key)
            .expect("the first batch is queued");
        engine.pending -= entries.len();
        stop.observe(degree, engine.new_leads);
        engine.team = team_for(options, engine.work);
        let unit = engine.batch(entries)?;
        if cancel.is_some_and(|stop| stop()) {
            return Err(SigF4Error::Budget(F4Error::StoppedByObserver));
        }
        if unit {
            inconsistent = true;
            break;
        }
        let next = engine.queue.keys().next().copied().map(queue_degree);
        if stop.due(engine.new_leads, next, engine.pending) {
            early = Some(engine.hand_off(generators, wall, cancel)?);
            break;
        }
        // #1538: the basis is complete; interreduction below returns the same reduced basis.
        if coprime.due(degree, next, engine.new_leads) && engine.coprime_complete() {
            engine.stats.coprime_stop = true;
            break;
        }
        #[cfg(feature = "research-sigf4")]
        if let Some(carry) = carry_stop.as_mut().and_then(|stop| {
            stop.due(degree, next, || engine.minimal_lead_count())
                .then_some(stop.carry)
        }) {
            let mut seed = match carry.mode {
                super::carry::CarryMode::Restart => Vec::new(),
                super::carry::CarryMode::Continue => engine.minimal_elements(),
            };
            seed.extend(generators.iter().cloned());
            carried = Some((degree, seed));
            break;
        }
    }
    #[cfg(feature = "research-sigf4")]
    if let Some((degree, seed)) = carried.take() {
        let signature_elements = engine.basis.len();
        drop(engine);
        let prefix = started.elapsed();
        if let Some(slot) = exported {
            stats.carry = Some(super::carry::CarryReport {
                degree,
                seed: seed.len(),
                signature_elements,
                prefix,
                ..Default::default()
            });
            stats.total = prefix;
            *slot = Some((degree, signature_elements, seed));
            return Ok(Output::Polynomials(Vec::new()));
        }
        let clock = std::time::Instant::now();
        let remaining = wall.map(|(start, budget)| budget.saturating_sub(start.elapsed()));
        let f4_options = super::conventional_options(options, remaining);
        let (result, f4_stats) =
            crate::grobner::f4::f4_cancellable_reported(&seed, order, &f4_options, cancel);
        stats.carry = Some(super::carry::CarryReport {
            degree,
            seed: seed.len(),
            signature_elements,
            prefix,
            conventional: clock.elapsed(),
            conventional_batches: f4_stats.batches,
        });
        let reduced = result.map_err(SigF4Error::Budget)?;
        stats.reduced_basis_elements = reduced.len();
        let reduced = Output::Polynomials(reduced);
        return certified(generators, reduced, order, options, stats, started);
    }

    // Interreduce from the engine's rows (G2-2); a budget refusal falls back to the polynomial
    // route below, which materializes the whole signature basis first.
    // Read before interreduction, which may release the terms.
    let hash_bytes: usize = engine.basis.iter().map(|e| e.terms.hash_bytes()).sum();
    engine.stats.signature_basis_terms = engine.basis.iter().map(|e| e.terms.len()).sum();
    engine.stats.signature_basis_term_bytes = engine.basis.iter().map(|e| e.terms.bytes()).sum();
    let interreduction = Instant::now();
    #[cfg(feature = "research-team-idle")]
    let stage = super::team_idle::stage(super::team_idle::Stage::Interreduction);
    engine.team = team_for(options, engine.work);
    // #1744: the resident size at the stage's stop points, only under a ceiling.
    let resident = if options.tuning.resident_live_share {
        ResidentWatch::elimination(options.memory_ceiling)
    } else {
        ResidentWatch::new(options.memory_ceiling)
    };
    let direct = if inconsistent || early.is_some() {
        None
    } else {
        let limits = interreduction_limits::<F>(options);
        let should_stop = || {
            resident.over().is_some()
                || wall.is_some_and(|(clock, budget)| clock.elapsed() >= budget)
        };
        // The research builds below materialize the signature basis after this stage.
        let release = !cfg!(any(
            feature = "research-sigf4-split",
            feature = "research-sigf4-usage"
        ));
        match engine.interreduce_in_columns(limits, release, as_columns, should_stop) {
            Ok(done) => Some(done),
            Err(columns::Declined::Refused) => None,
            Err(columns::Declined::Stopped { elements }) => {
                if let Some(over) = resident.stopped() {
                    return Err(SigF4Error::Budget(over.into()));
                }
                let (clock, budget) = wall.unwrap_or((Instant::now(), Duration::ZERO));
                return Err(SigF4Error::Budget(
                    F4Error::InterreductionTimeBudgetExceeded {
                        elements_reduced: 0,
                        elements,
                        elapsed_millis: millis(clock.elapsed()),
                        budget_millis: millis(budget),
                    },
                ));
            }
        }
    };
    let mut interreduction_time = interreduction.elapsed();
    #[cfg(feature = "research-team-idle")]
    drop(stage);
    let materialized = (direct.is_none() && early.is_none())
        || cfg!(any(
            feature = "research-sigf4-split",
            feature = "research-sigf4-usage"
        ));
    #[cfg(feature = "research-sigf4-split")]
    let materialize_clock = Instant::now();
    let basis: Vec<MultivariatePolynomial<N, F>> = if inconsistent {
        vec![MultivariatePolynomial::one()]
    } else if !materialized {
        Vec::new()
    } else {
        engine
            .basis
            .iter()
            .map(|e| MultivariatePolynomial::new(&e.terms.pairs(&engine.table)))
            .collect()
    };
    #[cfg(feature = "research-sigf4-usage")]
    {
        // Best of three, the clone outside the clock: the selection alone, as interreduction
        // runs it on the whole signature basis.
        let (mut best, mut kept) = (Duration::MAX, 0);
        for _ in 0..3 {
            let copy = basis.clone();
            let clock = Instant::now();
            kept = minimal_basis_for_interreduction(copy, order).len();
            best = best.min(clock.elapsed());
        }
        let mut usage = std::mem::take(&mut engine.usage);
        if let Some(limit) = options.research.early_stop.filter(|_| !inconsistent) {
            let inputs: Vec<_> = engine
                .inputs
                .iter()
                .map(|terms| MultivariatePolynomial::new(terms))
                .collect();
            usage.census_early_stop(&basis, &inputs, order, limit);
        }
        if let Some(limit) = options.research.past_lead.filter(|_| !inconsistent) {
            usage.census_past_lead(&basis, order, limit);
        }
        engine.stats.usage = usage.finish(engine.inputs.len());
        engine.stats.usage.minimal_selection = best;
        engine.stats.usage.minimal_elements = kept;
    }
    engine.stats.signature_basis_elements = engine.basis.len();
    engine.stats.dominated_at_birth = engine.stats.elements_added - engine.new_leads;
    engine.stats.syzygy_signatures = engine.syzygies.len();
    engine.stats.signature_metadata_bytes = engine.basis.len()
        * (size_of::<Signature<N>>() + 2 * size_of::<u64>())
        + engine.syzygies.len() * (size_of::<Monomial<N>>() + size_of::<u64>() + 1)
        + engine.stats.peak_pending * size_of::<Pending<N>>()
        + engine.table.bytes()
        + hash_bytes;
    #[cfg(test)]
    {
        engine.stats.table_packed = engine.table.is_packed();
        engine.stats.table_prefetches = engine.table.prefetches();
    }
    if let Some(reuse) = engine.row_reuse.take() {
        engine.stats.row_reuse = reuse.stats;
    }
    #[cfg(feature = "research-adjacent")]
    if let Some(census) = engine.adjacent.take() {
        engine.stats.adjacent = census.batches;
    }
    #[cfg(feature = "research-reuse")]
    if let Some(census) = engine.tail_store.take() {
        engine.stats.tail_store = census.batches;
    }
    #[cfg(feature = "research-reuse")]
    {
        let bytes_per_term = size_of::<Monomial<N>>() + size_of::<F>();
        engine.stats.reuse = engine
            .reuse
            .take()
            .map(|census| (census.summary_json(bytes_per_term), census.batches_json()));
    }
    #[cfg(feature = "research-sigf4-split")]
    let (leads, drop_clock) = {
        engine.stats.split.materialize = materialize_clock.elapsed();
        let leads: Vec<Monomial<N>> = engine.basis.iter().map(|e| e.lead).collect();
        (leads, Instant::now())
    };
    drop(engine);
    #[cfg(feature = "research-sigf4-split")]
    {
        stats.split.drop = drop_clock.elapsed();
        let copy = basis.clone();
        let clock = Instant::now();
        let _ = minimal_basis_for_interreduction(copy, order);
        stats.split.minimal_selection = clock.elapsed();
    }

    stats.interreduction_in_columns = direct.is_some();
    let (reduced, matrix) = match (early, direct) {
        (Some(reduced), _) => (
            Output::Polynomials(reduced),
            MatrixInterreductionReport::default(),
        ),
        (None, Some(done)) => done,
        (None, None) => {
            let clock = Instant::now();
            #[cfg(feature = "research-team-idle")]
            let _stage = super::team_idle::stage(super::team_idle::Stage::Interreduction);
            let (reduced, matrix) = interreduce(basis, order, wall, &resident)?;
            interreduction_time += clock.elapsed();
            (Output::Polynomials(reduced), matrix)
        }
    };
    stats.interreduction = interreduction_time;
    stats.interreduction_columns = matrix.columns;
    stats.interreduction_nonzeros = matrix.nonzeros;
    stats.interreduction_peak_nonzeros = matrix.peak_nonzeros;
    stats.reduced_basis_elements = reduced.len();
    #[cfg(feature = "research-sigf4-split")]
    {
        // The first element at each surviving lead is the one interreduction kept.
        let mut kept: std::collections::HashSet<Monomial<N>> = match &reduced {
            Output::Polynomials(basis) => basis.iter().map(|p| p.leading_monomial(order)).collect(),
            Output::Columns(basis) => (0..basis.len())
                .filter_map(|i| basis.terms(i).next().map(|(lead, _)| *lead))
                .collect(),
        };
        let split = &mut stats.split;
        for (lead, &products) in leads.iter().zip(&split.element_products) {
            if kept.remove(lead) {
                split.products_on_kept_elements += products;
            } else {
                split.redundant_elements += 1;
                split.products_on_redundant_elements += products;
            }
        }
    }

    certified(generators, reduced, order, options, stats, started)
}

/// Certifies `reduced` when `options.certify` asks, then records the run's total wall. A column
/// basis is certified through a copy as polynomials, dropped before the return.
fn certified<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    reduced: Output<N, F>,
    order: MonomialOrder,
    options: &SigF4Options,
    stats: &mut SigF4Statistics,
    started: Instant,
) -> Result<Output<N, F>, SigF4Error> {
    if options.certify {
        let copy;
        let reduced: &[MultivariatePolynomial<N, F>] = match &reduced {
            Output::Polynomials(basis) => basis,
            Output::Columns(basis) => {
                copy = (0..basis.len())
                    .map(|i| basis.polynomial(i))
                    .collect::<Vec<_>>();
                &copy
            }
        };
        // As the shipping F4 certifies (#909, #912): on the engine's workers, under the
        // certificate's own budget when one is set, and a stop is never a rejection.
        let workers = options.workers.max(1);
        let report = match options.max_certify_time {
            None => certify_f4_output_with_workers(generators, reduced, order, workers),
            Some(budget) => certify_f4_output_within(generators, reduced, order, workers, budget)
                .map_err(|progress| {
                SigF4Error::Budget(F4Error::CertificationTimeBudgetExceeded { progress })
            })?,
        };
        if let Some(reason) = report.first_failure() {
            return Err(SigF4Error::Budget(F4Error::CertificationFailed { reason }));
        }
    }
    stats.total = started.elapsed();
    Ok(reduced)
}

/// #1805: under [`super::SignatureTuning::team_by_work`] a run's batches use at most
/// [`SIGNATURE_SMALL_TEAM`](super::dispatch::SIGNATURE_SMALL_TEAM) workers until it has built that
/// many matrix entries, and the caller's count from there: the batch that passes the threshold
/// eliminates on the caller's count. The count of entries is the same at every team, so the team
/// of each stage is a function of the input alone.
fn team_for(options: &SigF4Options, work: u64) -> usize {
    match options.tuning.team_by_work {
        Some(entries) if work < entries => {
            options.workers.min(super::dispatch::SIGNATURE_SMALL_TEAM)
        }
        _ => options.workers,
    }
}

/// #1759: under [`super::SignatureTuning::resident_live_share`] and a stated ceiling, the watch
/// that decides a batch's stop once its live share is spent.
fn live_watch(options: &SigF4Options) -> Option<Arc<ResidentWatch>> {
    (options.tuning.resident_live_share && options.memory_ceiling.is_some())
        .then(|| Arc::new(ResidentWatch::elimination(options.memory_ceiling)))
}

/// The column-space interreduction's limits (#1291): the run's own. Its matrix sides are the
/// batch limits, and its live entries are what [`SigF4Options::max_live_bytes`] pays for over `F`,
/// so a caller who raises the run's budget raises this stage's with it.
pub(super) fn interreduction_limits<F: FiniteField>(options: &SigF4Options) -> columns::Limits {
    #[allow(unused_mut)]
    let mut live_entries = options.max_live_bytes.map_or(usize::MAX, |bytes| {
        bytes / F4Options::bytes_per_entry::<F>()
    });
    // #1759: the stage's own resident watch is the stop.
    if options.tuning.resident_live_share && options.memory_ceiling.is_some() {
        live_entries = usize::MAX;
    }
    #[cfg(any(test, feature = "research-sigf4"))]
    if let Some(live) = options.research.interreduction_live_entries {
        live_entries = live;
    }
    columns::Limits {
        rows: options.max_matrix_rows,
        columns: options.max_matrix_columns,
        live_entries,
    }
}

/// Lex, `Weighted` and `Block` are refused (plan §9.3): the engine's batches are degrees.
pub(super) fn graded(order: MonomialOrder) -> Result<(), SigF4Error> {
    match order {
        MonomialOrder::GradedReverseLexicographic | MonomialOrder::GradedLexicographic => Ok(()),
        _ => Err(SigF4Error::Unsupported {
            reason: "the signature engine supports graded orders only (RFC §7)",
        }),
    }
}

/// The shipping F4's final stage: minimal basis, then matrix interreduction with the division
/// route as fallback (`f4/mod.rs`), under F4's default limits.
///
/// Tails only (#879): each element's tail is swept against the matrix's unreduced rows, skipping
/// the back-substitution among reducer multiples that the full echelon form performs and then
/// discards. Its precondition — monic rows at distinct leads — holds for every closure of a
/// minimal basis, so the reduced basis is the same. The fallback reports an empty matrix.
fn interreduce<const N: usize, F: FiniteField>(
    basis: Vec<MultivariatePolynomial<N, F>>,
    order: MonomialOrder,
    wall: Option<(Instant, Duration)>,
    resident: &crate::grobner::resource_policy::ResidentWatch,
) -> Result<
    (
        Vec<MultivariatePolynomial<N, F>>,
        MatrixInterreductionReport,
    ),
    SigF4Error,
> {
    let defaults = F4Options::default();
    let should_stop = || {
        resident.over().is_some() || wall.is_some_and(|(clock, budget)| clock.elapsed() >= budget)
    };
    let stopped = |elements_reduced, elements| {
        if let Some(over) = resident.stopped() {
            return SigF4Error::Budget(over.into());
        }
        let (clock, budget) = wall.unwrap_or((Instant::now(), Duration::ZERO));
        SigF4Error::Budget(F4Error::InterreductionTimeBudgetExceeded {
            elements_reduced,
            elements,
            elapsed_millis: millis(clock.elapsed()),
            budget_millis: millis(budget),
        })
    };
    let minimal = minimal_basis_for_interreduction(basis, order);
    match interreduce_by_matrix_with(
        minimal,
        order,
        defaults.limits.max_matrix_rows,
        defaults.limits.max_matrix_columns,
        defaults.live_entry_allowance::<F>(),
        MatrixInterreductionMethod::TailsOnly,
        should_stop,
    ) {
        Ok(done) => Ok(done),
        Err(MatrixInterreductionAborted::Refused(_, minimal, _)) => {
            reduce_grobner_basis_until(minimal, order, should_stop)
                .map(|reduced| (reduced, MatrixInterreductionReport::default()))
                .map_err(|s| stopped(s.elements_reduced, s.elements))
        }
        Err(MatrixInterreductionAborted::Stopped(s)) => {
            Err(stopped(s.elements_reduced, s.elements))
        }
    }
}

fn millis(d: Duration) -> u64 {
    d.as_millis().min(u128::from(u64::MAX)) as u64
}

fn sorted_monic<const N: usize, F: FiniteField>(
    p: &MultivariatePolynomial<N, F>,
    order: MonomialOrder,
) -> Vec<(Monomial<N>, F)> {
    let mut terms: Vec<(Monomial<N>, F)> = p.terms().iter().map(|(m, c)| (*m, *c)).collect();
    crate::sorting::sort_terms_descending(&mut terms, order);
    let inverse = terms[0].1.inverse();
    for (_, c) in &mut terms {
        *c *= inverse;
    }
    terms
}

/// `a / gcd(a, b)`, which is `lcm(a, b) / b`.
fn quotient_by_gcd<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> Monomial<N> {
    let mut q = *a;
    for (x, y) in q.exponents.iter_mut().zip(b.exponents()) {
        *x = x.saturating_sub(*y);
    }
    q
}

fn gcd_is_one<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents()
        .iter()
        .zip(b.exponents())
        .all(|(x, y)| *x == 0 || *y == 0)
}

/// `ratio(a) < ratio(b)` as module terms `s/lt`, compared by cross-multiplication.
fn ratio_cmp<const N: usize, F>(
    basis: &[Element<N, F>],
    order: MonomialOrder,
    a: u32,
    b: u32,
) -> Ordering {
    let (a, b) = (&basis[a as usize], &basis[b as usize]);
    a.sig.times(&b.lead).cmp_in(&b.sig.times(&a.lead), order)
}

/// The least-ratio element whose lead divides `m`, the newest on a tie, resuming a cached
/// `(best, scanned)`; returns it with the basis length scanned to. A function of `m` and the basis
/// alone, whatever the cache held (`docs/research/m32-parallel-symbolic.md` §3, Lemma 1).
fn least_ratio<const N: usize, F>(
    basis: &[Element<N, F>],
    lead_masks: &[u64],
    order: MonomialOrder,
    m: &Monomial<N>,
    cached: Option<(u32, u32)>,
) -> (u32, u32) {
    let (mut best, scanned) = cached.unwrap_or((NONE, 0));
    let total = basis.len() as u32;
    if scanned < total {
        let mm = mask(m);
        for (offset, &lead_mask) in lead_masks[scanned as usize..].iter().enumerate() {
            let id = scanned + offset as u32;
            if rejects(lead_mask, mm) || !divides(&basis[id as usize].lead, m) {
                continue;
            }
            if best == NONE || ratio_cmp(basis, order, id, best) != Ordering::Greater {
                best = id;
            }
        }
    }
    (best, total)
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    fn push(&mut self, pending: Pending<N>) {
        #[cfg(test)]
        self.stats
            .pair_trace
            .push(format!("{:?} {:?}", pending.sig, pending.source));
        #[cfg(feature = "research-sigf4-variants")]
        let key = super::variants::queue_key(&pending.sig);
        #[cfg(not(feature = "research-sigf4-variants"))]
        let key = pending.sig.degree();
        self.queue.entry(key).or_default().push(pending);
        self.pending += 1;
        self.stats.peak_pending = self.stats.peak_pending.max(self.pending);
    }

    /// `ratio_cmp(a, b)` from the ranks; by cross-multiplication under the test-only reference.
    fn newer_ratio_cmp(&self, a: u32, b: u32) -> Ordering {
        #[cfg(any(test, feature = "research-sigf4"))]
        if self.options.research.reference_pairs {
            return ratio_cmp(&self.basis, self.order, a, b);
        }
        self.ratio_rank[a as usize].cmp(&self.ratio_rank[b as usize])
    }

    /// Places a new element, `(sig, lead)`, in the ratio order and ranks it, before it joins the
    /// basis. Ranks at or above a new distinct ratio's move up by one.
    fn rank(&mut self, sig: &Signature<N>, lead: &Monomial<N>) {
        let order = self.order;
        let basis = &self.basis;
        let cmp = |id: u32| {
            let e = &basis[id as usize];
            e.sig.times(lead).cmp_in(&sig.times(&e.lead), order)
        };
        let at = self
            .by_ratio
            .partition_point(|&id| cmp(id) == Ordering::Less);
        let rank = match self.by_ratio.get(at) {
            Some(&next) if cmp(next) == Ordering::Equal => self.ratio_rank[next as usize],
            Some(&next) => {
                let rank = self.ratio_rank[next as usize];
                for r in &mut self.ratio_rank {
                    *r += u32::from(*r >= rank);
                }
                rank
            }
            None => self
                .by_ratio
                .last()
                .map_or(0, |&id| self.ratio_rank[id as usize] + 1),
        };
        if self.options.check_signatures {
            for id in 0..self.basis.len() as u32 {
                assert_eq!(
                    self.ratio_rank[id as usize].cmp(&rank),
                    cmp(id),
                    "a ratio rank disagrees with the ratios"
                );
            }
        }
        self.by_ratio.insert(at, self.basis.len() as u32);
        self.ratio_rank.push(rank);
    }

    /// The canonical rewriter of `t`: the `⊴_rat`-maximal element whose signature divides `t`
    /// (EF Def 7.1, 7.13), i.e. the **greatest** sig-lead ratio, whose multiple at `t` has the
    /// smallest lead; the newest on a tie. Greatest, not least: an element reduced from a multiple
    /// of `α` has a larger ratio than `α` and must supersede it, which the least-ratio choice
    /// does not (it lost pairs on katsura-4).
    fn rewriter(&mut self, t: &Signature<N>) -> u32 {
        let m = mask(&t.mono);
        let mut best = NONE;
        let candidates = &self.by_index[t.index as usize];
        let mut tests = 0;
        for &(sig_mask, id) in candidates {
            let passes = !rejects(sig_mask, m);
            tests += u64::from(passes);
            let divisible = passes && divides(&self.basis[id as usize].sig.mono, &t.mono);
            #[cfg(feature = "research-sigf4-usage")]
            self.usage.report.rewriter_scan(divisible);
            if !divisible {
                continue;
            }
            #[cfg(feature = "research-sigf4-variants")]
            if super::variants::newest_rewrites() {
                best = id;
                continue;
            }
            if best == NONE || self.newer_ratio_cmp(id, best) != Ordering::Less {
                best = id;
            }
        }
        let work = &mut self.stats.pair_work;
        work.rewriter_calls += 1;
        work.rewriter_scanned += candidates.len() as u64;
        work.rewriter_divisibility += tests;
        #[cfg(feature = "research-sigf4-usage")]
        self.usage.report.rewriter_returned(best);
        best
    }

    /// The least-signature reducer multiple for column `id`, i.e. the least-ratio element whose
    /// lead divides its monomial. Cached per monomial. The elements added since the cached search
    /// are scanned, unless they outnumber what the lead index has cost per query so far; then the
    /// index answers for the whole basis. Both give `least_ratio`'s element (Lemma 1 of
    /// `m32-parallel-symbolic.md` §3). The choice reads counts only, so it is deterministic.
    fn reducer(&mut self, id: u32) -> u32 {
        let cached = self.table.reducer(id);
        let total = self.basis.len() as u32;
        let added = total - cached.1;
        if added == 0 {
            #[cfg(feature = "research-symbolic-census")]
            super::symbolic_census::search(false, 0);
            #[cfg(feature = "research-sigf4-usage")]
            self.usage
                .report
                .reducer(cached.0, 0, self.stats.batches - 1);
            return cached.0;
        }
        let m = self.table.mono(id);
        let (visited, queries) = self.index_work;
        let indexed = self.options.lead_index
            && added > SCAN_AT_MOST
            && (queries == 0 || u64::from(added) * queries > VISIT_COST * visited);
        let (best, _examined) = if indexed {
            let ranks = &self.ratio_rank;
            let (best, visited) = self
                .lead_index
                .least_ratio(m, |a, b| ranks[a as usize].cmp(&ranks[b as usize]));
            self.index_work = (self.index_work.0 + visited, queries + 1);
            #[cfg(test)]
            {
                self.stats.lead_index_queries += 1;
            }
            (best, visited)
        } else {
            let (best, _) = least_ratio(&self.basis, &self.lead_masks, self.order, m, Some(cached));
            (best, u64::from(added))
        };
        if self.options.check_signatures {
            let scanned = least_ratio(&self.basis, &self.lead_masks, self.order, m, None).0;
            assert_eq!(
                best, scanned,
                "the lead index disagrees with the reducer scan"
            );
        }
        self.table.set_reducer(id, (best, total));
        #[cfg(feature = "research-symbolic-census")]
        super::symbolic_census::search(indexed, _examined);
        #[cfg(feature = "research-sigf4-usage")]
        self.usage
            .report
            .reducer(best, _examined, self.stats.batches - 1);
        best
    }

    /// The syzygy criterion, counted with the pair-creation queries or the selection ones.
    // `inline(always)` because `mask` is `#[inline]` (#1630): with the mask's body in it this is
    // large enough to be left out of line, and then `t` is spilled and reloaded at every query.
    #[inline(always)]
    fn reject_by_syzygy(&mut self, t: &Signature<N>, at_creation: bool) -> bool {
        #[cfg(feature = "research-sigf4-usage")]
        self.usage.ops.push(super::usage::StoreOp::Query(*t));
        #[cfg(feature = "research-stage-census")]
        if let (true, Some(log)) = (at_creation, self.stage_round.as_mut()) {
            log.ops.push(super::stage_census::Op::Query(*t));
        }
        let work = &mut self.stats.pair_work;
        let work = if at_creation {
            &mut work.creation_queries
        } else {
            &mut work.selection_queries
        };
        match self.syzygies.covering_counted(t, work) {
            Some(SyzygySource::Koszul) => self.stats.rejected_koszul += 1,
            Some(SyzygySource::ZeroRow) => self.stats.rejected_zero_row += 1,
            None => return false,
        }
        true
    }

    /// Selects this degree's targets, builds and eliminates the matrix, and adds new elements.
    /// True if the ideal turned out to be the whole ring.
    fn batch(&mut self, mut entries: Vec<Pending<N>>) -> Result<bool, SigF4Error> {
        let clock = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::Select);
        #[cfg(feature = "research-sigf4-usage")]
        let before = (self.stats.symbolic, self.stats.elimination);
        let order = self.order;
        sort_pending(&mut entries, order);
        #[cfg(feature = "research-stage-census")]
        let mut census = super::stage_census::Round {
            pending: entries.len(),
            select_sort: clock.elapsed(),
            ..Default::default()
        };
        #[cfg(feature = "research-stage-census")]
        let rewriter_calls = self.stats.pair_work.rewriter_calls;
        let mut targets: Vec<Row<N>> = Vec::new();
        let mut start = 0;
        while start < entries.len() {
            #[cfg(feature = "research-stage-census")]
            {
                census.signatures += 1;
            }
            let mut end = start + 1;
            while end < entries.len() && entries[end].sig == entries[start].sig {
                end += 1;
            }
            let group = &entries[start..end];
            let t = group[0].sig;
            start = end;
            if self.reject_by_syzygy(&t, false) {
                self.stats.rejected_duplicate += group.len() - 1;
                continue;
            }
            if let Some(i) = group.iter().find_map(|p| match p.source {
                Source::Input(i) => Some(i as usize),
                Source::Pair { .. } => None,
            }) {
                self.stats.rejected_duplicate += group.len() - 1;
                targets.push(Row {
                    sig: t,
                    mult: Monomial::one(),
                    source: RowSource::Input(i),
                });
                continue;
            }
            let rewriter = self.rewriter(&t);
            let mut kept = None;
            for p in group {
                let Source::Pair { element, other } = p.source else {
                    continue;
                };
                let passes = element == rewriter && {
                    let (e, o) = (&self.basis[element as usize], &self.basis[other as usize]);
                    let other_mult = Monomial::lcm(&e.lead, &o.lead)
                        .checked_div(&o.lead)
                        .expect("lcm");
                    let other_sig = o.sig.times(&other_mult);
                    self.rewriter(&other_sig) == other
                };
                if !passes {
                    self.stats.rejected_rewrite += 1;
                } else if kept.is_some() {
                    self.stats.rejected_duplicate += 1;
                } else {
                    kept = Some(element);
                    #[cfg(feature = "research-sigf4-usage")]
                    self.usage.report.partner(other);
                }
            }
            if let Some(element) = kept {
                let mult = t
                    .mono
                    .checked_div(&self.basis[element as usize].sig.mono)
                    .expect("the element's signature divides the pair's");
                targets.push(Row {
                    sig: t,
                    mult,
                    source: RowSource::Element(element),
                });
            }
        }
        let select = clock.elapsed();
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        self.stats.bookkeeping += select;
        self.stats.bookkeeping_select += select;
        #[cfg(feature = "research-stage-census")]
        {
            census.select_criteria = select.saturating_sub(census.select_sort);
            census.rewriter_calls = self.stats.pair_work.rewriter_calls - rewriter_calls;
            census.targets = targets.len();
        }
        if targets.is_empty() {
            #[cfg(feature = "research-stage-census")]
            self.stats.stage_census.rounds.push(census);
            return Ok(false);
        }
        #[cfg(feature = "research-sigf4-usage")]
        for t in &targets {
            if let RowSource::Element(id) = t.source {
                self.usage.report.target(id, self.stats.batches);
            }
        }
        self.stats.batches += 1;
        #[cfg(test)]
        self.stats.batch_degrees.push(targets[0].sig.degree());
        self.stats.targets += targets.len();

        let (columns, rows, handles, reducer_count) = self.symbolic(&targets)?;
        #[cfg(feature = "research-reuse")]
        let earlier_peak = self.tail_store.as_mut().map(|census| {
            let built = rows.iter().zip(&handles).enumerate().map(|(k, (row, h))| {
                super::tail_store::BuiltRow {
                    multiple: match row.source {
                        RowSource::Element(element) if k >= targets.len() => {
                            Some((element, row.mult))
                        }
                        _ => None,
                    },
                    lead_column: h[0],
                    entries: h.len(),
                }
            });
            census.begin(targets[0].sig.degree(), &columns, built);
            std::mem::take(&mut self.stats.claim_peak_live_bytes)
        });
        #[cfg(feature = "research-sigf4-split")]
        let zero_before = self.stats.zero_rows;
        let mut reuse = LaneReuse {
            products: self.stats.coefficient_products,
            targets: targets.len() as u64,
            entries: handles.iter().map(|h| h.len() as u64).sum(),
        };
        let zero_products = self.stats.products_on_zero_rows;
        let zero_rows = self.stats.zero_rows;
        let new = self.eliminate(&columns, &rows, handles, reducer_count, targets.len());
        reuse.products = self.stats.coefficient_products - reuse.products;
        if let Some(run) = self.sketch.as_mut() {
            let zero_products = self.stats.products_on_zero_rows - zero_products;
            let zero_rows = self.stats.zero_rows - zero_rows;
            run.observe(zero_products, zero_rows, reuse.targets, reuse.entries);
            // Rows the zero test ruled cost nothing; the reuse rules read about what they would
            // have.
            reuse.products += std::mem::take(&mut run.skipped);
        }
        self.lane_reuse = reuse;
        #[cfg(feature = "research-reuse")]
        if let Some(earlier) = earlier_peak {
            let peak = self.stats.claim_peak_live_bytes;
            self.stats.claim_peak_live_bytes = peak.max(earlier);
            if let (Some(census), Ok(new)) = (self.tail_store.as_mut(), &new) {
                let table = &self.table;
                let new: Vec<_> = new
                    .iter()
                    .map(|(sig, terms)| (sig, terms.pairs(table).into_owned()))
                    .collect();
                census.end(&columns, &new, peak);
            }
        }
        let new = new?;
        #[cfg(feature = "research-sigf4-split")]
        if self.stats.split.batches.len() == self.stats.batches {
            if let Some(split) = self.stats.split.batches.last_mut() {
                split.degree = targets[0].sig.degree();
                split.zero_rows = self.stats.zero_rows - zero_before;
                split.elements = new.len();
            }
        }

        #[cfg(feature = "research-stage-census")]
        {
            let before = self.syzygies.clone();
            self.stage_round = Some(super::stage_census::RoundLog::new(before));
            census.elements = new.len();
            census.pairs = self.stats.pair_work.visited;
        }
        let clock = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::Insert);
        if self.options.check_signatures {
            for (sig, terms) in &new {
                self.check_new_element(sig, &terms.view().mono(&self.table, 0));
            }
        }
        #[cfg(feature = "research-sigf4-usage")]
        let mut batch_use = super::usage::BatchUse {
            degree: targets[0].sig.degree(),
            targets: targets.len(),
            elements_added: new.len(),
            essential_targets: self.usage.report.take_essential_targets(),
            select,
            symbolic: self.stats.symbolic - before.0,
            elimination: self.stats.elimination - before.1,
            ..Default::default()
        };
        if self.pairs_on_team() {
            let whole_ring = self.insert_on_team(new);
            self.stats.bookkeeping += clock.elapsed();
            return whole_ring;
        }
        for (sig, terms) in new {
            if terms.view().mono(&self.table, 0).is_one() {
                self.stats.bookkeeping += clock.elapsed();
                return Ok(true);
            }
            #[cfg(feature = "research-sigf4-usage")]
            let (inserted, lead, len) = (
                Instant::now(),
                terms.view().mono(&self.table, 0),
                terms.len(),
            );
            self.insert(sig, terms)?;
            #[cfg(feature = "research-sigf4-usage")]
            {
                batch_use.insert += inserted.elapsed();
                self.usage
                    .born(sig.degree(), lead, len, self.stats.batches - 1);
            }
        }
        self.stats.bookkeeping += clock.elapsed();
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        #[cfg(feature = "research-stage-census")]
        {
            let insertion = clock.elapsed();
            let log = self.stage_round.take().expect("set before the insertion");
            (census.store, census.clocks, census.by_index) =
                super::stage_census::replay(&log.before, &self.syzygies, &log.ops);
            census.pairs = self.stats.pair_work.visited - census.pairs;
            census.rank = log.rank;
            census.pair_loop = log.pair_loop;
            census.insert_rest = insertion.saturating_sub(log.rank + log.pair_loop);
            self.stats.stage_census.rounds.push(census);
        }
        #[cfg(feature = "research-sigf4-usage")]
        self.usage.report.batches.push(batch_use);
        Ok(false)
    }

    /// Columns (descending); rows, targets first in signature order, then reducers; and each
    /// row's column per term, in term order.
    ///
    /// Every term is looked up once, here, and keeps the handle the lookup gave it, so elimination
    /// builds its sparse rows by array lookup rather than hashing every term a second time.
    /// Handles are first-occurrence ids until the columns are sorted, then column positions.
    #[allow(clippy::type_complexity)]
    fn symbolic(
        &mut self,
        targets: &[Row<N>],
    ) -> Result<(Vec<Monomial<N>>, Vec<Row<N>>, Vec<Vec<u32>>, usize), SigF4Error> {
        if self.symbolic_on_team() {
            return self.symbolic_rounds(targets);
        }
        #[cfg(feature = "research-sigf4-replay")]
        let before = symbolic_replay::active().then(|| self.table.reducer_map());
        #[cfg(feature = "research-sigf4-split")]
        let (mut split, mut scratch) = {
            let (cpu, khz_before) = super::SymbolicSplit::cpu_khz();
            let split = super::SymbolicSplit {
                cpu,
                khz_before,
                ..Default::default()
            };
            (split, Vec::new())
        };
        let clock = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::Symbolic);
        self.table.begin_batch();
        #[cfg(feature = "research-symbolic-census")]
        if super::symbolic_census::active() {
            assert!(
                self.row_reuse.is_none(),
                "the symbolic census counts the default row construction"
            );
            #[cfg(feature = "research-adjacent")]
            assert!(
                self.adjacent.is_none(),
                "the symbolic census and #1075's buffer"
            );
            super::symbolic_census::begin(self.table.len());
        }
        // Table ids in first-occurrence order: a term's handle indexes this until the sort.
        let mut work: Vec<u32> = Vec::new();
        let mut rows: Vec<Row<N>> = Vec::with_capacity(targets.len());
        let mut handles: Vec<Vec<u32>> = Vec::with_capacity(targets.len());
        for t in targets {
            rows.push(Row {
                sig: t.sig,
                mult: t.mult,
                source: t.source,
            });
            let terms = source_view(&self.inputs, &self.input_hashes, &self.basis, t.source);
            let hm = hash(&t.mult);
            #[cfg(feature = "research-adjacent")]
            if let Some(adjacent) = self.adjacent.as_mut() {
                let mut row = Vec::with_capacity(terms.len());
                let key = (source_key(t.source), t.mult);
                adjacent.row(
                    &mut self.table,
                    key,
                    terms,
                    (t.mult, hm),
                    None,
                    &mut work,
                    &mut row,
                );
                handles.push(row);
                continue;
            }
            if let Some(reuse) = self.row_reuse.as_mut() {
                let mut row = Vec::with_capacity(terms.len());
                let (lead, handle) = terms.intern_lead(&mut self.table, &t.mult, hm, &mut work);
                row.push(handle);
                let key = (lead, reuse_source(t.source), false);
                let table = &mut self.table;
                terms.intern_rest_reusing(reuse, table, key, &t.mult, hm, &mut work, &mut row);
                handles.push(row);
                continue;
            }
            #[cfg(not(feature = "research-sigf4-split"))]
            {
                let mut row = Vec::with_capacity(terms.len());
                terms.intern_times(&mut self.table, 0, &t.mult, hm, &mut work, &mut row);
                handles.push(row);
            }
            #[cfg(feature = "research-sigf4-split")]
            {
                let mut row = Vec::with_capacity(terms.len());
                terms.intern_times_split(
                    &mut self.table,
                    0,
                    &t.mult,
                    hm,
                    &mut work,
                    &mut row,
                    &mut scratch,
                    &mut split,
                );
                handles.push(row);
            }
            #[cfg(feature = "research-symbolic-census")]
            super::symbolic_census::target(terms.len(), self.table.len(), work.len());
        }
        let mut reducers = 0;
        let mut next = 0;
        while next < work.len() {
            let column = work[next];
            let lead = next as u32;
            next += 1;
            #[cfg(feature = "research-sigf4-split")]
            let search = Instant::now();
            #[cfg(feature = "research-symbolic-census")]
            super::symbolic_census::column(lead as usize);
            let id = self.reducer(column);
            #[cfg(feature = "research-sigf4-split")]
            {
                split.reducer_search += search.elapsed();
                split.searches += 1;
            }
            if id == NONE {
                continue;
            }
            let e = &self.basis[id as usize];
            let terms = e.terms.view();
            let mult = self
                .table
                .mono(column)
                .checked_div(&e.lead)
                .expect("the lead divides the column");
            // Additive: h(mult) = h(column) - h(lead).
            let hm = self
                .table
                .hash_of(column)
                .wrapping_sub(terms.lead_hash(&self.table));
            let sig = e.sig.times(&mult);
            let mut row = Vec::with_capacity(terms.len());
            row.push(lead);
            #[cfg(feature = "research-adjacent")]
            if let Some(adjacent) = self.adjacent.as_mut() {
                let key = (source_key(RowSource::Element(id)), mult);
                let lead = Some(column);
                adjacent.row(
                    &mut self.table,
                    key,
                    terms,
                    (mult, hm),
                    lead,
                    &mut work,
                    &mut row,
                );
                handles.push(row);
                rows.push(Row {
                    sig,
                    mult,
                    source: RowSource::Element(id),
                });
                reducers += 1;
                continue;
            }
            if let Some(reuse) = self.row_reuse.as_mut() {
                let key = (column, id, true);
                let table = &mut self.table;
                terms.intern_rest_reusing(reuse, table, key, &mult, hm, &mut work, &mut row);
                handles.push(row);
                rows.push(Row {
                    sig,
                    mult,
                    source: RowSource::Element(id),
                });
                reducers += 1;
                continue;
            }
            #[cfg(not(feature = "research-sigf4-split"))]
            terms.intern_times(&mut self.table, 1, &mult, hm, &mut work, &mut row);
            #[cfg(feature = "research-sigf4-split")]
            terms.intern_times_split(
                &mut self.table,
                1,
                &mult,
                hm,
                &mut work,
                &mut row,
                &mut scratch,
                &mut split,
            );
            #[cfg(feature = "research-symbolic-census")]
            super::symbolic_census::reducer(row.len() - 1, self.table.len(), work.len());
            handles.push(row);
            rows.push(Row {
                sig,
                mult,
                source: RowSource::Element(id),
            });
            reducers += 1;
        }
        #[cfg(feature = "research-sigf4-split")]
        let sort = Instant::now();
        let order = self.order;
        let ids = work;
        if let Some(reuse) = self.row_reuse.as_mut() {
            reuse.finish(&ids);
        }
        let work: Vec<Monomial<N>> = ids.iter().map(|&id| *self.table.mono(id)).collect();
        let by_position = crate::sorting::positions_descending(&work, order);
        let mut position = vec![0u32; work.len()];
        for (k, &id) in by_position.iter().enumerate() {
            position[id as usize] = k as u32;
        }
        for row in &mut handles {
            for h in row.iter_mut() {
                *h = position[*h as usize];
            }
        }
        let columns: Vec<Monomial<N>> = by_position.iter().map(|&id| work[id as usize]).collect();
        self.column_ids.clear();
        if self.options.id_terms {
            self.column_ids
                .extend(by_position.iter().map(|&k| ids[k as usize]));
        }
        #[cfg(feature = "research-sigf4-split")]
        {
            split.column_sort = sort.elapsed();
        }
        #[cfg(feature = "research-adjacent")]
        if let Some(adjacent) = self.adjacent.as_mut() {
            adjacent.finish();
            adjacent.record(clock.elapsed().as_nanos() as u64);
        }
        #[cfg(feature = "research-symbolic-census")]
        super::symbolic_census::end(columns.len(), handles.iter().map(Vec::len).sum());
        self.stats.reducer_rows += reducers;
        self.stats.max_matrix_rows = self.stats.max_matrix_rows.max(rows.len());
        self.stats.max_matrix_columns = self.stats.max_matrix_columns.max(columns.len());
        self.stats.symbolic += clock.elapsed();
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        #[cfg(feature = "research-sigf4-split")]
        {
            split.total = clock.elapsed();
            split.khz_after = super::SymbolicSplit::cpu_khz().1;
            self.stats.split.symbolic.push(split);
        }
        #[cfg(feature = "research-sigf4-replay")]
        if let Some(before) = before {
            let view = symbolic_replay::View {
                order: self.order,
                basis: &self.basis,
                lead_masks: &self.lead_masks,
                inputs: &self.inputs,
            };
            let cache = self.table.reducer_map();
            let serial = (&columns[..], &rows[..], &handles[..], &cache);
            symbolic_replay::replay(view, targets, &before, serial, clock.elapsed());
        }
        if rows.len() > self.options.max_matrix_rows {
            return Err(SigF4Error::Budget(F4Error::TooManyRows {
                limit: self.options.max_matrix_rows,
            }));
        }
        if columns.len() > self.options.max_matrix_columns {
            return Err(SigF4Error::Budget(F4Error::TooManyColumns {
                limit: self.options.max_matrix_columns,
            }));
        }
        Ok((columns, rows, handles, reducers))
    }

    /// Whether this batch's symbolic stage runs its rounds on the team (#1652): the switch, more
    /// than one worker, and none of the routes the readers do not serve. The research
    /// instruments that hook the serial stage keep it.
    fn symbolic_on_team(&self) -> bool {
        let instrumented = [
            cfg!(feature = "research-sigf4-split"),
            #[cfg(feature = "research-adjacent")]
            self.adjacent.is_some(),
            #[cfg(feature = "research-symbolic-census")]
            super::symbolic_census::active(),
            #[cfg(feature = "research-sigf4-replay")]
            symbolic_replay::active(),
        ];
        self.options.parallel_symbolic
            && self.team > 1
            && self.row_reuse.is_none()
            && self.table.readable()
            && !instrumented.contains(&true)
    }

    /// [`Self::symbolic`] a round at a time (#1652). Round 0 is the targets' rows; round `k`
    /// searches, in order, the columns round `k − 1` was first to hold, then builds the rows of
    /// the reducers found. The serial stage's first-in first-out closure does the same searches
    /// and rows in the same order, so the rows, the reducer cache and the searches' running
    /// totals are its own. A round of at least [`symbolic_team::shape`]'s terms whose rows are
    /// all id-backed is read by the team in pieces; any other is built here on the shipped
    /// lookups. The searches stay on this thread: the route each takes reads the running totals
    /// of the ones before it.
    #[allow(clippy::type_complexity)]
    fn symbolic_rounds(
        &mut self,
        targets: &[Row<N>],
    ) -> Result<(Vec<Monomial<N>>, Vec<Row<N>>, Vec<Vec<u32>>, usize), SigF4Error> {
        let clock = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::Symbolic);
        self.table.begin_batch();
        let shape = symbolic_team::shape();
        let team = symbolic_team::Team::<N>::new(self.team);
        let mut work: Vec<u32> = Vec::new();
        let mut rows: Vec<Row<N>> = Vec::with_capacity(targets.len());
        let mut handles: Vec<Vec<u32>> = Vec::with_capacity(targets.len());
        let mut reducers = 0;
        let mut pieces = 0;
        // A round's rows: source, multiplier, the multiplier's hash, and the lead's handle
        // (`NONE` for a target, whose every term is multiplied).
        let mut round: Vec<(RowSource, Monomial<N>, u64, u32)> = targets
            .iter()
            .map(|t| (t.source, t.mult, hash(&t.mult), NONE))
            .collect();
        rows.extend(targets.iter().map(|t| Row {
            sig: t.sig,
            mult: t.mult,
            source: t.source,
        }));
        std::thread::scope(|scope| {
            let mut helpers = Vec::new();
            let finish = symbolic_team::Finish(&team);
            let mut piece = symbolic_team::Piece::default();
            let mut terms: Vec<usize> = Vec::new();
            let mut searched = 0;
            loop {
                terms.clear();
                let mut readable = true;
                for &(source, _, _, lead) in &round {
                    let view = self.terms_of(source);
                    readable &= matches!(view, View::Ids(..));
                    terms.push(view.len() - usize::from(lead != NONE));
                }
                if readable && terms.iter().sum::<usize>() >= shape.min_terms.max(1) {
                    if helpers.is_empty() {
                        for worker in 1..team.workers() {
                            let team = &team;
                            helpers
                                .push(crate::util::team::spawn(scope, move || team.help(worker)));
                        }
                    }
                    for range in symbolic_team::pieces(&terms, shape) {
                        for &(source, mult, hm, lead) in &round[range] {
                            let View::Ids(ids, _) = self.terms_of(source) else {
                                unreachable!("a round the team reads is id-backed")
                            };
                            let start = piece.ids.len();
                            piece
                                .ids
                                .extend_from_slice(&ids[usize::from(lead != NONE)..]);
                            piece.rows.push(symbolic_team::RowSpec {
                                terms: (start, piece.ids.len()),
                                mult,
                                hm,
                                lead,
                            });
                        }
                        team.read(&mut self.table, &mut piece, &mut work, &mut handles);
                        pieces += 1;
                    }
                } else {
                    for &(source, mult, hm, lead) in &round {
                        let view =
                            source_view(&self.inputs, &self.input_hashes, &self.basis, source);
                        let mut row = Vec::with_capacity(view.len());
                        if lead != NONE {
                            row.push(lead);
                        }
                        let from = usize::from(lead != NONE);
                        view.intern_times(&mut self.table, from, &mult, hm, &mut work, &mut row);
                        handles.push(row);
                    }
                }
                round.clear();
                let end = work.len();
                #[cfg(feature = "research-team-idle")]
                let _stage = super::team_idle::stage(super::team_idle::Stage::SymbolicSearch);
                for next in searched..end {
                    let column = work[next];
                    let id = self.reducer(column);
                    if id == NONE {
                        continue;
                    }
                    let e = &self.basis[id as usize];
                    let mult = self
                        .table
                        .mono(column)
                        .checked_div(&e.lead)
                        .expect("the lead divides the column");
                    // Additive: h(mult) = h(column) - h(lead).
                    let hm = self
                        .table
                        .hash_of(column)
                        .wrapping_sub(e.terms.view().lead_hash(&self.table));
                    rows.push(Row {
                        sig: e.sig.times(&mult),
                        mult,
                        source: RowSource::Element(id),
                    });
                    round.push((RowSource::Element(id), mult, hm, next as u32));
                    reducers += 1;
                }
                searched = end;
                if round.is_empty() {
                    break;
                }
            }
            drop(finish);
            crate::util::team::join_all(helpers);
        });
        #[cfg(feature = "research-team-idle")]
        super::team_idle::enter(super::team_idle::Stage::SymbolicOrder);
        let ids = work;
        let monos: Vec<Monomial<N>> = ids.iter().map(|&id| *self.table.mono(id)).collect();
        let by_position = crate::sorting::positions_descending(&monos, self.order);
        let mut position = vec![0u32; monos.len()];
        for (k, &id) in by_position.iter().enumerate() {
            position[id as usize] = k as u32;
        }
        symbolic_team::renumber(&mut handles, &position, self.team);
        let columns: Vec<Monomial<N>> = by_position.iter().map(|&id| monos[id as usize]).collect();
        self.column_ids.clear();
        if self.options.id_terms {
            self.column_ids
                .extend(by_position.iter().map(|&k| ids[k as usize]));
        }
        self.stats.reducer_rows += reducers;
        self.stats.max_matrix_rows = self.stats.max_matrix_rows.max(rows.len());
        self.stats.max_matrix_columns = self.stats.max_matrix_columns.max(columns.len());
        self.stats.symbolic_pieces += pieces;
        self.stats.symbolic += clock.elapsed();
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        if rows.len() > self.options.max_matrix_rows {
            return Err(SigF4Error::Budget(F4Error::TooManyRows {
                limit: self.options.max_matrix_rows,
            }));
        }
        if columns.len() > self.options.max_matrix_columns {
            return Err(SigF4Error::Budget(F4Error::TooManyColumns {
                limit: self.options.max_matrix_columns,
            }));
        }
        Ok((columns, rows, handles, reducers))
    }

    fn terms_of(&self, source: RowSource) -> View<'_, N, F> {
        source_view(&self.inputs, &self.input_hashes, &self.basis, source)
    }

    /// This batch's run-wide id per column, under id-backed terms (#1240).
    fn batch_ids(&self) -> Option<&[u32]> {
        self.options.id_terms.then_some(&self.column_ids[..])
    }

    /// #1415: whether a batch's reducer rows read their elements' coefficients. Id-backed terms
    /// only, and not beside a research census that reads the reducer block as field rows.
    fn shares_coefficients(&self) -> bool {
        #[cfg(feature = "research-reuse")]
        if self.reuse.is_some() {
            return false;
        }
        #[cfg(feature = "research-run-test")]
        if self.options.research.run_test.is_some() || self.options.research.row_sketch {
            return false;
        }
        self.options.shared_coefficients && self.options.id_terms
    }

    /// The coefficients of a reducer row's element, held and not copied.
    fn coefficients_of(&self, source: RowSource) -> Arc<[F]> {
        let RowSource::Element(id) = source else {
            unreachable!("a reducer is a basis-element multiple")
        };
        self.basis[id as usize]
            .terms
            .shared_coefficients()
            .expect("shared reducer rows run under id-backed terms")
    }

    /// Regular elimination: each target, in increasing signature order, is fully reduced by
    /// pivots of strictly smaller signature — reducer multiples, or earlier targets of this batch
    /// (Lairez Algorithm 8 line 98). Returns the new elements in signature order.
    ///
    /// With `workers > 1` (design 2, RFC §6.1 item 1) every target is first reduced against the
    /// reducer block alone, in parallel: targets are independent there, and each pivot use is
    /// still checked against the target's signature. The serial pass then finishes each target in
    /// signature order against earlier targets' results, in place of §6.1 item 2's displacement
    /// claim. Both passes perform only permitted operations, so leads are those of the serial
    /// order (EF Lemma 4.10) and the engine stays deterministic.
    #[allow(clippy::type_complexity)]
    fn eliminate(
        &mut self,
        columns: &[Monomial<N>],
        rows: &[Row<N>],
        handles: Vec<Vec<u32>>,
        reducer_count: usize,
        target_count: usize,
    ) -> Result<Vec<(Signature<N>, Terms<N, F>)>, SigF4Error> {
        let clock = Instant::now();
        // Whatever of the elimination no mark below covers is the serial pass, as it is in the
        // statistics.
        #[cfg(feature = "research-team-idle")]
        let _stage = super::team_idle::stage(super::team_idle::Stage::SerialPass);
        #[cfg(feature = "research-team-idle")]
        let setup = super::team_idle::stage(super::team_idle::Stage::Setup);
        let order = self.order;
        if self.options.check_signatures {
            for (row, handles) in rows.iter().zip(&handles) {
                let terms = self.terms_of(row.source);
                assert_eq!(terms.len(), handles.len(), "one handle per term");
                for (k, &h) in handles.iter().enumerate() {
                    assert_eq!(
                        columns[h as usize],
                        terms.mono(&self.table, k) * row.mult,
                        "a handle names its column"
                    );
                }
            }
        }
        #[cfg(any(test, feature = "research-sigf4"))]
        let handle_bytes: usize = handles.iter().map(|h| vec_bytes(h)).sum();
        // #1415: a shared reducer row keeps its handles, which are its columns, and takes no copy
        // of its element's coefficients; only the targets are built as field rows here. #1542:
        // narrowed first, so the block is never held in four bytes beside the targets.
        let ncols = columns.len();
        let mut handles = handles;
        let reducer_columns: Vec<RowColumns> = if self.shares_coefficients() {
            let narrow = narrows(self.options, ncols);
            handles
                .split_off(target_count)
                .into_iter()
                .map(|columns| RowColumns::new(columns, narrow))
                .collect()
        } else {
            Vec::new()
        };
        let mut sparse_rows: Vec<Vec<(u32, F)>> = rows
            .iter()
            .zip(handles)
            .map(|(row, handles)| self.terms_of(row.source).entries(handles, |h| h))
            .collect();
        let mut reducer_at: Vec<u32> = vec![NONE; ncols];
        let mut reducer_rows: Vec<Vec<(u32, F)>> = sparse_rows.split_off(target_count);
        let reducer_sigs: Vec<Signature<N>> = rows[target_count..].iter().map(|r| r.sig).collect();
        let targets: Vec<(Signature<N>, Vec<(u32, F)>)> = rows[..target_count]
            .iter()
            .map(|r| r.sig)
            .zip(sparse_rows)
            .collect();
        debug_assert_eq!(reducer_rows.len() + reducer_columns.len(), reducer_count);
        for (k, entries) in reducer_rows.iter().enumerate() {
            reducer_at[entries[0].0 as usize] = k as u32;
        }
        for (k, columns) in reducer_columns.iter().enumerate() {
            reducer_at[columns.lead() as usize] = k as u32;
        }

        // #945, #1183, #1408: the reducer block in lane form, when the options and the field
        // allow it and the batch is large enough (#1123). A field has at most one of the lanes.
        let entries: usize = reducer_rows.iter().map(Vec::len).sum::<usize>()
            + reducer_columns.iter().map(RowColumns::len).sum::<usize>()
            + targets.iter().map(|t| t.1.len()).sum::<usize>();
        self.work = self.work.saturating_add(entries as u64);
        self.stats.matrix_entries = self.work;
        // The batch that takes the run past the threshold eliminates on the caller's count; only
        // its symbolic stage, already done, ran on the small team.
        self.team = team_for(self.options, self.work);
        if self.team < self.options.workers {
            self.stats.small_team_batches += 1;
        }
        // #1273, per worker: the pass into lane form is serial, the products are the team's.
        let workers = self.team.max(1) as u64;
        let admits = |on: bool, min_reuse: u32| {
            on && self
                .lane_reuse
                .admits(target_count, u64::from(min_reuse) * workers)
        };
        // #1843: the small lane answers to the same reuse rule, at its own threshold.
        let small = || {
            admits(
                self.options.small_prime_lane,
                self.options.small_prime_lane_min_reuse,
            )
            .then(F::small_prime_lane)
            .flatten()
        };
        let wide = || {
            admits(
                self.options.prime31_lane,
                self.options.prime31_lane_min_reuse,
            )
            .then(F::prime31_lane)
            .flatten()
        };
        let long = || {
            admits(
                self.options.prime64_lane,
                self.options.prime64_lane_min_reuse,
            )
            .then(F::prime64_lane)
            .flatten()
        };
        let sized = entries >= self.options.lane_min_entries;
        let lane = sized.then(|| small().or_else(wide).or_else(long)).flatten();
        // #1384: the workspace is charged at the cell of the lane this run's options and field
        // allow, whether or not the reuse rule, which is per worker, admits this batch to it.
        let charged_cell = sized
            .then(|| {
                (self
                    .options
                    .small_prime_lane
                    .then(F::small_prime_lane)
                    .flatten())
                .or_else(|| self.options.prime31_lane.then(F::prime31_lane).flatten())
                .or_else(|| self.options.prime64_lane.then(F::prime64_lane).flatten())
            })
            .flatten()
            .map_or(0, |lane| lane.cell_bytes());
        // #1296's census reduces its combinations against field rows.
        #[cfg(feature = "research-run-test")]
        let lane = lane.filter(|_| {
            self.options.research.run_test.is_none() && !self.options.research.row_sketch
        });
        self.stats.lane_batches += usize::from(lane.is_some());
        // #1407. The density trace of `research-work` reads the touched path's counters.
        let scan = lane.is_none()
            && self.options.column_scan
            && !cfg!(feature = "research-work")
            && self.lane_reuse.scans(ncols);
        self.stats.scan_batches += usize::from(scan);
        // Each pivot is held once (#945's corrective iteration): in lane form only, unless a
        // research census reads the field rows.
        #[cfg(feature = "research-reuse")]
        let field_copies = lane.is_none() || self.reuse.is_some();
        #[cfg(not(feature = "research-reuse"))]
        let field_copies = lane.is_none();
        #[cfg(feature = "research-sigf4-split")]
        let reducer_entries: u64 = reducer_rows.iter().map(|r| r.len() as u64).sum::<u64>()
            + reducer_columns.iter().map(|r| r.len() as u64).sum::<u64>();
        #[cfg(feature = "research-lane-census")]
        let census_start = super::lane_census::ticks();
        let mut shared_rows: Vec<SharedRow<F>> = Vec::new();
        let lane_rows: Vec<LaneRow<F>> = match &lane {
            None => {
                shared_rows = reducer_columns
                    .into_iter()
                    .zip(&rows[target_count..])
                    .map(|(columns, row)| SharedRow {
                        columns,
                        coefficients: self.coefficients_of(row.source),
                    })
                    .collect();
                Vec::new()
            }
            Some(lane) if field_copies => reducer_rows
                .iter()
                .map(|row| LaneRow::from_monic(lane, lane.kernel(), row))
                .collect(),
            // #1415: each lane row from its own field row, one at a time, so the block is never
            // held whole in field form.
            Some(lane) if !reducer_columns.is_empty() => reducer_columns
                .into_iter()
                .zip(&rows[target_count..])
                .map(|(columns, row)| {
                    if self.options.shared_lane_reducers && lane.is_31_bit() {
                        let columns = match columns {
                            RowColumns::Wide(c) if ncols <= 1 << 16 => {
                                SharedLaneColumns::Narrow(c.into_iter().map(|c| c as u16).collect())
                            }
                            RowColumns::Wide(c) => SharedLaneColumns::Wide(c),
                            RowColumns::Narrow(c) => SharedLaneColumns::Narrow(c),
                        };
                        LaneRow::from_shared(lane, columns, self.coefficients_of(row.source))
                    } else {
                        let row = self
                            .terms_of(row.source)
                            .entries(columns.into_wide(), |h| h);
                        LaneRow::from_monic(lane, lane.kernel(), &row)
                    }
                })
                .collect(),
            Some(lane) => std::mem::take(&mut reducer_rows)
                .into_iter()
                .map(|row| LaneRow::from_monic(lane, lane.kernel(), &row))
                .collect(),
        };
        #[cfg(feature = "research-lane-census")]
        super::lane_census::batch(
            census_start,
            lane.as_ref().map(|_| lane_rows.as_slice()),
            reducer_count,
            entries,
            targets.iter().map(|t| t.1.len()).sum(),
        );
        #[cfg(feature = "research-band-census")]
        super::band_census::batch(lane.is_some());
        let block = ReducerBlock {
            order,
            rows: &reducer_rows,
            shared: &shared_rows,
            sigs: &reducer_sigs,
            at: &reducer_at,
            ncols,
            scan,
            lane: lane.map(|lane| (lane, lane_rows.as_slice())),
            field_copies,
            charged_cell,
        };
        self.stats.elimination_setup += clock.elapsed();
        #[cfg(feature = "research-team-idle")]
        drop(setup);
        if self.options.parallel_cascade {
            if let Some(done) = self.claim(&block, &targets, columns, clock, entries)? {
                return Ok(done);
            }
        }
        #[cfg(feature = "research-sigf4-split")]
        let mut split = super::BatchSplit {
            targets: target_count,
            reducers: reducer_count,
            columns: ncols,
            entries: targets.iter().map(|t| t.1.len() as u64).sum::<u64>() + reducer_entries,
            setup: clock.elapsed(),
            // The count before the batch; the difference is taken when it is pushed.
            band_rows: self.stats.band_rows,
            ..Default::default()
        };
        #[cfg(feature = "research-sigf4-split")]
        for row in block.lane.iter().flat_map(|(_, rows)| rows.iter()) {
            split.lane_nonzeros += row.nonzeros();
            if row.is_sparse() {
                split.lane_sparse_nonzeros += row.nonzeros();
            }
        }
        // Charged as the parallel cascade charges (#962): the batch's fixed bytes up front, then
        // each final row as it is made. A crossing abandons the batch before any of it is settled.
        let mut live = LiveBudget::new(self.options.max_live_bytes, self.live_watch.clone());
        // A claim batch redone here (#961) keeps the cascade's phase A, even at one worker, so
        // its products stay the cascade's.
        // #1606: the census runs the block pass at one worker, on this thread.
        #[cfg(feature = "research-band-census")]
        let counted = super::band_census::block_first();
        #[cfg(not(feature = "research-band-census"))]
        let counted = false;
        let phase_a = self.team > 1 || self.options.parallel_cascade || counted;
        let phase_a_workers = if phase_a { self.team.max(1) } else { 0 };
        if let Err(stop) = live.charge(self.fixed_bytes(&block, entries)) {
            return Err(self.abandon(&live, clock, stop));
        }
        #[cfg(feature = "research-sigf4-split")]
        let pass_clock = Instant::now();
        let prereduced: Vec<Reduced<F>> = if phase_a {
            let prereducing = Instant::now();
            #[cfg(feature = "research-team-idle")]
            let _stage = super::team_idle::stage(super::team_idle::Stage::Prereduce);
            let job = PhaseA {
                block: &block,
                targets: &targets,
                workers: phase_a_workers,
                band: self.bands(&block),
            };
            if job.band {
                self.stats.band_rows += targets.len();
            }
            let done = if counted {
                job.serial()
            } else {
                match F::run_concurrent(job) {
                    Ok(done) => done,
                    Err(job) => job.serial(),
                }
            };
            self.stats.elimination_prereduce += prereducing.elapsed();
            done
        } else {
            Vec::new()
        };
        #[cfg(feature = "research-sigf4-split")]
        {
            split.parallel_pass = pass_clock.elapsed();
            split.parallel_products = prereduced.iter().map(|r| r.1).sum();
        }
        #[cfg(feature = "research-sigf4-split")]
        let pass_clock = Instant::now();
        let scratch = phase_a_workers * block.workspace_bytes()
            + prereduced
                .iter()
                .map(|(row, _)| std::mem::size_of_val(row.as_slice()))
                .sum::<usize>();
        self.stats.claim_peak_scratch_bytes = self.stats.claim_peak_scratch_bytes.max(scratch);
        let mut prereduced = prereduced.into_iter();

        let mut target_at: Vec<u32> = vec![NONE; ncols];
        // Every target's outcome in signature order; `target_at` indexes the elements among them.
        let mut finals: Vec<(Signature<N>, Kind, Vec<(u32, F)>, u64)> = Vec::new();
        let mut workspace = block.workspace();
        // #945: each element's row in lane form, beside `finals`, when the batch uses lanes.
        let mut final_lanes: Vec<Option<LaneRow<F>>> = Vec::new();
        let check = self.options.check_signatures;
        #[cfg(feature = "research-sigf4-replay")]
        let mut replay = super::replay::Recorder::new(ncols);
        // #961: a reducer multiple of this degree whose lead an element of smaller signature now
        // holds is itself a row to reduce, at its own signature: promoted to a target here, as a
        // whole-matrix echelon in signature order would reduce it, rather than left to a pair a
        // later batch of this degree takes. Its row and every column it reaches are already in
        // the matrix. Largest signature first, so the least pops from the end.
        let mut taken: HashSet<Signature<N>> = targets.iter().map(|(t, _)| *t).collect();
        let mut promoted: Vec<(Signature<N>, u32)> = Vec::new();
        #[cfg(feature = "research-abandon-census")]
        let (mut promotions, mut originals) = (Vec::new(), Vec::new());
        // The census replays the rows this pass reduced, promoted ones included, in its order.
        #[cfg(feature = "research-reuse")]
        let mut reduced_rows: Vec<(Signature<N>, Vec<(u32, F)>)> = Vec::new();
        #[cfg(feature = "research-run-test")]
        let mut run_census = self
            .options
            .research
            .run_test
            .filter(|_| !phase_a)
            .map(|s| {
                let sigs: Vec<Signature<N>> = targets.iter().map(|t| t.0).collect();
                super::run_test::RunCensus::<F>::new(
                    s,
                    self.stats.batches,
                    &sigs,
                    &reducer_sigs,
                    order,
                    ncols,
                    false,
                )
            });
        #[cfg(feature = "research-run-test")]
        let mut cross_census = self
            .options
            .research
            .run_test
            .filter(|_| !phase_a)
            .map(|s| {
                let sigs: Vec<Signature<N>> = targets.iter().map(|t| t.0).collect();
                super::run_test::RunCensus::<F>::new(
                    s,
                    self.stats.batches,
                    &sigs,
                    &reducer_sigs,
                    order,
                    ncols,
                    true,
                )
            });
        #[cfg(feature = "research-run-test")]
        let mut sketch = (self.options.research.row_sketch && !phase_a).then(|| {
            super::row_sketch::RowSketch::<N, F>::new(
                self.stats.batches,
                block.rows,
                block.sigs,
                block.at,
                order,
            )
        });
        let mut zero_test = match self.sketch.as_mut() {
            Some(run) if run.admits(target_count, entries) => {
                run.begin::<N, F>(block.sigs, block.at, order)
            }
            _ => None,
        };
        // #1607: the serial pass four targets to a sweep. The zero test settles rows the sweep
        // would reduce, and a batch that ran phase A has no reducer left to share.
        let mut band = (!phase_a && zero_test.is_none() && self.bands(&block))
            .then(|| {
                block
                    .lane
                    .as_ref()
                    .and_then(|(lane, _)| LaneBand::new(*lane, ncols))
            })
            .flatten()
            .map(SerialBand::new);
        if band.is_some() {
            self.stats.claim_peak_scratch_bytes = self
                .stats
                .claim_peak_scratch_bytes
                .max(scratch + LaneBand::<F>::bytes(ncols));
        }
        let mut next = 0;
        loop {
            let from_targets = match (targets.get(next), promoted.last()) {
                (None, None) => break,
                (Some((t, _)), Some((p, _))) => t.cmp_in(p, order) == Ordering::Less,
                (target, _) => target.is_some(),
            };
            #[cfg(feature = "research-run-test")]
            let index = from_targets.then_some(next);
            // #1607: with none waiting, the next targets are swept as one band: as many, up to
            // four, as come before every promoted row, and two at least.
            let mut swept: Option<(usize, BandRow<F>)> = None;
            if let (true, Some(band)) = (from_targets, band.as_mut()) {
                if band.rows.is_empty() {
                    let least = promoted.last().map(|(p, _)| *p);
                    let rows: Vec<&[(u32, F)]> = targets[next..]
                        .iter()
                        .take(BAND_ROWS)
                        .take_while(|(t, _)| {
                            least.is_none_or(|p| t.cmp_in(&p, order) == Ordering::Less)
                        })
                        .map(|(_, row)| row.as_slice())
                        .collect();
                    if rows.len() >= 2 {
                        let sigs = &targets[next..next + rows.len()];
                        let (_, reducers) = block.lane.as_ref().expect("a band reduces in a lane");
                        #[cfg(feature = "research-sigf4-split")]
                        let mut cascaded = [0u64; BAND_ROWS];
                        let done = band.band.sweep(
                            &rows,
                            |k, c| {
                                let t = &sigs[k].0;
                                if block.admits(c, t) {
                                    return Some(&reducers[block.at[c] as usize]);
                                }
                                let at = target_at[c];
                                if at == NONE {
                                    return None;
                                }
                                assert!(
                                    !check
                                        || finals[at as usize].0.cmp_in(t, order) == Ordering::Less,
                                    "an earlier target must have a smaller signature"
                                );
                                let row = final_lanes[at as usize]
                                    .as_ref()
                                    .expect("an element of a lane batch has a lane row");
                                #[cfg(feature = "research-sigf4-split")]
                                {
                                    cascaded[k] += row.nonzeros();
                                }
                                Some(row)
                            },
                            |k, c| {
                                // A row that will promote a reducer (#961) freezes the rows
                                // the promoted one comes before: it may be their pivot.
                                let t = &sigs[k].0;
                                let pivot =
                                    block.classify(t, &[(c as u32, F::one())]) == Kind::Element;
                                let promotes = pivot
                                    .then(|| self.promotion(&block, t, c as u32, &taken))
                                    .flatten();
                                let keep = match promotes {
                                    Some((s, _)) => {
                                        k + 1
                                            + sigs[k + 1..]
                                                .iter()
                                                .take_while(|(later, _)| {
                                                    later.cmp_in(&s, order) == Ordering::Less
                                                })
                                                .count()
                                    }
                                    None => sigs.len(),
                                };
                                BandLead { pivot, keep }
                            },
                        );
                        #[cfg(feature = "research-sigf4-split")]
                        {
                            band.cascaded = cascaded;
                        }
                        self.stats.band_rows += done.len();
                        band.rows = done.into_iter().enumerate().collect();
                    }
                }
                swept = band.rows.pop_front();
            }
            let (t, entries, earlier) = if from_targets {
                let (t, raw) = &targets[next];
                next += 1;
                let (entries, earlier) = match (&swept, band.as_mut()) {
                    // A swept row is done, or frozen: then what is left of it goes on below.
                    (Some((k, row)), Some(band)) => {
                        let placed = band.finals;
                        let rest = row.frozen.map_or_else(Vec::new, |from| {
                            band.band.resume(*k, from, row.applied, |j| {
                                final_lanes[placed[j]]
                                    .as_ref()
                                    .expect("an applied band row is an element")
                            })
                        });
                        (rest, 0)
                    }
                    _ => prereduced.next().unwrap_or_else(|| (raw.clone(), 0)),
                };
                (*t, entries, earlier)
            } else {
                let (t, r) = promoted.pop().expect("matched above");
                (t, block.reducer_entries(r as usize), 0)
            };
            #[cfg(feature = "research-reuse")]
            if self.reuse.is_some() {
                reduced_rows.push((t, entries.clone()));
            }
            #[cfg(feature = "research-run-test")]
            for census in [run_census.as_mut(), cross_census.as_mut()] {
                let (Some(census), Some(i)) = (census, index) else {
                    continue;
                };
                census.before(
                    i,
                    |k| targets[k].1.as_slice(),
                    |c| {
                        block.admissible_pivot(c, &t).or_else(|| {
                            (target_at[c] != NONE).then(|| {
                                PivotRow::Field(finals[target_at[c] as usize].2.as_slice())
                            })
                        })
                    },
                );
            }
            #[cfg(feature = "research-run-test")]
            if let Some(sketch) = sketch.as_mut() {
                sketch.before(&t, &entries);
            }
            #[cfg(feature = "research-run-test")]
            let mut cascaded = false;
            #[cfg(feature = "research-sigf4-split")]
            let mut cascade = 0u64;
            #[cfg(feature = "research-lane-census")]
            super::lane_census::row_begin(entries.len());
            #[cfg(feature = "research-band-census")]
            super::band_census::row_begin(super::band_census::Phase::Finish, from_targets);
            // #1184: a row the zero test rules is settled as zero without being reduced.
            let verdict = zero_test.as_mut().map(|z| {
                let rows = SketchRows {
                    block: &block,
                    finals: &finals,
                    lanes: &final_lanes,
                };
                z.rules_zero(&t, &entries, &rows)
            });
            let unreduced: &[(u32, F)] = match verdict {
                Some(Verdict::Zero) => &[],
                _ => &entries,
            };
            let (mut out, mut later) = workspace.reduce_pivots(unreduced, |c| {
                let pivot = if let Some(pivot) = block.admissible_pivot(c, &t) {
                    Some(pivot)
                } else if target_at[c] != NONE {
                    let (s, _, entries, _) = &finals[target_at[c] as usize];
                    assert!(
                        !check || s.cmp_in(&t, order) == Ordering::Less,
                        "an earlier target must have a smaller signature"
                    );
                    let pivot = match &final_lanes[target_at[c] as usize] {
                        Some(row) => PivotRow::Lane(row),
                        None => PivotRow::Field(entries.as_slice()),
                    };
                    #[cfg(feature = "research-sigf4-split")]
                    {
                        cascade += pivot.products();
                    }
                    #[cfg(feature = "research-run-test")]
                    {
                        cascaded = true;
                    }
                    Some(pivot)
                } else {
                    None
                };
                #[cfg(feature = "research-sigf4-replay")]
                replay.step(
                    c,
                    pivot.as_ref().map(|p| p.products() as usize + 1),
                    pivot.is_some() && !block.admits(c, &t),
                );
                #[cfg(feature = "research-lane-census")]
                super::lane_census::pivot(pivot.as_ref());
                #[cfg(feature = "research-band-census")]
                super::band_census::pivot(
                    c,
                    pivot.as_ref(),
                    block.admits(c, &t),
                    block.at[c] != NONE,
                );
                pivot
            });
            // #1607: a swept row's entries and products come first. A row of its own band that
            // it applied costs that row's length, known now that the row is finished.
            let mut swept_place = None;
            if let (Some((k, row)), Some(band)) = (swept, band.as_ref()) {
                let own: u64 = (0..k)
                    .filter(|j| row.applied >> j & 1 == 1)
                    .map(|j| {
                        final_lanes[band.finals[j]]
                            .as_ref()
                            .map_or(0, LaneRow::nonzeros)
                    })
                    .sum();
                later += row.products + own;
                #[cfg(feature = "research-sigf4-split")]
                {
                    cascade += own + band.cascaded[k];
                }
                let mut whole = row.out;
                whole.append(&mut out);
                out = whole;
                swept_place = Some(k);
            }
            #[cfg(feature = "research-lane-census")]
            super::lane_census::row_end(out.len(), later);
            #[cfg(feature = "research-sigf4-replay")]
            replay.end(earlier, out.first().map(|e| e.0));
            #[cfg(feature = "research-sigf4-split")]
            {
                split.cascade_products += cascade;
                split.serial_reducer_products += later - cascade;
                split.cascading_targets += usize::from(cascade > 0);
            }
            #[allow(unused_mut)]
            let mut kind = block.classify(&t, &out);
            #[cfg(feature = "research-run-test")]
            for census in [run_census.as_mut(), cross_census.as_mut()]
                .into_iter()
                .flatten()
            {
                census.after(index, kind, earlier + later);
            }
            #[cfg(feature = "research-run-test")]
            if let Some(sketch) = sketch.as_mut() {
                sketch.after(kind, earlier + later, cascaded, index.is_none());
            }
            #[cfg(any(test, feature = "research-sigf4"))]
            if kind != Kind::Zero {
                kind = self.inject_false_zero(&t, kind);
            }
            if kind == Kind::Element {
                let inverse = out[0].1.inverse();
                for (_, v) in &mut out {
                    *v *= inverse;
                }
            }
            #[cfg(feature = "research-run-test")]
            if let (Some(sketch), Kind::Element) = (sketch.as_mut(), kind) {
                sketch.element(&out);
            }
            if let Some(z) = zero_test.as_mut() {
                if verdict == Some(Verdict::Sample) {
                    z.sampled(earlier + later);
                }
                if kind == Kind::Element {
                    z.element(finals.len(), out[0].0);
                }
            }
            if kind == Kind::Element {
                let lead = out[0].0;
                target_at[lead as usize] = finals.len() as u32;
                if let Some((s, r)) = self.promotion(&block, &t, lead, &taken) {
                    taken.insert(s);
                    let at =
                        promoted.partition_point(|(p, _)| p.cmp_in(&s, order) == Ordering::Greater);
                    promoted.insert(at, (s, r));
                    self.stats.targets += 1;
                    self.stats.promoted_reducers += 1;
                    #[cfg(feature = "research-abandon-census")]
                    promotions.push(super::abandon_census::Promotion {
                        by: finals.len(),
                        below: targets
                            .partition_point(|(t, _)| t.cmp_in(&s, order) == Ordering::Less),
                    });
                }
            }
            #[cfg(feature = "research-abandon-census")]
            originals.push(from_targets);
            let out_lane = if kind == Kind::Element {
                block.lane_row(&out)
            } else {
                None
            };
            // #1384: charged in field form, whichever form is kept.
            let bytes = std::mem::size_of_val(out.as_slice());
            if out_lane.is_some() && !block.field_copies {
                out = Vec::new();
            }
            if let Err(stop) = live.charge(bytes) {
                return Err(self.abandon(&live, clock, stop));
            }
            final_lanes.push(out_lane);
            finals.push((t, kind, out, earlier + later));
            if let (Some(k), Some(band)) = (swept_place, band.as_mut()) {
                band.finals[k] = finals.len() - 1;
            }
        }
        #[cfg(feature = "research-sigf4-replay")]
        replay.finish();
        #[cfg(feature = "research-run-test")]
        if let Some(census) = run_census {
            self.stats.run_test.push(census.finish());
        }
        #[cfg(feature = "research-run-test")]
        if let Some(census) = cross_census {
            self.stats.run_test_cross.push(census.finish());
        }
        #[cfg(feature = "research-run-test")]
        if let Some(sketch) = sketch {
            self.stats.row_sketch.push(sketch.record);
        }
        #[cfg(feature = "research-reuse")]
        self.census_reuse(
            columns,
            &block,
            &rows[target_count..],
            &reduced_rows,
            &finals,
        );
        #[cfg(feature = "research-sigf4-split")]
        {
            split.targets = finals.len();
            split.serial_pass = pass_clock.elapsed();
            split.band_rows = self.stats.band_rows - split.band_rows;
            self.stats.split.batches.push(split);
        }
        if let (Some(run), Some(z)) = (self.sketch.as_mut(), zero_test.as_ref()) {
            run.end(z, &mut self.stats.sketch);
        }
        #[cfg(any(test, feature = "research-sigf4"))]
        self.record_held(&block, &targets, &finals, &final_lanes, handle_bytes);
        #[cfg(feature = "research-abandon-census")]
        if let Some(cascade) = self.abandoned.take() {
            let rows = finals.iter().zip(&final_lanes).zip(&originals);
            let redone: Vec<_> = rows
                .map(|(((_, kind, row, products), lane), &original)| {
                    let row = block.field_row(row.clone(), lane.clone());
                    super::abandon_census::Redone {
                        original,
                        outcome: (*kind, row, *products),
                    }
                })
                .collect();
            let batch = (self.stats.batches - 1, reducer_count, ncols);
            let record = super::abandon_census::compare(batch, &cascade, &redone, &promotions);
            self.stats.abandoned.push(record);
        }
        self.stats.claim_peak_live_bytes = self.stats.claim_peak_live_bytes.max(live.peak);
        let settling = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let _settling = super::team_idle::stage(super::team_idle::Stage::Settle);
        let mut results = Vec::new();
        for ((t, kind, row, products), lane_row) in finals.into_iter().zip(final_lanes) {
            let row = block.field_row(row, lane_row);
            self.settle(t, kind, &row, products, columns);
            if kind == Kind::Element {
                results.push((t, row));
            }
        }
        self.stats.elimination_settle += settling.elapsed();
        self.stats.elimination += clock.elapsed();
        Ok(finish_batch(results, columns, self.batch_ids()))
    }

    /// #1031: census this batch's reducer reuse, with the engine's own product count beside it.
    /// `targets` are the rows the serial pass reduced, in its order, promoted rows (#961) included.
    #[cfg(feature = "research-reuse")]
    #[allow(clippy::type_complexity)]
    fn census_reuse(
        &mut self,
        columns: &[Monomial<N>],
        block: &ReducerBlock<'_, N, F>,
        reducer_rows: &[Row<N>],
        targets: &[(Signature<N>, Vec<(u32, F)>)],
        finals: &[(Signature<N>, Kind, Vec<(u32, F)>, u64)],
    ) {
        use crate::grobner::reuse_census::{Reducer, StoreContext, Target};
        let Some(census) = self.reuse.as_mut() else {
            return;
        };
        let reducers: Vec<Reducer<'_, N, Signature<N>, F>> = reducer_rows
            .iter()
            .zip(block.rows)
            .map(|(row, entries)| {
                let RowSource::Element(element) = row.source else {
                    unreachable!("a reducer is a basis-element multiple")
                };
                Reducer {
                    element,
                    multiplier: row.mult,
                    lead: row.mult * self.basis[element as usize].lead,
                    signature: row.sig,
                    row: entries,
                }
            })
            .collect();
        let targets: Vec<Target<'_, Signature<N>, F>> = targets
            .iter()
            .map(|(signature, row)| Target {
                signature: *signature,
                row,
            })
            .collect();
        let order = self.order;
        let cmp = move |a: &Signature<N>, b: &Signature<N>| a.cmp_in(b, order);
        let live = finals.iter().map(|f| f.3).sum();
        let leads: Vec<Monomial<N>> = self.basis.iter().map(|e| e.lead).collect();
        let context = StoreContext {
            columns,
            leads: &leads,
        };
        debug_assert_eq!(columns.len(), block.ncols);
        census.observe_with_store(context, &reducers, &targets, Some(&cmp), Some(live));
    }

    /// #1542's count of what the batch holds now, its last target reduced.
    #[cfg(any(test, feature = "research-sigf4"))]
    #[allow(clippy::type_complexity)]
    fn record_held(
        &mut self,
        block: &ReducerBlock<'_, N, F>,
        targets: &[(Signature<N>, Vec<(u32, F)>)],
        finals: &[(Signature<N>, Kind, Vec<(u32, F)>, u64)],
        final_lanes: &[Option<LaneRow<F>>],
        handles: usize,
    ) {
        let lane_rows = block.lane.as_ref().map_or(&[][..], |(_, rows)| rows);
        let lane_bytes = |row: &LaneRow<F>| row.bytes() + size_of::<LaneRow<F>>();
        let reducer_entries = block.rows.iter().map(Vec::len).sum::<usize>()
            + block.shared.iter().map(|r| r.columns.len()).sum::<usize>();
        let reducer_entries = if block.rows.is_empty() && block.shared.is_empty() {
            lane_rows.iter().map(|r| r.nonzeros() as usize + 1).sum()
        } else {
            reducer_entries
        };
        let shared_indices: usize = block.shared.iter().map(|r| r.columns.bytes()).sum();
        let lane_indices: usize = lane_rows.iter().map(LaneRow::index_bytes).sum();
        let finals_bytes: usize = finals.iter().map(|f| vec_bytes(&f.2)).sum::<usize>()
            + final_lanes.iter().flatten().map(lane_bytes).sum::<usize>();
        let element_entries = finals
            .iter()
            .zip(final_lanes)
            .filter(|(f, _)| f.1 == Kind::Element)
            .map(|(f, lane)| {
                lane.as_ref()
                    .map_or(f.2.len(), |r| r.nonzeros() as usize + 1)
            })
            .sum();
        self.stats.held.push(HeldBytes {
            columns: block.ncols,
            lane: block.lane.is_some(),
            handles,
            reducer_entries,
            reducers: block.rows.iter().map(|r| vec_bytes(r)).sum::<usize>()
                + shared_indices
                + std::mem::size_of_val(block.shared)
                + lane_rows.iter().map(lane_bytes).sum::<usize>(),
            reducer_indices: shared_indices + lane_indices,
            target_entries: targets.iter().map(|t| t.1.len()).sum(),
            targets: targets.iter().map(|t| vec_bytes(&t.1)).sum(),
            finals: finals_bytes,
            element_entries,
            fixed: block.ncols * (size_of::<Monomial<N>>() + 2 * size_of::<u32>())
                + block.workspace_bytes(),
            basis_terms: self.basis.iter().map(|e| e.terms.len()).sum(),
            basis: self.basis.iter().map(|e| e.terms.bytes()).sum(),
        });
    }

    /// Records a serial batch abandoned on its live budget, whole and before any settlement.
    fn abandon(&mut self, live: &LiveBudget, clock: Instant, stop: SigF4Error) -> SigF4Error {
        self.stats.claim_peak_live_bytes = self.stats.claim_peak_live_bytes.max(live.peak);
        self.stats.elimination += clock.elapsed();
        stop
    }

    /// #1607: whether the serial pass and design 2's pass reduce this batch's targets four to a
    /// sweep. Off under the parallel cascade, whose batches reduce elsewhere
    /// ([`super::SignatureTuning::band_cascade`]) and whose redone batches keep its products.
    fn bands(&self, block: &ReducerBlock<'_, N, F>) -> bool {
        !self.options.parallel_cascade && self.sweeps(block)
    }

    /// Whether a band may sweep this batch: the switch is on, the batch is in the 31-bit lane,
    /// and enough of its reducer block is stored sparse. Off wherever a research instrument
    /// reads the one-row pass pivot by pivot.
    fn sweeps(&self, block: &ReducerBlock<'_, N, F>) -> bool {
        if !self.options.band
            || cfg!(any(
                feature = "research-lane-census",
                feature = "research-sigf4-replay",
                feature = "research-run-test"
            ))
        {
            return false;
        }
        #[cfg(any(test, feature = "research-sigf4"))]
        if self.options.research.false_zero.is_some() {
            return false;
        }
        #[cfg(feature = "research-reuse")]
        if self.reuse.is_some() {
            return false;
        }
        let Some((_, rows)) = block.lane.as_ref().filter(|(lane, _)| lane.bands()) else {
            return false;
        };
        let (mut sparse, mut all) = (0u64, 0u64);
        for row in rows.iter() {
            all += row.nonzeros();
            if row.is_sparse() {
                sparse += row.nonzeros();
            }
        }
        sparse * 100 >= all * u64::from(self.options.band_min_sparse_percent)
    }

    /// The bytes a batch holds from its first row operation to its last, on either cascade:
    /// [`batch_fixed_bytes`] and, under [`super::SignatureTuning::row_reuse`], the buffer of its row
    /// handles (#1634).
    fn fixed_bytes(&self, block: &ReducerBlock<'_, N, F>, entries: usize) -> usize {
        let held = self.row_reuse.as_ref().map_or(0, RowReuse::held_bytes);
        batch_fixed_bytes(block, entries) + held
    }

    /// #961's promotion test for an element of signature `t` with lead column `lead`: the
    /// reducer row there, when it has `t`'s degree, a larger signature, is not yet a target of the
    /// batch, and no known syzygy covers it.
    fn promotion(
        &self,
        block: &ReducerBlock<'_, N, F>,
        t: &Signature<N>,
        lead: u32,
        taken: &HashSet<Signature<N>>,
    ) -> Option<(Signature<N>, u32)> {
        let r = block.at[lead as usize];
        if r == NONE {
            return None;
        }
        let s = block.sigs[r as usize];
        (s.degree() == t.degree()
            && s.cmp_in(t, self.order) == Ordering::Greater
            && !taken.contains(&s)
            && self.syzygies.covering(&s).is_none())
        .then_some((s, r))
    }

    /// The parallel cascade (M31-S2): #902's prereduce + claim schedule, then design 1's
    /// accounting in signature order. A stopped batch is abandoned whole, before any insertion.
    ///
    /// `None` when design 1 would promote a reducer row (#961): the cascade's target set is fixed,
    /// so the batch is redone by design 1 and its rows stay design 1's. The first promotion is
    /// found from these outcomes, which equal design 1's up to it.
    #[allow(clippy::type_complexity)]
    fn claim(
        &mut self,
        block: &ReducerBlock<'_, N, F>,
        targets: &[(Signature<N>, Vec<(u32, F)>)],
        columns: &[Monomial<N>],
        clock: Instant,
        entries: usize,
    ) -> Result<Option<Vec<(Signature<N>, Terms<N, F>)>>, SigF4Error> {
        let rows_bytes = self.fixed_bytes(block, entries);
        let job = Claim {
            block,
            targets,
            workers: self.team.max(1),
            check: self.options.check_signatures,
            deadline: self.wall.map(|(start, budget)| start + budget),
            live_limit: self.options.max_live_bytes,
            watch: self.live_watch.clone(),
            fixed_bytes: rows_bytes,
            band: self.options.band_cascade && self.sweeps(block),
            #[cfg(test)]
            adversary: self.options.research.adversary,
        };
        if job.band {
            self.stats.band_rows += targets.len();
        }
        let done = match F::run_concurrent(job) {
            Ok(done) => done,
            Err(job) => job.serial(),
        };
        let report = match done {
            Ok(report) => report,
            Err(stop) => {
                self.stats.elimination += clock.elapsed();
                return Err(SigF4Error::Budget(match stop {
                    Stop::Wall => {
                        // Without a budget only the tests' adversary stops a batch on the wall.
                        let (start, budget) = self.wall.unwrap_or((clock, Duration::ZERO));
                        F4Error::TimeBudgetExceeded {
                            degree: targets[0].0.degree(),
                            elapsed_millis: millis(start.elapsed()),
                            budget_millis: millis(budget),
                        }
                    }
                    Stop::LiveBytes { bytes, limit } => F4Error::TooManyLiveBytes { bytes, limit },
                    Stop::Resident(over) => over.into(),
                }));
            }
        };
        self.stats.claim_announcement_waits += report.announcement_waits;
        self.stats.claim_final_waits += report.final_waits;
        self.stats.claim_phase_a += report.phase_a;
        self.stats.claim_cascade += report.cascade;
        self.stats.claim_peak_live_bytes =
            self.stats.claim_peak_live_bytes.max(report.peak_live_bytes);
        self.stats.claim_peak_scratch_bytes = self
            .stats
            .claim_peak_scratch_bytes
            .max(report.scratch_bytes);
        let taken: HashSet<Signature<N>> = targets.iter().map(|(t, _)| *t).collect();
        let promotes = targets.iter().zip(&report.outcomes).any(|((t, _), o)| {
            let lead = o
                .row
                .first()
                .map(|e| e.0)
                .or(o.lane.as_ref().map(LaneRow::lead));
            o.kind == Kind::Element
                && lead.is_some_and(|lead| self.promotion(block, t, lead, &taken).is_some())
        });
        // #1649: with no promoted row an element, the cascade's rows are design 1's.
        let mut kept = Vec::new();
        let mut promotes = promotes;
        if promotes && self.options.keep_cascade && self.keeps() {
            let reducing = Instant::now();
            #[cfg(feature = "research-team-idle")]
            let stage = super::team_idle::stage(super::team_idle::Stage::Promoted);
            let (rows, products) = self.reduce_promoted(block, targets, &report.outcomes);
            #[cfg(feature = "research-team-idle")]
            drop(stage);
            self.stats.claim_promoted += reducing.elapsed();
            let bytes: usize = rows
                .iter()
                .flatten()
                .map(|p| std::mem::size_of_val(p.row.as_slice()))
                .sum();
            let fits = self
                .options
                .max_live_bytes
                .is_none_or(|limit| report.peak_live_bytes.saturating_add(bytes) <= limit);
            match rows {
                Some(rows) if fits => {
                    self.stats.claim_peak_live_bytes = self
                        .stats
                        .claim_peak_live_bytes
                        .max(report.peak_live_bytes + bytes);
                    self.stats.claim_promotion_kept += 1;
                    self.stats.targets += rows.len();
                    self.stats.promoted_reducers += rows.len();
                    kept = rows;
                    promotes = false;
                }
                _ => self.stats.claim_discarded_products += products,
            }
        }
        #[cfg(feature = "research-cascade-census")]
        super::cascade_census::batch_end(
            block.lane.is_some(),
            promotes,
            report.outcomes.iter().map(|o| o.products).sum(),
        );
        if promotes {
            self.stats.claim_promotion_fallbacks += 1;
            self.stats.claim_discarded_products +=
                report.outcomes.iter().map(|o| o.products).sum::<u64>();
            #[cfg(feature = "research-abandon-census")]
            {
                let outcomes = report.outcomes.into_iter();
                let rows = outcomes.map(|o| (o.kind, block.field_row(o.row, o.lane), o.products));
                self.abandoned = Some(rows.collect());
            }
            return Ok(None);
        }
        let settling = Instant::now();
        #[cfg(feature = "research-team-idle")]
        let _settling = super::team_idle::stage(super::team_idle::Stage::Settle);
        let mut results = Vec::new();
        let mut kept = kept.into_iter().peekable();
        for (k, ((t, _), outcome)) in targets.iter().zip(report.outcomes).enumerate() {
            while let Some(p) = kept.next_if(|p| p.before == k) {
                self.settle(p.sig, p.kind, &p.row, p.products, columns);
            }
            let row = block.field_row(outcome.row, outcome.lane);
            self.settle(*t, outcome.kind, &row, outcome.products, columns);
            if outcome.kind == Kind::Element {
                results.push((*t, row));
            }
        }
        for p in kept {
            self.settle(p.sig, p.kind, &p.row, p.products, columns);
        }
        self.stats.elimination_settle += settling.elapsed();
        self.stats.elimination += clock.elapsed();
        Ok(Some(finish_batch(results, columns, self.batch_ids())))
    }

    /// Whether a batch's rows may be kept at a promotion (#1649): not where the serial pass
    /// would settle a row otherwise than by reducing it, or an instrument reads its redo.
    fn keeps(&self) -> bool {
        #[cfg(any(test, feature = "research-sigf4"))]
        if self.options.research.false_zero.is_some() {
            return false;
        }
        #[cfg(feature = "research-reuse")]
        if self.reuse.is_some() {
            return false;
        }
        self.sketch.is_none()
    }

    /// #1649: design 1's promoted rows (#961) for a batch the parallel cascade finished, each
    /// reduced as design 1 reduces it: in signature order among the targets, against the
    /// reducers its signature admits and the elements of smaller signature. `outcomes` are
    /// design 1's up to the first promoted row; a promoted row that ends zero or singular is no
    /// pivot and promotes nothing, so they are design 1's up to the next one, and so on.
    ///
    /// `None` at the first promoted row that ends as an element: it may be a pivot for the
    /// targets after it, and the outcomes past it are not known to be design 1's. Beside it, the
    /// multiply-accumulates spent on promoted rows.
    fn reduce_promoted(
        &self,
        block: &ReducerBlock<'_, N, F>,
        targets: &[(Signature<N>, Vec<(u32, F)>)],
        outcomes: &[Outcome<F>],
    ) -> (Option<Vec<PromotedRow<N, F>>>, u64) {
        let order = self.order;
        let mut taken: HashSet<Signature<N>> = targets.iter().map(|(t, _)| *t).collect();
        // Largest signature first, so the least pops from the end.
        let mut promoted: Vec<(Signature<N>, u32)> = Vec::new();
        let mut target_at: Vec<u32> = vec![NONE; block.ncols];
        let mut workspace = block.workspace();
        let mut rows = Vec::new();
        let mut spent = 0;
        let mut next = 0;
        loop {
            let from_targets = match (targets.get(next), promoted.last()) {
                (None, None) => break,
                (Some((t, _)), Some((p, _))) => t.cmp_in(p, order) == Ordering::Less,
                (target, _) => target.is_some(),
            };
            if from_targets {
                let (t, o) = (&targets[next].0, &outcomes[next]);
                let lead = o
                    .row
                    .first()
                    .map(|e| e.0)
                    .or(o.lane.as_ref().map(LaneRow::lead));
                if let (Kind::Element, Some(lead)) = (o.kind, lead) {
                    target_at[lead as usize] = next as u32;
                    if let Some((s, r)) = self.promotion(block, t, lead, &taken) {
                        taken.insert(s);
                        let at = promoted
                            .partition_point(|(p, _)| p.cmp_in(&s, order) == Ordering::Greater);
                        promoted.insert(at, (s, r));
                    }
                }
                next += 1;
                continue;
            }
            let (sig, r) = promoted.pop().expect("matched above");
            let entries = block.reducer_entries(r as usize);
            let (row, products) = workspace.reduce_pivots(&entries, |c| {
                block.admissible_pivot(c, &sig).or_else(|| {
                    let o = outcomes.get(target_at[c] as usize)?;
                    Some(match &o.lane {
                        Some(row) => PivotRow::Lane(row),
                        None => PivotRow::Field(o.row.as_slice()),
                    })
                })
            });
            spent += products;
            let kind = block.classify(&sig, &row);
            if kind == Kind::Element {
                return (None, spent);
            }
            rows.push(PromotedRow {
                before: next,
                sig,
                kind,
                row,
                products,
            });
        }
        (Some(rows), spent)
    }

    /// #1309: count a nonzero row of the serial pass, and return it as a zero row if it is the
    /// one [`super::SignatureResearch::false_zero`] names.
    #[cfg(any(test, feature = "research-sigf4"))]
    fn inject_false_zero(&mut self, t: &Signature<N>, kind: Kind) -> Kind {
        let k = self.stats.nonzero_rows;
        self.stats.nonzero_rows += 1;
        if self.options.research.false_zero != Some(k) {
            return kind;
        }
        self.stats.false_zero = Some(super::FalseZero {
            degree: t.degree(),
            index: t.index,
            input_row: *t == Signature::new(self.inputs[t.index as usize][0].0, t.index),
            element: kind == Kind::Element,
            batch: self.stats.batches,
        });
        Kind::Zero
    }

    /// Design 1's per-target accounting: a zero row records its syzygy signature (RFC T6), a
    /// singular row is discarded (EF Lemma 5.1), an element joins the batch's results.
    fn settle(
        &mut self,
        t: Signature<N>,
        kind: Kind,
        row: &[(u32, F)],
        products: u64,
        columns: &[Monomial<N>],
    ) {
        self.stats.coefficient_products += products;
        match kind {
            Kind::Zero => {
                self.stats.reductions_to_zero += 1;
                self.stats.zero_rows += 1;
                self.stats.rows_adding_no_rank += 1;
                self.stats.products_on_zero_rows += products;
                #[cfg(feature = "research-sigf4-usage")]
                self.usage
                    .ops
                    .push(super::usage::StoreOp::Insert(t, SyzygySource::ZeroRow));
                self.syzygies.insert_counted(
                    t,
                    SyzygySource::ZeroRow,
                    &mut self.stats.pair_work.zero_row,
                );
            }
            Kind::Singular => {
                self.stats.singular_rows += 1;
                self.stats.rows_adding_no_rank += 1;
                self.stats.products_on_singular_rows += products;
            }
            Kind::Element => {
                #[cfg(feature = "research-sigf4-split")]
                self.stats.split.element_products.push(products);
            }
        }
        #[cfg(test)]
        {
            let terms: Vec<String> = row
                .iter()
                .map(|(c, v)| format!("{v}*{:?}", columns[*c as usize]))
                .collect();
            if self.stats.batch_trace.len() < self.stats.batches {
                self.stats.batch_trace.push(Vec::new());
            }
            self.stats
                .batch_trace
                .last_mut()
                .expect("pushed above")
                .push(format!("{t:?} {kind:?} [{}]", terms.join(", ")));
        }
        #[cfg(not(test))]
        let _ = (row, columns);
    }

    /// Adds `(sig, terms)` to the basis, recording Koszul syzygies and the new pairs.
    fn insert(&mut self, sig: Signature<N>, terms: Terms<N, F>) -> Result<(), SigF4Error> {
        let lead = terms.view().mono(&self.table, 0);
        let lead_mask = mask(&lead);
        #[cfg(feature = "research-stage-census")]
        let census_clock = Instant::now();
        self.rank(&sig, &lead);
        #[cfg(feature = "research-stage-census")]
        let census_clock = {
            if let Some(log) = self.stage_round.as_mut() {
                log.rank += census_clock.elapsed();
            }
            Instant::now()
        };
        #[cfg(any(test, feature = "research-sigf4"))]
        let covered = if self.options.research.reference_pairs {
            self.pairs_reference(sig, lead, lead_mask)
        } else {
            self.pairs(sig, lead, lead_mask)
        };
        #[cfg(not(any(test, feature = "research-sigf4")))]
        let covered = self.pairs(sig, lead, lead_mask);
        #[cfg(feature = "research-stage-census")]
        if let Some(log) = self.stage_round.as_mut() {
            log.pair_loop += census_clock.elapsed();
        }
        self.new_leads += usize::from(!covered);
        self.enroll(sig, lead, lead_mask, terms)
    }

    /// Adds a ranked element to the basis and its indexes, without its pairs.
    fn enroll(
        &mut self,
        sig: Signature<N>,
        lead: Monomial<N>,
        lead_mask: u64,
        terms: Terms<N, F>,
    ) -> Result<(), SigF4Error> {
        let id = self.basis.len() as u32;
        self.by_index[sig.index as usize].push((mask(&sig.mono), id));
        self.lead_masks.push(lead_mask);
        if self.options.lead_index {
            let ranks = &self.ratio_rank;
            self.lead_index
                .insert(&lead, id, |a, b| ranks[a as usize].cmp(&ranks[b as usize]));
        }
        // Id-backed terms read their hashes from the table.
        let terms = match terms {
            Terms::Full { terms, .. } => {
                let hashing = Instant::now();
                let hashes = terms.iter().map(|(m, _)| hash(m)).collect();
                self.stats.element_hashing += hashing.elapsed();
                Terms::Full { terms, hashes }
            }
            ids => ids,
        };
        self.basis.push(Element { sig, lead, terms });
        self.stats.elements_added += 1;
        if let Some(limit) = self.options.max_basis_elements {
            if self.basis.len() > limit {
                return Err(SigF4Error::Budget(F4Error::TooManyBasisElements {
                    elements: self.basis.len(),
                    limit,
                }));
            }
        }
        Ok(())
    }

    /// Creates the new element's pairs with every older element, recording Koszul syzygies, and
    /// returns whether an older lead divides its lead. Exact against `pairs_reference`: the same
    /// pairs are queued, rejected by the same criteria with the same attribution, and the syzygy
    /// store ends each call identical.
    ///
    /// - The ratio ranks decide which half is larger, so only that half's signature `T` and its
    ///   Koszul signature `K` are built. `K = gcd(leads)·T` and both compare the same two ratios,
    ///   so the rank comparison is the comparison of both pairs of candidates.
    /// - The syzygy criterion runs on `T` before `K` is inserted, and a covered `T` skips the
    ///   insert: whatever covers `T` covers `K`, so the insert is a no-op (Roune–Stillman 2012
    ///   §3.3). The order does not change the query's answer: past the product criterion `gcd ≠
    ///   1`, so `K` does not divide `T`, and the entries a kept `K` drops are its multiples, which
    ///   do not divide `T` either. The order of the remaining entries is kept.
    fn pairs(&mut self, sig: Signature<N>, lead: Monomial<N>, lead_mask: u64) -> bool {
        let id = self.basis.len() as u32;
        let rank = self.ratio_rank[id as usize];
        let mut covered = false;
        for g in 0..self.basis.len() {
            self.stats.pair_work.visited += 1;
            let other = &self.basis[g];
            let (g_sig, g_lead) = (other.sig, other.lead);
            covered =
                covered || (!rejects(self.lead_masks[g], lead_mask) && divides(&g_lead, &lead));
            let (element, partner, winner, w_lead, o_lead) = match rank.cmp(&self.ratio_rank[g]) {
                Ordering::Equal => {
                    self.stats.pairs_singular += 1;
                    continue;
                }
                Ordering::Greater => (id, g as u32, sig, lead, g_lead),
                Ordering::Less => (g as u32, id, g_sig, g_lead, lead),
            };
            self.stats.pairs_created += 1;
            let koszul = Signature::new(winner.mono * o_lead, winner.index);
            if gcd_is_one(&lead, &g_lead) {
                self.stats.rejected_product += 1;
                self.insert_koszul(koszul);
                continue;
            }
            let t = Signature::new(
                winner.mono * quotient_by_gcd(&o_lead, &w_lead),
                winner.index,
            );
            if self.reject_by_syzygy(&t, true) {
                self.stats.pair_work.koszul_skipped += 1;
                continue;
            }
            self.insert_koszul(koszul);
            self.stats.pair_work.pushed += 1;
            self.push(Pending {
                sig: t,
                source: Source::Pair {
                    element,
                    other: partner,
                },
            });
        }
        covered
    }

    fn insert_koszul(&mut self, k: Signature<N>) {
        #[cfg(feature = "research-stage-census")]
        if let Some(log) = self.stage_round.as_mut() {
            log.ops.push(super::stage_census::Op::Insert(k));
        }
        #[cfg(feature = "research-sigf4-usage")]
        self.usage
            .ops
            .push(super::usage::StoreOp::Insert(k, SyzygySource::Koszul));
        self.syzygies
            .insert_counted(k, SyzygySource::Koszul, &mut self.stats.pair_work.koszul);
    }

    /// The pair loop as it stood before #1185, kept as the oracle `pairs` is tested against: both
    /// Koszul signatures and both halves computed per pair, the Koszul insert before the query.
    #[cfg(any(test, feature = "research-sigf4"))]
    fn pairs_reference(&mut self, sig: Signature<N>, lead: Monomial<N>, lead_mask: u64) -> bool {
        let id = self.basis.len() as u32;
        let order = self.order;
        let mut covered = false;
        for g in 0..self.basis.len() {
            let (g_sig, g_lead) = (self.basis[g].sig, self.basis[g].lead);
            covered =
                covered || (!rejects(self.lead_masks[g], lead_mask) && divides(&g_lead, &lead));
            self.stats.pair_work.visited += 1;
            let k_new = sig.times(&g_lead);
            let k_old = g_sig.times(&lead);
            let koszul = &mut self.stats.pair_work.koszul;
            match k_new.cmp_in(&k_old, order) {
                Ordering::Greater => {
                    self.syzygies
                        .insert_counted(k_new, SyzygySource::Koszul, koszul)
                }
                Ordering::Less => self
                    .syzygies
                    .insert_counted(k_old, SyzygySource::Koszul, koszul),
                Ordering::Equal => false,
            };
            // #1638: the reference loop's inserts are store calls of the round too.
            #[cfg(feature = "research-stage-census")]
            if let Some(log) = self.stage_round.as_mut() {
                match k_new.cmp_in(&k_old, order) {
                    Ordering::Greater => log.ops.push(super::stage_census::Op::Insert(k_new)),
                    Ordering::Less => log.ops.push(super::stage_census::Op::Insert(k_old)),
                    Ordering::Equal => {}
                }
            }
            #[cfg(feature = "research-sigf4-usage")]
            if k_new != k_old {
                let k = if k_new.cmp_in(&k_old, order) == Ordering::Greater {
                    k_new
                } else {
                    k_old
                };
                self.usage
                    .ops
                    .push(super::usage::StoreOp::Insert(k, SyzygySource::Koszul));
            }

            let lcm = Monomial::lcm(&lead, &g_lead);
            let u = lcm.checked_div(&lead).expect("lcm");
            let v = lcm.checked_div(&g_lead).expect("lcm");
            let (su, sv) = (sig.times(&u), g_sig.times(&v));
            let source = match su.cmp_in(&sv, order) {
                Ordering::Equal => {
                    self.stats.pairs_singular += 1;
                    continue;
                }
                Ordering::Greater => (su, id, g as u32),
                Ordering::Less => (sv, g as u32, id),
            };
            self.stats.pairs_created += 1;
            if gcd_is_one(&lead, &g_lead) {
                self.stats.rejected_product += 1;
                continue;
            }
            let (t, element, other) = source;
            if self.reject_by_syzygy(&t, true) {
                continue;
            }
            self.stats.pair_work.pushed += 1;
            self.push(Pending {
                sig: t,
                source: Source::Pair { element, other },
            });
        }
        covered
    }

    /// RFC §4's invariants for a new element, checked against the basis before its batch (Lairez
    /// reduces by this batch's results unmultiplied only): its lead is at most its shifted
    /// signature monomial (Schreyer), and no element top-reduces it with a smaller or equal
    /// signature.
    fn check_new_element(&self, sig: &Signature<N>, lead: &Monomial<N>) {
        assert_ne!(
            self.order.cmp(lead, &sig.mono),
            Ordering::Greater,
            "a lead above its shifted signature means a reduction raised the signature"
        );
        // #1194: `⊴_add` keeps singular elements (see `classify`).
        #[cfg(feature = "research-sigf4-variants")]
        let singular_allowed = super::variants::newest_rewrites();
        #[cfg(not(feature = "research-sigf4-variants"))]
        let singular_allowed = false;
        for e in &self.basis {
            if let Some(mult) = lead.checked_div(&e.lead) {
                let cmp = e.sig.times(&mult).cmp_in(sig, self.order);
                assert!(
                    cmp == Ordering::Greater || (singular_allowed && cmp == Ordering::Equal),
                    "a new element must be regular top-irreducible and not singular"
                );
            }
        }
    }
}

/// A `Vec`'s heap bytes and its header (#1542's count).
#[cfg(any(test, feature = "research-sigf4"))]
fn vec_bytes<T>(v: &[T]) -> usize {
    std::mem::size_of_val(v) + size_of::<Vec<T>>()
}

/// What a batch's live budget is charged before any target is finished (#1271): its `entries`
/// sparse-row entries, targets and reducers, the two pivot maps and one workspace, which is what
/// one worker's serial cascade holds. It is the same at every worker count and on either cascade.
/// A schedule's own scratch (further workspaces, phase A's pre-reduced rows, the claim slots) is
/// not charged, so the budget bounds the batch's rows and not the process's memory.
///
/// #1384: rows are charged in field form and the workspace at [`ReducerBlock::charged_cell`],
/// whether or not the batch reduces in a lane. Over a 31-bit or 64-bit prime the lane's reuse
/// rule is per worker, so a charge that followed the form would follow the team.
fn batch_fixed_bytes<const N: usize, F: FiniteField>(
    block: &ReducerBlock<'_, N, F>,
    entries: usize,
) -> usize {
    entries * size_of::<(u32, F)>()
        + 2 * block.ncols * size_of::<u32>()
        + Workspace::<F>::bytes_with_cells(block.ncols, block.charged_cell)
}

/// A promoted row (#961) reduced beside a finished parallel cascade (#1649).
struct PromotedRow<const N: usize, F> {
    /// The target it is settled before, in signature order; the target count when after all.
    before: usize,
    sig: Signature<N>,
    kind: Kind,
    row: Vec<(u32, F)>,
    products: u64,
}

/// The serial cascade's live-byte account, in the parallel cascade's units (#962): crossing the
/// limit is [`F4Error::TooManyLiveBytes`], which the dispatch falls back from.
struct LiveBudget {
    live: usize,
    peak: usize,
    limit: Option<usize>,
    /// #1759: past the limit this resident watch decides the stop, not the limit.
    watch: Option<Arc<ResidentWatch>>,
}

impl LiveBudget {
    fn new(limit: Option<usize>, watch: Option<Arc<ResidentWatch>>) -> Self {
        Self {
            live: 0,
            peak: 0,
            limit,
            watch,
        }
    }

    fn charge(&mut self, bytes: usize) -> Result<(), SigF4Error> {
        self.live = self.live.saturating_add(bytes);
        self.peak = self.peak.max(self.live);
        match (self.limit, &self.watch) {
            (Some(limit), None) if self.live > limit => {
                Err(SigF4Error::Budget(F4Error::TooManyLiveBytes {
                    bytes: self.live,
                    limit,
                }))
            }
            (Some(limit), Some(watch)) if self.live > limit => match watch.over() {
                Some(over) => Err(SigF4Error::Budget(over.into())),
                None => Ok(()),
            },
            _ => Ok(()),
        }
    }
}

/// A row source's terms, from the engine's fields so the table can be borrowed beside them.
fn source_view<'a, const N: usize, F: FiniteField>(
    inputs: &'a [Vec<(Monomial<N>, F)>],
    input_hashes: &'a [Vec<u64>],
    basis: &'a [Element<N, F>],
    source: RowSource,
) -> View<'a, N, F> {
    match source {
        RowSource::Input(i) => View::Full(&inputs[i], &input_hashes[i]),
        RowSource::Element(id) => basis[id as usize].terms.view(),
    }
}

/// The batch's new elements' terms from their column entries: monomials, hashed on insertion, or
/// under id-backed terms each column's run-wide table id (`ids`, by column).
fn finish_batch<const N: usize, F: FiniteField>(
    results: Vec<(Signature<N>, Vec<(u32, F)>)>,
    columns: &[Monomial<N>],
    ids: Option<&[u32]>,
) -> Vec<(Signature<N>, Terms<N, F>)> {
    results
        .into_iter()
        .map(|(sig, entries)| {
            let terms = match ids {
                None => Terms::Full {
                    terms: entries
                        .into_iter()
                        .map(|(c, v)| (columns[c as usize], v))
                        .collect(),
                    hashes: Vec::new(),
                },
                Some(ids) => Terms::Ids {
                    ids: entries.iter().map(|&(c, _)| ids[c as usize]).collect(),
                    coeffs: entries.iter().map(|&(_, v)| v).collect(),
                },
            };
            (sig, terms)
        })
        .collect()
}

/// #1415: a reducer multiple as its columns, lead first, beside its basis element's own
/// coefficients: the multiple of a monic element by a monomial has the element's coefficients in
/// the element's term order.
pub(super) struct SharedRow<F> {
    columns: RowColumns,
    coefficients: Arc<[F]>,
}

/// A shared reducer row's columns: the symbolic step's handles, or under
/// [`super::SignatureTuning::narrow_columns`] the same in two bytes each (#1542).
pub(super) enum RowColumns {
    Wide(Vec<u32>),
    Narrow(Vec<u16>),
}

impl RowColumns {
    /// `columns`, narrowed when `narrow`; every column must then be below 2^16.
    fn new(columns: Vec<u32>, narrow: bool) -> Self {
        if narrow {
            RowColumns::Narrow(columns.iter().map(|&c| c as u16).collect())
        } else {
            RowColumns::Wide(columns)
        }
    }

    fn len(&self) -> usize {
        match self {
            RowColumns::Wide(c) => c.len(),
            RowColumns::Narrow(c) => c.len(),
        }
    }

    fn lead(&self) -> u32 {
        match self {
            RowColumns::Wide(c) => c[0],
            RowColumns::Narrow(c) => u32::from(c[0]),
        }
    }

    /// The columns as handles, taking them when they are already.
    fn into_wide(self) -> Vec<u32> {
        match self {
            RowColumns::Wide(c) => c,
            RowColumns::Narrow(c) => c.into_iter().map(u32::from).collect(),
        }
    }

    /// Heap bytes holding the columns.
    #[cfg(any(test, feature = "research-sigf4"))]
    fn bytes(&self) -> usize {
        match self {
            RowColumns::Wide(c) => std::mem::size_of_val(c.as_slice()),
            RowColumns::Narrow(c) => std::mem::size_of_val(c.as_slice()),
        }
    }
}

/// Whether a batch of `ncols` columns holds its shared reducer rows' columns in two bytes.
fn narrows(options: &SigF4Options, ncols: usize) -> bool {
    options.narrow_columns && ncols <= 1 << 16
}

/// The batch's reducer multiples, one per lead column, with their signatures.
pub(super) struct ReducerBlock<'a, const N: usize, F> {
    pub(super) order: MonomialOrder,
    pub(super) rows: &'a [Vec<(u32, F)>],
    /// #1415: the same rows sharing their elements' coefficients, when the batch reduces in the
    /// field under [`super::SignatureTuning::shared_coefficients`]; `rows` is then empty.
    pub(super) shared: &'a [SharedRow<F>],
    pub(super) sigs: &'a [Signature<N>],
    pub(super) at: &'a [u32],
    pub(super) ncols: usize,
    /// #1407: whether a field workspace scans its columns; see [`LaneReuse::scans`].
    pub(super) scan: bool,
    /// #945: the field's lane and `rows` in lane form, when the batch reduces in `u32` lanes.
    pub(super) lane: Option<(Lane<F>, &'a [LaneRow<F>])>,
    /// Whether `rows` and each element's field row are kept beside their lane forms. Without
    /// lanes, always; with them, only for a research census, so each pivot is held once.
    pub(super) field_copies: bool,
    /// #1384: the cell width the live budget charges a workspace: that of the lane the run's
    /// options and field allow a batch of this size, whether or not this batch takes it.
    pub(super) charged_cell: usize,
}

impl<const N: usize, F> ReducerBlock<'_, N, F> {
    /// How target `t` ended with `row`: zero, singular (its lead's reducer has signature exactly
    /// `t`, EF Lemma 5.1) or a new element.
    pub(super) fn classify(&self, t: &Signature<N>, row: &[(u32, F)]) -> Kind {
        let Some(&(lead, _)) = row.first() else {
            return Kind::Zero;
        };
        let r = self.at[lead as usize];
        // #1194: under `⊴_add` a singular element still joins the basis, as RB adds every
        // non-syzygy (EF Algorithm 2, line 13): it is the newest rewriter of its signature's
        // multiples, which discarding it would hand to an older element.
        #[cfg(feature = "research-sigf4-variants")]
        if super::variants::newest_rewrites() {
            return Kind::Element;
        }
        if r != NONE && self.sigs[r as usize] == *t {
            Kind::Singular
        } else {
            Kind::Element
        }
    }

    /// The reducer at column `c` if its signature is strictly below `t`, as a field row.
    #[cfg(test)]
    pub(super) fn admissible(&self, c: usize, t: &Signature<N>) -> Option<&[(u32, F)]> {
        self.admits(c, t)
            .then(|| self.rows[self.at[c] as usize].as_slice())
    }

    /// Whether the reducer at column `c` has a signature strictly below `t`.
    pub(super) fn admits(&self, c: usize, t: &Signature<N>) -> bool {
        let r = self.at[c];
        r != NONE && self.sigs[r as usize].cmp_in(t, self.order) == Ordering::Less
    }

    /// [`Self::admissible`], in the representation the batch reduces in.
    pub(super) fn admissible_pivot(&self, c: usize, t: &Signature<N>) -> Option<PivotRow<'_, F>> {
        if !self.admits(c, t) {
            return None;
        }
        let r = self.at[c] as usize;
        Some(match (&self.lane, self.shared.get(r)) {
            (Some((_, rows)), _) => PivotRow::Lane(&rows[r]),
            (None, Some(row)) => match &row.columns {
                RowColumns::Wide(columns) => PivotRow::Shared(columns, &row.coefficients),
                RowColumns::Narrow(columns) => PivotRow::Narrow(columns, &row.coefficients),
            },
            (None, None) => PivotRow::Field(self.rows[r].as_slice()),
        })
    }

    /// A target's field row for settlement: `row` itself, or its lane form converted back when
    /// only that was kept.
    pub(super) fn field_row(
        &self,
        row: Vec<(u32, F)>,
        lane_row: Option<LaneRow<F>>,
    ) -> Vec<(u32, F)>
    where
        F: FiniteField,
    {
        match (&self.lane, lane_row) {
            (Some((lane, _)), Some(lane_row)) if row.is_empty() => {
                #[cfg(feature = "research-lane-census")]
                let census_start = super::lane_census::ticks();
                let row = lane_row.to_field(lane);
                #[cfg(feature = "research-lane-census")]
                super::lane_census::back(census_start, row.len());
                row
            }
            _ => row,
        }
    }

    /// Reducer `k`'s row in field form, from its lane form when no field copy was kept.
    pub(super) fn reducer_entries(&self, k: usize) -> Vec<(u32, F)>
    where
        F: FiniteField,
    {
        match &self.lane {
            Some((lane, rows)) if !self.field_copies => {
                #[cfg(feature = "research-lane-census")]
                let census_start = super::lane_census::ticks();
                let row = rows[k].to_field(lane);
                #[cfg(feature = "research-lane-census")]
                super::lane_census::back(census_start, row.len());
                row
            }
            _ => match self.shared.get(k) {
                Some(row) => match &row.columns {
                    RowColumns::Wide(columns) => columns
                        .iter()
                        .copied()
                        .zip(row.coefficients.iter().copied())
                        .collect(),
                    RowColumns::Narrow(columns) => columns
                        .iter()
                        .map(|&c| u32::from(c))
                        .zip(row.coefficients.iter().copied())
                        .collect(),
                },
                None => self.rows[k].clone(),
            },
        }
    }

    /// A workspace in the batch's representation.
    pub(super) fn workspace(&self) -> Workspace<F>
    where
        F: FiniteField,
    {
        match &self.lane {
            Some((lane, _)) => Workspace::with_lane(self.ncols, Some(*lane)),
            None if self.scan => Workspace::scanning(self.ncols),
            None => Workspace::new(self.ncols),
        }
    }

    /// What [`Self::workspace`] holds: a lane's cells where they are wider than `F` (#1183's are
    /// `u64`). Scratch only; the live budget charges [`Self::charged_cell`] instead (#1384).
    pub(super) fn workspace_bytes(&self) -> usize {
        let cell = self.lane.as_ref().map_or(0, |(lane, _)| lane.cell_bytes());
        Workspace::<F>::bytes_with_cells(self.ncols, cell)
    }

    /// A monic `row` in lane form, when the batch reduces in lanes.
    pub(super) fn lane_row(&self, row: &[(u32, F)]) -> Option<LaneRow<F>>
    where
        F: FiniteField,
    {
        #[cfg(feature = "research-lane-census")]
        let census_start = super::lane_census::ticks();
        let lane_row = self
            .lane
            .as_ref()
            .map(|(lane, _)| LaneRow::from_monic(lane, lane.kernel(), row));
        #[cfg(feature = "research-lane-census")]
        if lane_row.is_some() {
            super::lane_census::element_in(census_start, row.len());
        }
        lane_row
    }
}

/// The serial cascade's pivots as the zero test reads them (#1496).
#[allow(clippy::type_complexity)]
struct SketchRows<'a, const N: usize, F> {
    block: &'a ReducerBlock<'a, N, F>,
    finals: &'a [(Signature<N>, Kind, Vec<(u32, F)>, u64)],
    lanes: &'a [Option<LaneRow<F>>],
}

impl<const N: usize, F> PivotRows<F> for SketchRows<'_, N, F> {
    fn reducer(&self, r: usize) -> RowRef<'_, F> {
        match (&self.block.lane, self.block.shared.get(r)) {
            (Some((_, rows)), _) => RowRef::Lane(&rows[r]),
            (None, Some(row)) => match &row.columns {
                RowColumns::Wide(columns) => RowRef::Shared(columns, &row.coefficients),
                RowColumns::Narrow(columns) => RowRef::Narrow(columns, &row.coefficients),
            },
            (None, None) => RowRef::Field(&self.block.rows[r]),
        }
    }

    fn element(&self, k: usize) -> RowRef<'_, F> {
        match &self.lanes[k] {
            Some(row) => RowRef::Lane(row),
            None => RowRef::Field(&self.finals[k].2),
        }
    }
}

/// A pivot in whichever representation its batch reduces in.
pub(super) enum PivotRow<'p, F> {
    Field(&'p [(u32, F)]),
    /// #1415: a field row as its columns and its coefficients apart, both lead first.
    Shared(&'p [u32], &'p [F]),
    /// #1542: the same with two-byte columns.
    Narrow(&'p [u16], &'p [F]),
    Lane(&'p LaneRow<F>),
}

impl<F> PivotRow<'_, F> {
    /// Products one application costs: the entries right of the lead.
    pub(super) fn products(&self) -> u64 {
        match self {
            PivotRow::Field(row) => row.len() as u64 - 1,
            PivotRow::Shared(columns, _) => columns.len() as u64 - 1,
            PivotRow::Narrow(columns, _) => columns.len() as u64 - 1,
            PivotRow::Lane(row) => row.nonzeros(),
        }
    }
}

/// A dense accumulator with a bitset of possibly-nonzero columns, reused across rows.
pub(super) struct Workspace<F> {
    acc: Vec<F>,
    touched: Vec<u64>,
    /// #1407: find nonzero columns by scanning `acc`; `touched` is then empty.
    scan: bool,
    /// #945: when present, every row is reduced here and `acc` is empty.
    lane: Option<LaneWorkspace<F>>,
}

impl<F> Workspace<F> {
    /// What one workspace over `ncols` columns holds, as the live budget charges it.
    /// Each column takes at least `cell` bytes: a lane's cells may be wider than `F`.
    pub(super) fn bytes_with_cells(ncols: usize, cell: usize) -> usize {
        ncols * size_of::<F>().max(cell) + ncols.div_ceil(64) * size_of::<u64>()
    }
}

impl<F: FiniteField> Workspace<F> {
    pub(super) fn new(ncols: usize) -> Self {
        Self::with_lane(ncols, None)
    }

    /// A workspace that reduces in `lane` when one is given.
    pub(super) fn with_lane(ncols: usize, lane: Option<Lane<F>>) -> Self {
        match lane {
            Some(lane) => Self {
                acc: Vec::new(),
                touched: Vec::new(),
                scan: false,
                lane: Some(LaneWorkspace::new(lane, ncols)),
            },
            None => Self {
                acc: vec![F::zero(); ncols],
                touched: vec![0; ncols.div_ceil(64)],
                scan: false,
                lane: None,
            },
        }
    }

    /// #1407: a field workspace that keeps no touched words and scans its cells instead, from a
    /// row's first column to the furthest column any applied pivot reached. Same rows as
    /// [`Self::new`]; cheaper per product, dearer per column.
    pub(super) fn scanning(ncols: usize) -> Self {
        Self {
            acc: vec![F::zero(); ncols],
            touched: Vec::new(),
            scan: true,
            lane: None,
        }
    }

    /// [`Self::reduce`] against pivots in the workspace's own representation.
    ///
    /// # Panics
    /// If a pivot's representation is not the workspace's.
    pub(super) fn reduce_pivots<'p>(
        &mut self,
        entries: &[(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
    ) -> Reduced<F>
    where
        F: 'p,
    {
        if let Some(lane) = &mut self.lane {
            return lane.reduce(entries, |c| {
                pivot(c).map(|p| match p {
                    PivotRow::Lane(row) => row,
                    PivotRow::Field(_) | PivotRow::Shared(..) | PivotRow::Narrow(..) => {
                        unreachable!("a field pivot in a lane workspace")
                    }
                })
            });
        }
        self.reduce_field(entries, pivot)
    }

    /// Reduces `entries` column by column with whatever `pivot` offers (monic rows, lead first);
    /// returns the remaining entries in column order and the multiply-accumulates spent. Pivot
    /// tails only reach columns to the right, so a column is final once passed.
    #[inline]
    pub(super) fn reduce<'p>(
        &mut self,
        entries: &[(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<&'p [(u32, F)]>,
    ) -> Reduced<F>
    where
        F: 'p,
    {
        self.reduce_field(entries, |c| pivot(c).map(PivotRow::Field))
    }

    /// [`Self::reduce`] against field pivots in either form (#1415): `(column, coefficient)`
    /// entries, or columns and coefficients apart.
    ///
    /// # Panics
    /// On a lane workspace or a lane pivot.
    fn reduce_field<'p>(
        &mut self,
        entries: &[(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
    ) -> Reduced<F>
    where
        F: 'p,
    {
        assert!(
            self.lane.is_none(),
            "a lane workspace reduces through reduce_pivots"
        );
        let Some(&(first, _)) = entries.first() else {
            return (Vec::new(), 0);
        };
        if self.scan {
            return self.reduce_scanning(entries, pivot);
        }
        for &(c, v) in entries {
            let c = c as usize;
            self.acc[c] = v;
            self.touched[c >> 6] |= 1 << (c & 63);
        }
        let words = self.touched.len();
        let mut products = 0u64;
        let mut out = Vec::new();
        let mut w = first as usize >> 6;
        // #1033's density trace: exact nonzeros at or right of the current column.
        #[cfg(feature = "research-work")]
        let (ncols, mut nonzeros, mut applied) = (self.acc.len(), entries.len(), 0usize);
        #[cfg(feature = "research-work")]
        crate::linalg::work::density_intake(nonzeros, first as usize, ncols);
        while w < words {
            let bits = self.touched[w];
            if bits == 0 {
                w += 1;
                continue;
            }
            let c = (w << 6) | bits.trailing_zeros() as usize;
            self.touched[w] &= bits - 1;
            let coefficient = std::mem::replace(&mut self.acc[c], F::zero());
            if coefficient.is_zero() {
                continue;
            }
            match pivot(c) {
                Some(row) => {
                    #[cfg(feature = "research-work")]
                    {
                        crate::linalg::work::density_application(
                            nonzeros,
                            c,
                            ncols,
                            applied,
                            row.products() as usize,
                        );
                        applied += 1;
                        nonzeros -= 1;
                    }
                    let factor = coefficient.prepare_factor();
                    // The density trace counts cells as they change, so it keeps the plain loop.
                    #[cfg(feature = "research-work")]
                    macro_rules! subtract {
                        ($column:expr, $value:expr) => {{
                            let cc = $column as usize;
                            let before = self.acc[cc].is_zero();
                            self.acc[cc] -= $value.mul_prepared(&factor);
                            nonzeros += usize::from(before);
                            nonzeros -= usize::from(self.acc[cc].is_zero());
                            self.touched[cc >> 6] |= 1 << (cc & 63);
                        }};
                    }
                    match row {
                        #[cfg(not(feature = "research-work"))]
                        PivotRow::Field(row) => {
                            let touched = &mut self.touched;
                            subtract_field(&mut self.acc, row, &factor, |cc| {
                                touched[cc >> 6] |= 1 << (cc & 63)
                            });
                        }
                        #[cfg(feature = "research-work")]
                        PivotRow::Field(row) => {
                            for (cc, v) in &row[1..] {
                                subtract!(*cc, v);
                            }
                        }
                        #[cfg(not(feature = "research-work"))]
                        PivotRow::Shared(columns, values) => {
                            let touched = &mut self.touched;
                            subtract_shared(&mut self.acc, columns, values, &factor, |cc| {
                                touched[cc >> 6] |= 1 << (cc & 63)
                            });
                        }
                        #[cfg(feature = "research-work")]
                        PivotRow::Shared(columns, values) => {
                            for (cc, v) in columns[1..].iter().zip(&values[1..]) {
                                subtract!(*cc, v);
                            }
                        }
                        #[cfg(not(feature = "research-work"))]
                        PivotRow::Narrow(columns, values) => {
                            let touched = &mut self.touched;
                            subtract_shared(&mut self.acc, columns, values, &factor, |cc| {
                                touched[cc >> 6] |= 1 << (cc & 63)
                            });
                        }
                        #[cfg(feature = "research-work")]
                        PivotRow::Narrow(columns, values) => {
                            for (cc, v) in columns[1..].iter().zip(&values[1..]) {
                                subtract!(*cc, v);
                            }
                        }
                        PivotRow::Lane(_) => unreachable!("a lane pivot in a field workspace"),
                    }
                    products += row.products();
                }
                None => {
                    #[cfg(feature = "research-work")]
                    {
                        nonzeros -= 1;
                    }
                    out.push((c as u32, coefficient))
                }
            }
        }
        #[cfg(feature = "research-work")]
        {
            debug_assert_eq!(nonzeros, 0);
            crate::linalg::work::density_end(
                out.len(),
                out.first().map_or(0, |e| e.0 as usize),
                ncols,
            );
        }
        (out, products)
    }
}

/// Starts the enclosing function on a 64-byte line, where the target has the directive.
///
/// A function is aligned to 16 bytes, so a build leaves a kernel at one of four offsets against
/// the lines the processor fetches by, and code anywhere else in the crate decides which. For
/// the same instructions the four differ by 1.5% of the call on Katsura-12 at 2^64 - 59, and the
/// loop these kernels replaced moved by 3% between two commits that did not touch it (#1488).
/// The directive raises the alignment of the function's own section. It sits after the
/// prologue, so what it pads is fixed by the function alone, and a call runs a few no-ops.
macro_rules! start_on_a_64_byte_line {
    () => {
        #[cfg(target_arch = "x86_64")]
        // SAFETY: an alignment directive assembles to no-ops.
        unsafe {
            core::arch::asm!(".p2align 6", options(nomem, nostack, preserves_flags));
        }
    };
}

/// `acc[column] -= coefficient * factor` over a field pivot's entries right of its lead, with
/// `touch` told each column.
///
/// Out of line and two entries to a step, after an odd one out, for the code that compiles to
/// (#1415); the arithmetic is unchanged. With one entry to a step the compiler may advance the
/// row by an index and `inc`, which keeps the carry flag and so waits for the product before
/// it: one product per multiply latency, 1.2 to 1.33 times the call on Katsura-12 at 2^64 - 59.
/// Inlined into the reduction loop, which loop gets that changes with the code around it. A step
/// of two advances by `add`, which waits for nothing.
#[inline(never)]
fn subtract_field<F: FiniteField>(
    acc: &mut [F],
    row: &[(u32, F)],
    factor: &PreparedFactor<F>,
    mut touch: impl FnMut(usize),
) {
    start_on_a_64_byte_line!();
    let row = &row[1..];
    let mut subtract = |cc: u32, v: &F| {
        let cc = cc as usize;
        acc[cc] -= v.mul_prepared(factor);
        touch(cc);
    };
    let odd = row.len() % 2;
    if odd == 1 {
        subtract(row[0].0, &row[0].1);
    }
    for pair in row[odd..].as_chunks::<2>().0 {
        subtract(pair[0].0, &pair[0].1);
        subtract(pair[1].0, &pair[1].1);
    }
}

/// [`subtract_field`] for a pivot whose columns and coefficients are apart (#1415). This form
/// is slow inlined whatever its step (1.19 to 1.24 times the call).
#[inline(never)]
fn subtract_shared<F: FiniteField, C: Column>(
    acc: &mut [F],
    columns: &[C],
    values: &[F],
    factor: &PreparedFactor<F>,
    mut touch: impl FnMut(usize),
) {
    debug_assert_eq!(columns.len(), values.len(), "a coefficient per column");
    start_on_a_64_byte_line!();
    prefetch_ahead(columns);
    prefetch_ahead(values);
    let (columns, values) = (&columns[1..], &values[1..]);
    let mut subtract = |cc: C, v: &F| {
        let cc = cc.index();
        acc[cc] -= v.mul_prepared(factor);
        touch(cc);
    };
    let odd = columns.len() % 2;
    if odd == 1 {
        subtract(columns[0], &values[0]);
    }
    let pairs = columns[odd..].as_chunks::<2>().0;
    for (columns, values) in pairs.iter().zip(values[odd..].as_chunks::<2>().0) {
        subtract(columns[0], &values[0]);
        subtract(columns[1], &values[1]);
    }
}

/// A shared pivot's column index: a symbolic handle, or two bytes of one (#1542).
trait Column: Copy {
    fn index(self) -> usize;
}

impl Column for u32 {
    #[inline(always)]
    fn index(self) -> usize {
        self as usize
    }
}

impl Column for u16 {
    #[inline(always)]
    fn index(self) -> usize {
        usize::from(self)
    }
}

/// Asks for the two cache lines after a slice's first, where the target has a prefetch.
///
/// A shared pivot is two arrays, so each application starts two streams the hardware prefetcher
/// has to find, against a field pivot's one (#1415).
#[inline(always)]
fn prefetch_ahead<T>(slice: &[T]) {
    #[cfg(target_arch = "x86_64")]
    {
        use core::arch::x86_64::{_mm_prefetch, _MM_HINT_T0};
        let first = slice.as_ptr().cast::<i8>();
        // SAFETY: a prefetch reads no memory and faults on no address.
        #[allow(unused_unsafe)]
        unsafe {
            _mm_prefetch::<_MM_HINT_T0>(first.wrapping_add(64));
            _mm_prefetch::<_MM_HINT_T0>(first.wrapping_add(128));
        }
    }
    #[cfg(not(target_arch = "x86_64"))]
    let _ = slice;
}

/// How many cells [`Workspace::reduce_scanning`] tests at once while skipping a run of zeros.
const SCAN_STRIDE: usize = 8;

impl<F: FiniteField> Workspace<F> {
    /// [`Self::reduce`] with no touched words (#1407). Pivot tails only reach columns to the
    /// right, so every nonzero cell lies in `column..tail`, and `tail` grows only by the pivots
    /// applied. The inner loop is then the arithmetic alone.
    fn reduce_scanning<'p>(
        &mut self,
        entries: &[(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
    ) -> Reduced<F>
    where
        F: 'p,
    {
        let (mut column, mut tail) = (usize::MAX, 0);
        for &(c, v) in entries {
            let c = c as usize;
            self.acc[c] = v;
            column = column.min(c);
            tail = tail.max(c + 1);
        }
        let (mut out, mut products) = (Vec::new(), 0u64);
        while column < tail {
            // Zeros come in runs; one branch per stride of them, and the fold has no early exit
            // so the test is a vector compare where the field is a machine word.
            while column + SCAN_STRIDE <= tail
                && self.acc[column..column + SCAN_STRIDE]
                    .iter()
                    .fold(true, |zero, cell| zero & cell.is_zero())
            {
                column += SCAN_STRIDE;
            }
            if column >= tail {
                break;
            }
            let c = column;
            column += 1;
            if self.acc[c].is_zero() {
                continue;
            }
            let coefficient = std::mem::replace(&mut self.acc[c], F::zero());
            match pivot(c) {
                Some(row) => {
                    let factor = coefficient.prepare_factor();
                    let last = match row {
                        PivotRow::Field(row) => {
                            subtract_field(&mut self.acc, row, &factor, |_| {});
                            row.last().map(|e| e.0)
                        }
                        PivotRow::Shared(columns, values) => {
                            subtract_shared(&mut self.acc, columns, values, &factor, |_| {});
                            columns.last().copied()
                        }
                        PivotRow::Narrow(columns, values) => {
                            subtract_shared(&mut self.acc, columns, values, &factor, |_| {});
                            columns.last().map(|&c| u32::from(c))
                        }
                        PivotRow::Lane(_) => unreachable!("a lane pivot in a field workspace"),
                    };
                    products += row.products();
                    tail = tail.max(last.map_or(0, |c| c as usize + 1));
                }
                None => out.push((c as u32, coefficient)),
            }
        }
        (out, products)
    }
}

/// #1607: the serial pass's band and the swept rows waiting for their turn in it.
struct SerialBand<F> {
    band: LaneBand<F>,
    /// The swept rows not yet taken, the next first, each with its place in its band.
    rows: VecDeque<(usize, BandRow<F>)>,
    /// Where each finished row of the current band is in the pass's finals.
    finals: [usize; BAND_ROWS],
    /// The current band's products against earlier targets' rows, a row.
    #[cfg(feature = "research-sigf4-split")]
    cascaded: [u64; BAND_ROWS],
}

impl<F> SerialBand<F> {
    fn new(band: LaneBand<F>) -> Self {
        Self {
            band,
            rows: VecDeque::new(),
            finals: [0; BAND_ROWS],
            #[cfg(feature = "research-sigf4-split")]
            cascaded: [0; BAND_ROWS],
        }
    }
}

/// Design 2's parallel pass: every target reduced against the reducer block only.
struct PhaseA<'a, const N: usize, F> {
    block: &'a ReducerBlock<'a, N, F>,
    targets: &'a [(Signature<N>, Vec<(u32, F)>)],
    workers: usize,
    /// #1607: reduce the targets four to a sweep ([`super::SignatureTuning::band`]).
    band: bool,
}

impl<const N: usize, F: FiniteField> PhaseA<'_, N, F> {
    fn reduce_one(&self, workspace: &mut Workspace<F>, k: usize) -> Reduced<F> {
        let (t, entries) = &self.targets[k];
        #[cfg(feature = "research-band-census")]
        super::band_census::row_begin(super::band_census::Phase::Block, true);
        workspace.reduce_pivots(entries, |c| {
            let pivot = self.block.admissible_pivot(c, t);
            #[cfg(feature = "research-band-census")]
            super::band_census::pivot(c, pivot.as_ref(), pivot.is_some(), self.block.at[c] != NONE);
            pivot
        })
    }

    /// #1607: a band over the block's columns, when the pass sweeps.
    fn band(&self) -> Option<LaneBand<F>> {
        let (lane, _) = self.block.lane.as_ref().filter(|_| self.band)?;
        LaneBand::new(*lane, self.block.ncols)
    }

    /// #1607: [`Self::reduce_one`] for the targets from `first`, [`BAND_ROWS`] at most, in one
    /// sweep. No row of the band is a pivot for another here, so none is frozen.
    fn reduce_band(&self, band: &mut LaneBand<F>, first: usize) -> Vec<Reduced<F>> {
        let targets = &self.targets[first..self.targets.len().min(first + BAND_ROWS)];
        let rows: Vec<&[(u32, F)]> = targets.iter().map(|(_, row)| row.as_slice()).collect();
        let (_, reducers) = self.block.lane.as_ref().expect("a band reduces in a lane");
        let done = band.sweep(
            &rows,
            |k, c| {
                self.block
                    .admits(c, &targets[k].0)
                    .then(|| &reducers[self.block.at[c] as usize])
            },
            |_, _| BandLead {
                pivot: false,
                keep: rows.len(),
            },
        );
        done.into_iter()
            .map(|row| (row.out, row.products))
            .collect()
    }

    /// The same pass on one thread, for a field that cannot cross threads.
    fn serial(self) -> Vec<Reduced<F>> {
        if let Some(mut band) = self.band() {
            return (0..self.targets.len())
                .step_by(BAND_ROWS)
                .flat_map(|first| self.reduce_band(&mut band, first))
                .collect();
        }
        let mut workspace = self.block.workspace();
        (0..self.targets.len())
            .map(|k| self.reduce_one(&mut workspace, k))
            .collect()
    }
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for PhaseA<'_, N, F> {
    type Output = Vec<Reduced<F>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        let n = self.targets.len();
        let workers = self.workers.min(n).max(1);
        let next = AtomicUsize::new(0);
        let slots: Vec<Mutex<Option<Reduced<F>>>> = (0..n).map(|_| Mutex::new(None)).collect();
        std::thread::scope(|scope| {
            let mut members = Vec::new();
            for _ in 0..workers {
                members.push(crate::util::team::spawn(scope, || {
                    if let Some(mut band) = self.band() {
                        loop {
                            let first = next.fetch_add(BAND_ROWS, AtomicOrdering::Relaxed);
                            if first >= n {
                                break;
                            }
                            let done = self.reduce_band(&mut band, first);
                            for (k, row) in done.into_iter().enumerate() {
                                *slots[first + k].lock().expect("a slot is never poisoned") =
                                    Some(row);
                            }
                        }
                        return;
                    }
                    let mut workspace = self.block.workspace();
                    loop {
                        let k = next.fetch_add(1, AtomicOrdering::Relaxed);
                        if k >= n {
                            break;
                        }
                        let done = self.reduce_one(&mut workspace, k);
                        *slots[k].lock().expect("a slot is never poisoned") = Some(done);
                    }
                }));
            }
            crate::util::team::join_all(members);
        });
        slots
            .into_iter()
            .map(|slot| {
                slot.into_inner()
                    .expect("a slot is never poisoned")
                    .expect("every target was reduced")
            })
            .collect()
    }
}

#[cfg(test)]
mod lane_rule_tests {
    use super::LaneReuse;

    /// #1273: a batch is admitted when the earlier batch's products per entry and per target,
    /// times its own targets, reach the threshold; never from an empty batch; always at zero.
    #[test]
    fn test_lane_reuse_admits_by_predicted_products_per_entry() {
        let earlier = LaneReuse {
            products: 1_000,
            targets: 10,
            entries: 50,
        };
        // 1000 / (10 * 50) = 2 products per entry per target.
        assert!(earlier.admits(2, 4));
        assert!(!earlier.admits(1, 4));
        assert!(earlier.admits(1, 2));
        assert!(!LaneReuse::default().admits(1_000, 1));
        assert!(LaneReuse::default().admits(0, 0));
        let wide = LaneReuse {
            products: u64::MAX,
            targets: u64::MAX,
            entries: 1,
        };
        assert!(wide.admits(4, 4) && !wide.admits(3, 4));
    }
}

#[cfg(test)]
mod scan_tests {
    use super::{LaneReuse, PivotRow, Workspace, SCAN_CELLS_PER_PRODUCT, SCAN_STRIDE};
    use crate::{
        fields::{Zp13, Zp18446744069414584321},
        FiniteField,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    /// Monic pivots on a random subset of `ncols` columns, each with a lead and a random tail
    /// strictly to its right, and one random target row.
    #[allow(clippy::type_complexity)]
    fn instance<F: FiniteField>(
        rng: &mut StdRng,
        ncols: usize,
        modulus: u64,
    ) -> (Vec<Option<Vec<(u32, F)>>>, Vec<(u32, F)>) {
        let nonzero = |rng: &mut StdRng| F::new(rng.gen_range(1..modulus));
        let pivots = (0..ncols)
            .map(|lead| {
                rng.gen_bool(0.6).then(|| {
                    let mut row = vec![(lead as u32, F::one())];
                    for c in lead + 1..ncols {
                        if rng.gen_bool(0.3) {
                            row.push((c as u32, nonzero(rng)));
                        }
                    }
                    row
                })
            })
            .collect();
        let mut target = Vec::new();
        for c in 0..ncols {
            if rng.gen_bool(0.2) {
                target.push((c as u32, nonzero(rng)));
            }
        }
        (pivots, target)
    }

    fn agree<F: FiniteField>(seed: u64, modulus: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        // Widths on both sides of the stride, and one spanning several.
        for ncols in [
            1,
            2,
            SCAN_STRIDE - 1,
            SCAN_STRIDE,
            SCAN_STRIDE + 1,
            3 * SCAN_STRIDE + 5,
            200,
        ] {
            let (mut touched, mut scanning) =
                (Workspace::<F>::new(ncols), Workspace::<F>::scanning(ncols));
            // Several rows through one pair of workspaces: each must leave its cells zero.
            for _ in 0..20 {
                let (pivots, target) = instance::<F>(&mut rng, ncols, modulus);
                let expected = touched.reduce(&target, |c| pivots[c].as_deref());
                let scanned = scanning.reduce(&target, |c| pivots[c].as_deref());
                assert_eq!(scanned, expected, "{ncols} columns");
            }
        }
    }

    /// #1407: a scanning workspace returns the touched workspace's rows and product counts, over
    /// a small field where sums cancel to zero often.
    #[test]
    fn test_scanning_matches_touched_words_over_gf13() {
        agree::<Zp13>(1, 13);
    }

    /// #1407: the same over Goldilocks, the 64-bit field the scan was measured on.
    #[test]
    fn test_scanning_matches_touched_words_over_goldilocks() {
        agree::<Zp18446744069414584321>(2, 18_446_744_069_414_584_321);
    }

    /// #1415: pivots given as columns and coefficients apart reduce a row to the row and product
    /// count the same pivots give as `(column, coefficient)` entries, in both field workspaces.
    #[test]
    fn test_shared_pivots_reduce_as_field_pivots() {
        type F = Zp18446744069414584321;
        let mut rng = StdRng::seed_from_u64(3);
        for ncols in [1, SCAN_STRIDE + 1, 3 * SCAN_STRIDE + 5, 200] {
            for mut workspace in [Workspace::<F>::new(ncols), Workspace::scanning(ncols)] {
                for _ in 0..20 {
                    let (pivots, target) =
                        instance::<F>(&mut rng, ncols, 18_446_744_069_414_584_321);
                    let apart: Vec<Option<(Vec<u32>, Vec<F>)>> = pivots
                        .iter()
                        .map(|p| p.as_ref().map(|row| row.iter().copied().unzip()))
                        .collect();
                    let expected = workspace.reduce(&target, |c| pivots[c].as_deref());
                    let shared = workspace.reduce_pivots(&target, |c| {
                        apart[c]
                            .as_ref()
                            .map(|(columns, values)| PivotRow::Shared(columns, values))
                    });
                    assert_eq!(shared, expected, "{ncols} columns");
                    // #1542: the same pivots with two-byte columns.
                    let narrow: Vec<Option<(Vec<u16>, &[F])>> = apart
                        .iter()
                        .map(|p| {
                            p.as_ref().map(|(columns, values)| {
                                let columns = columns.iter().map(|&c| c as u16).collect();
                                (columns, values.as_slice())
                            })
                        })
                        .collect();
                    let narrowed = workspace.reduce_pivots(&target, |c| {
                        narrow[c]
                            .as_ref()
                            .map(|(columns, values)| PivotRow::Narrow(columns, values))
                    });
                    assert_eq!(narrowed, expected, "{ncols} columns, two-byte");
                }
            }
        }
    }

    /// #1407: a pivot's tail extends the scan past the target's own last column, and a lone
    /// nonzero sits beyond a full stride of zeros.
    #[test]
    fn test_scanning_follows_a_pivot_tail_past_the_target() {
        type F = Zp13;
        let far = 4 * SCAN_STRIDE as u32;
        let pivot = vec![(0, F::new(1)), (far, F::new(5))];
        let mut workspace = Workspace::<F>::scanning(far as usize + 1);
        let (row, products) =
            workspace.reduce(&[(0, F::new(2))], |c| (c == 0).then_some(pivot.as_slice()));
        assert_eq!(row, vec![(far, -F::new(10))]);
        assert_eq!(products, 1);
        assert_eq!(workspace.reduce(&[], |_| None), (Vec::new(), 0));
    }

    /// #1407: a batch scans when the batch before spent one product per
    /// `SCAN_CELLS_PER_PRODUCT` columns on each target, and never after an empty batch.
    #[test]
    fn test_scan_rule_compares_products_per_target_with_the_width() {
        let earlier = LaneReuse {
            products: 1_000,
            targets: 10,
            entries: 1,
        };
        // 100 products per target.
        let width = 100 * SCAN_CELLS_PER_PRODUCT as usize;
        assert!(earlier.scans(width));
        assert!(!earlier.scans(width + 1));
        assert!(!LaneReuse::default().scans(1));
    }
}

#[cfg(all(test, target_arch = "x86_64"))]
mod placement_tests {
    use super::{subtract_field, subtract_shared};
    use crate::{
        fields::{BabyBear, Mersenne31, PreparedFactor, Zp13, Zp18446744069414584321},
        FiniteField,
    };

    /// Where the two pivot kernels start, in one instantiation of each.
    #[allow(clippy::type_complexity)]
    fn starts<F: FiniteField>() -> [usize; 2] {
        let field: fn(&mut [F], &[(u32, F)], &PreparedFactor<F>, fn(usize)) = subtract_field;
        let shared: fn(&mut [F], &[u32], &[F], &PreparedFactor<F>, fn(usize)) = subtract_shared;
        [field as usize, shared as usize]
    }

    /// #1488: a pivot kernel starts on a 64-byte line in every instantiation, not on whichever
    /// of four 16-byte offsets the rest of the build leaves it.
    #[test]
    fn pivot_kernels_start_on_a_64_byte_line() {
        let starts = [
            starts::<Zp13>(),
            starts::<Zp18446744069414584321>(),
            starts::<Mersenne31>(),
            starts::<BabyBear>(),
        ]
        .concat();
        let offsets: Vec<usize> = starts.iter().map(|at| at % 64).collect();
        assert_eq!(offsets, vec![0; starts.len()], "kernel starts: {starts:x?}");
    }
}

#[cfg(all(test, feature = "research-work"))]
mod density_tests {
    use super::Workspace;
    use crate::{fields::Zp13, linalg::work::measure, FiniteField};

    type F = Zp13;

    /// #1033: the signature workspace files each application's products under the remaining
    /// span's density before it, counting the products it reports, and records intake and end.
    #[test]
    fn test_density_trace_buckets_signature_reduction_products() {
        let pivot: Vec<(u32, F)> = (0..10).map(|c| (c, F::new(1))).collect();
        let ((out, products), report) = measure(|| {
            let mut workspace = Workspace::<F>::new(10);
            // Two nonzeros over ten columns from column 0: 20%, bucket 4 of 20.
            workspace.reduce(&[(0, F::new(1)), (1, F::new(1))], |c| {
                (c == 0).then_some(pivot.as_slice())
            })
        });
        assert_eq!(products, 9, "the pivot's tail");
        // Column 1 cancels; columns 2..9 hold -1 and are unpivoted.
        assert_eq!(out.len(), 8);
        let trace = &report.outside_batch.forward_density;
        assert_eq!(trace.products_by_span[4], 9);
        assert_eq!(trace.products_by_span.iter().sum::<usize>(), 9);
        assert_eq!(trace.rows_at_checkpoint[0][4], 1, "intake at 20%");
        // The row leaves with 8 nonzeros from column 2: 8 of 8, the top bucket.
        assert_eq!(trace.rows_at_end[19], 1);
    }
}
