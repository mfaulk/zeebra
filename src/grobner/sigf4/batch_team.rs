//! #2628: select's sort and criteria, and setup's row conversions, on the team.
//!
//! Both were serial only because they were written as loops on the calling thread
//! (`docs/research/m48-s-census.md` §2). Select's criteria read the syzygy store and the basis as
//! the batch began and write only counters, so a map over signature groups, with the counters
//! summed afterwards, gives the serial loop's targets in its order. The sort is stable, and a
//! stable order is unique. Below a size threshold each stays on the calling thread, which a team's
//! spawns would cost more than they save.

use std::{
    cmp::Ordering,
    time::{Duration, Instant},
};

use super::{
    coefficients_in, divides, finish_row, mask, ratio_cmp, rejects, share, source_view, Element,
    Engine, Knob, Knobs, Pending, QueryClock, Row, RowSource, Signature, Source, SyzygySource,
    SyzygyStore, Terms, NONE,
};
use crate::{
    fields::ConcurrentJob,
    grobner::sigf4::signature::ScanWork,
    linalg::lane::{Lane, LaneRow, SharedLaneColumns},
    poly::MonomialOrder,
    util::team,
    FiniteField, Monomial,
};

/// Pending entries of a degree below which select runs on the calling thread.
const TEAM_ENTRIES: usize = if cfg!(test) { 8 } else { 1 << 15 };

/// Batch rows below which setup converts them on the calling thread.
pub(super) const TEAM_ROWS: usize = if cfg!(test) { 4 } else { 1 << 13 };

/// A batch's finished rows below which the serial pass converts them on the calling thread
/// (#2725): each conversion reads one row, and a team's spawns cost tens of microseconds.
pub(super) const TEAM_FINALS: usize = if cfg!(test) { 2 } else { 1 << 10 };

/// Signature groups a criteria piece holds at least, per team member: groups cost unequal amounts.
const PIECES_PER_MEMBER: usize = 4;

#[cfg(test)]
thread_local! {
    /// Under test, keeps both maps on the calling thread, for the serial oracle.
    static SERIAL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Under test, the team maps this thread ran: select's, setup's and the serial pass's.
    static ENGAGED: std::cell::Cell<(usize, usize, usize)> =
        const { std::cell::Cell::new((0, 0, 0)) };
}

/// The team for `len` items of a map whose threshold is `min`: one member below it.
pub(super) fn team_for(len: usize, min: usize, team: usize) -> usize {
    #[cfg(test)]
    if SERIAL.get() {
        return 1;
    }
    if len < min {
        1
    } else {
        team.max(1)
    }
}

/// What setup's conversions read: the inputs, their term hashes and the basis.
#[derive(Clone, Copy)]
pub(super) struct Sources<'a, const N: usize, F> {
    pub(super) inputs: &'a [Vec<(Monomial<N>, F)>],
    pub(super) hashes: &'a [Vec<u64>],
    pub(super) basis: &'a [Element<N, F>],
}

impl<const N: usize, F: FiniteField> Sources<'_, N, F> {
    /// The sparse row of `source`, one entry a handle.
    fn row(&self, source: RowSource, handles: Vec<u32>) -> Vec<(u32, F)> {
        source_view(self.inputs, self.hashes, self.basis, source).entries(handles, |h| h)
    }

    /// Each `(source, handles)` as its sparse row, in order; on the team when `workers > 1` and
    /// the field may be shared across threads.
    pub(super) fn rows(
        self,
        items: Vec<(RowSource, Vec<u32>)>,
        workers: usize,
    ) -> Vec<Vec<(u32, F)>> {
        if workers > 1 {
            match F::run_concurrent(RowsJob {
                sources: self,
                items,
                workers,
            }) {
                Ok(rows) => return rows,
                Err(job) => return job.items.into_iter().map(|(s, h)| self.row(s, h)).collect(),
            }
        }
        items.into_iter().map(|(s, h)| self.row(s, h)).collect()
    }
}

struct RowsJob<'a, const N: usize, F> {
    sources: Sources<'a, N, F>,
    items: Vec<(RowSource, Vec<u32>)>,
    workers: usize,
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for RowsJob<'_, N, F> {
    type Output = Vec<Vec<(u32, F)>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        engaged(1);
        let sources = self.sources;
        team::map_chunks(self.workers, 0, self.items, |(s, h)| sources.row(s, h))
    }
}

/// One reducer row to put in lane form.
pub(super) enum LaneItem<'a, F> {
    /// A monic field row the block keeps.
    Monic(&'a [(u32, F)]),
    /// A monic field row that is dropped once converted.
    Owned(Vec<(u32, F)>),
    /// A shared reducer: its columns and its element.
    Columns(Vec<u32>, RowSource),
}

/// What a reducer row's lane form reads.
pub(super) struct LaneCx<'a, const N: usize, F> {
    pub(super) lane: &'a Lane<F>,
    pub(super) sources: Sources<'a, N, F>,
    pub(super) ncols: usize,
    /// [`super::super::SignatureTuning::shared_lane_reducers`].
    pub(super) shared: bool,
}

impl<const N: usize, F: FiniteField> LaneCx<'_, N, F> {
    fn row(&self, item: LaneItem<'_, F>) -> LaneRow<F> {
        let lane = self.lane;
        match item {
            LaneItem::Monic(row) => LaneRow::from_monic(lane, lane.kernel(), row),
            LaneItem::Owned(row) => LaneRow::from_monic(lane, lane.kernel(), &row),
            LaneItem::Columns(columns, source) if self.shared && lane.is_31_bit() => {
                let columns = if self.ncols <= 1 << 16 {
                    SharedLaneColumns::Narrow(columns.into_iter().map(|c| c as u16).collect())
                } else {
                    SharedLaneColumns::Wide(columns)
                };
                LaneRow::from_shared(lane, columns, coefficients_in(self.sources.basis, source))
            }
            LaneItem::Columns(columns, source) => {
                LaneRow::from_monic(lane, lane.kernel(), &self.sources.row(source, columns))
            }
        }
    }

    /// Each item in lane form, in order; on the team when `workers > 1` and the field may be
    /// shared across threads.
    pub(super) fn rows(&self, items: Vec<LaneItem<'_, F>>, workers: usize) -> Vec<LaneRow<F>> {
        if workers > 1 {
            match F::run_concurrent(LaneJob {
                cx: self,
                items,
                workers,
            }) {
                Ok(rows) => return rows,
                Err(job) => return job.items.into_iter().map(|i| self.row(i)).collect(),
            }
        }
        items.into_iter().map(|i| self.row(i)).collect()
    }
}

struct LaneJob<'a, 'b, const N: usize, F> {
    cx: &'a LaneCx<'a, N, F>,
    items: Vec<LaneItem<'b, F>>,
    workers: usize,
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for LaneJob<'_, '_, N, F> {
    type Output = Vec<LaneRow<F>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        engaged(1);
        let cx = self.cx;
        team::map_chunks(self.workers, 0, self.items, |i| cx.row(i))
    }
}

/// A finished row in field form: `row`, or its lane form converted back when only that was kept.
pub(super) fn field_row<F: FiniteField>(
    lane: Option<&Lane<F>>,
    row: Vec<(u32, F)>,
    lane_row: Option<LaneRow<F>>,
) -> Vec<(u32, F)> {
    match (lane, lane_row) {
        (Some(lane), Some(lane_row)) if row.is_empty() => lane_row.to_field(lane),
        _ => row,
    }
}

/// A finished row and its lane form, as the cascade or the serial pass left them.
pub(super) type FinalRow<F> = (Vec<(u32, F)>, Option<LaneRow<F>>);

/// #2725: each finished row in field form, in order, its lane form freed with it; on the team
/// when `workers > 1` and the field may be shared across threads. Settlement then reads the rows
/// in signature order on the calling thread, as before.
pub(super) fn field_rows<F: FiniteField>(
    lane: Option<&Lane<F>>,
    items: Vec<FinalRow<F>>,
    workers: usize,
) -> Vec<Vec<(u32, F)>> {
    if workers > 1 {
        match F::run_concurrent(FieldRowsJob {
            lane,
            items,
            workers,
        }) {
            Ok(rows) => return rows,
            Err(job) => return serial_field_rows(lane, job.items),
        }
    }
    serial_field_rows(lane, items)
}

fn serial_field_rows<F: FiniteField>(
    lane: Option<&Lane<F>>,
    items: Vec<FinalRow<F>>,
) -> Vec<Vec<(u32, F)>> {
    (items.into_iter())
        .map(|(row, lane_row)| field_row(lane, row, lane_row))
        .collect()
}

struct FieldRowsJob<'a, F> {
    lane: Option<&'a Lane<F>>,
    items: Vec<FinalRow<F>>,
    workers: usize,
}

impl<F: FiniteField> ConcurrentJob<F> for FieldRowsJob<'_, F> {
    type Output = Vec<Vec<(u32, F)>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        engaged(2);
        let lane = self.lane;
        team::map_chunks(self.workers, 0, self.items, |(row, lane_row)| {
            field_row(lane, row, lane_row)
        })
    }
}

/// #2725: each new element's terms from its field row, in order; on the team when
/// `workers > 1` and the field may be shared across threads.
pub(super) fn finish_rows<const N: usize, F: FiniteField>(
    results: Vec<(Signature<N>, Vec<(u32, F)>)>,
    columns: &[Monomial<N>],
    ids: Option<&[u32]>,
    workers: usize,
) -> Vec<(Signature<N>, Terms<N, F>)> {
    if workers > 1 {
        match F::run_concurrent(FinishJob {
            results,
            columns,
            ids,
            workers,
        }) {
            Ok(rows) => return rows,
            Err(job) => {
                return (job.results.into_iter())
                    .map(|(sig, entries)| (sig, finish_row(entries, columns, ids)))
                    .collect()
            }
        }
    }
    (results.into_iter())
        .map(|(sig, entries)| (sig, finish_row(entries, columns, ids)))
        .collect()
}

struct FinishJob<'a, const N: usize, F> {
    results: Vec<(Signature<N>, Vec<(u32, F)>)>,
    columns: &'a [Monomial<N>],
    ids: Option<&'a [u32]>,
    workers: usize,
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for FinishJob<'_, N, F> {
    type Output = Vec<(Signature<N>, Terms<N, F>)>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        engaged(2);
        let (columns, ids) = (self.columns, self.ids);
        team::map_chunks(self.workers, 0, self.results, |(sig, entries)| {
            (sig, finish_row(entries, columns, ids))
        })
    }
}

/// Under test, counts a team map: select's at index 0, setup's at 1, the serial pass's at 2.
fn engaged(site: usize) {
    #[cfg(test)]
    {
        let (select, setup, settle) = ENGAGED.get();
        ENGAGED.set(match site {
            0 => (select + 1, setup, settle),
            1 => (select, setup + 1, settle),
            _ => (select, setup, settle + 1),
        });
    }
    #[cfg(not(test))]
    let _ = site;
}

/// Select's criteria over `cuts`' pieces of sorted `entries`, on a team of `workers`: each
/// piece's targets, counts, criteria clock and wall.
struct SelectJob<'a, const N: usize, F> {
    view: &'a Criteria<'a, N, F>,
    entries: &'a [Pending<N>],
    cuts: &'a [usize],
    workers: usize,
    measure: bool,
}

type Piece<const N: usize> = (Vec<Row<N>>, Counts, Duration, Duration);

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for SelectJob<'_, N, F> {
    type Output = Vec<Piece<N>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        engaged(0);
        let Self {
            view,
            entries,
            cuts,
            workers,
            measure,
        } = self;
        team::map(workers, cuts.len() - 1, |k| {
            let wall = Instant::now();
            let mut counts = Counts::default();
            let mut clock = QueryClock::new(measure);
            let rows = view.targets(&entries[cuts[k]..cuts[k + 1]], &mut counts, &mut clock);
            (rows, counts, clock.spent, wall.elapsed())
        })
    }
}

/// Ascending by signature, ties in arrival order. Outside the engine so that it is compiled once
/// per `N` (#1546).
fn sort_pending<const N: usize>(
    entries: Vec<Pending<N>>,
    order: MonomialOrder,
    workers: usize,
) -> Vec<Pending<N>> {
    team::sort_stable(entries, workers, 0, |a, b| a.sig.cmp_in(&b.sig, order))
}

/// Select's counters, summed over the members that made them.
#[derive(Default)]
struct Counts {
    koszul: usize,
    zero_row: usize,
    rewrite: usize,
    duplicate: usize,
    queries: ScanWork,
    rewriter_calls: u64,
    rewriter_scanned: u64,
    rewriter_divisibility: u64,
}

impl Counts {
    fn add(&mut self, other: &Counts) {
        self.koszul += other.koszul;
        self.zero_row += other.zero_row;
        self.rewrite += other.rewrite;
        self.duplicate += other.duplicate;
        let (q, o) = (&mut self.queries, &other.queries);
        q.calls += o.calls;
        q.masks += o.masks;
        q.divisibility += o.divisibility;
        q.hits += o.hits;
        self.rewriter_calls += other.rewriter_calls;
        self.rewriter_scanned += other.rewriter_scanned;
        self.rewriter_divisibility += other.rewriter_divisibility;
    }
}

/// What select reads: the basis, its ratio order and the syzygy store, as the batch began.
struct Criteria<'a, const N: usize, F> {
    order: MonomialOrder,
    basis: &'a [Element<N, F>],
    by_index: &'a [Vec<(u64, u32)>],
    ratio_rank: &'a [u32],
    syzygies: &'a SyzygyStore<N>,
    reference: bool,
}

impl<const N: usize, F: FiniteField> Criteria<'_, N, F> {
    /// `ratio_cmp(a, b)` from the ranks; by cross-multiplication under the test-only reference.
    fn newer_ratio_cmp(&self, a: u32, b: u32) -> Ordering {
        if self.reference {
            return ratio_cmp(self.basis, self.order, a, b);
        }
        self.ratio_rank[a as usize].cmp(&self.ratio_rank[b as usize])
    }

    /// The canonical rewriter of `t`: the `⊴_rat`-maximal element whose signature divides `t`
    /// (EF Def 7.1, 7.13), i.e. the **greatest** sig-lead ratio, whose multiple at `t` has the
    /// smallest lead; the newest on a tie. Greatest, not least: an element reduced from a multiple
    /// of `α` has a larger ratio than `α` and must supersede it, which the least-ratio choice
    /// does not (it lost pairs on katsura-4).
    fn rewriter(&self, t: &Signature<N>, counts: &mut Counts) -> u32 {
        let m = mask(&t.mono);
        let mut best = NONE;
        let candidates = &self.by_index[t.index as usize];
        let mut tests = 0;
        for &(sig_mask, id) in candidates {
            let passes = !rejects(sig_mask, m);
            tests += u64::from(passes);
            let divisible = passes && divides(&self.basis[id as usize].sig.mono, &t.mono);
            if !divisible {
                continue;
            }
            if best == NONE || self.newer_ratio_cmp(id, best) != Ordering::Less {
                best = id;
            }
        }
        counts.rewriter_calls += 1;
        counts.rewriter_scanned += candidates.len() as u64;
        counts.rewriter_divisibility += tests;
        best
    }

    /// The targets of sorted `entries`, which start at a signature group's first entry.
    fn targets(
        &self,
        entries: &[Pending<N>],
        counts: &mut Counts,
        criteria: &mut QueryClock,
    ) -> Vec<Row<N>> {
        let mut targets = Vec::new();
        let mut start = 0;
        while start < entries.len() {
            let mut end = start + 1;
            while end < entries.len() && entries[end].sig == entries[start].sig {
                end += 1;
            }
            let group = &entries[start..end];
            let t = group[0].sig;
            start = end;
            criteria.start();
            let covered = self.syzygies.covering_counted(&t, &mut counts.queries);
            criteria.stop();
            match covered {
                Some(SyzygySource::Koszul) => counts.koszul += 1,
                Some(SyzygySource::ZeroRow) => counts.zero_row += 1,
                None => {}
            }
            if covered.is_some() {
                counts.duplicate += group.len() - 1;
                continue;
            }
            if let Some(i) = group.iter().find_map(|p| match p.source {
                Source::Input(i) => Some(i as usize),
                Source::Pair { .. } => None,
            }) {
                counts.duplicate += group.len() - 1;
                targets.push(Row {
                    sig: t,
                    mult: Monomial::one(),
                    source: RowSource::Input(i),
                });
                continue;
            }
            criteria.start();
            let rewriter = self.rewriter(&t, counts);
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
                    self.rewriter(&other_sig, counts) == other
                };
                if !passes {
                    counts.rewrite += 1;
                } else if kept.is_some() {
                    counts.duplicate += 1;
                } else {
                    kept = Some(element);
                }
            }
            criteria.stop();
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
        targets
    }
}

/// Cuts of sorted `entries` into about `pieces` runs, each starting at a signature group's first
/// entry: `cuts[k]..cuts[k + 1]` is piece `k`.
fn group_cuts<const N: usize>(entries: &[Pending<N>], pieces: usize) -> Vec<usize> {
    let len = entries.len();
    let mut cuts = vec![0];
    for k in 1..pieces {
        let mut at = (k * len / pieces).max(*cuts.last().expect("starts at zero"));
        while at > 0 && at < len && entries[at].sig == entries[at - 1].sig {
            at += 1;
        }
        cuts.push(at);
    }
    cuts.push(len);
    cuts
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// This degree's targets in signature order, and the wall the criteria took. A degree of at
    /// least [`TEAM_ENTRIES`] pending entries is sorted and selected on the team.
    pub(super) fn select(&mut self, entries: Vec<Pending<N>>) -> (Vec<Row<N>>, Duration) {
        let workers = team_for(entries.len(), TEAM_ENTRIES, self.team);
        let entries = sort_pending(entries, self.order, workers);
        let measure = self.options.measure_stages;
        let view = Criteria {
            order: self.order,
            basis: &self.basis,
            by_index: &self.by_index,
            ratio_rank: &self.ratio_rank,
            syzygies: &self.syzygies,
            reference: Knobs::reference_pairs(self.options),
        };
        let mut counts = Counts::default();
        let step = Instant::now();
        let cuts = group_cuts(&entries, workers * PIECES_PER_MEMBER);
        let job = SelectJob {
            view: &view,
            entries: &entries,
            cuts: &cuts,
            workers,
            measure,
        };
        let done = match workers {
            1 => Err(job),
            _ => F::run_concurrent(job),
        };
        let (targets, criteria) = match done {
            Err(_) => {
                let mut clock = QueryClock::new(measure);
                (view.targets(&entries, &mut counts, &mut clock), clock.spent)
            }
            Ok(done) => {
                let step = step.elapsed();
                let (mut in_criteria, mut in_pieces) = (Duration::ZERO, Duration::ZERO);
                let mut targets = Vec::with_capacity(done.iter().map(|d| d.0.len()).sum());
                for (rows, piece, criteria, wall) in done {
                    targets.extend(rows);
                    counts.add(&piece);
                    in_criteria += criteria;
                    in_pieces += wall;
                }
                (targets, share(step, in_criteria, in_pieces))
            }
        };
        let stats = &mut self.stats;
        stats.rejected_koszul += counts.koszul;
        stats.rejected_zero_row += counts.zero_row;
        stats.rejected_rewrite += counts.rewrite;
        stats.rejected_duplicate += counts.duplicate;
        let work = &mut stats.pair_work;
        let (q, o) = (&mut work.selection_queries, &counts.queries);
        q.calls += o.calls;
        q.masks += o.masks;
        q.divisibility += o.divisibility;
        q.hits += o.hits;
        work.rewriter_calls += counts.rewriter_calls;
        work.rewriter_scanned += counts.rewriter_scanned;
        work.rewriter_divisibility += counts.rewriter_divisibility;
        (targets, criteria)
    }
}

#[cfg(test)]
mod tests {
    use super::{team_for, ENGAGED, SERIAL, TEAM_ENTRIES, TEAM_FINALS, TEAM_ROWS};
    use crate::{
        fields::{BabyBear, Zp32003},
        grobner::{
            benchmark_systems::{bilinear, katsura, BilinearSpec},
            sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics, SignatureTuning},
        },
        poly::MonomialOrder,
        FiniteField, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn options(workers: usize) -> SigF4Options {
        SigF4Options {
            tuning: SignatureTuning {
                check_signatures: true,
                lead_ideal_stop: false,
                ..SignatureTuning::default()
            },
            workers,
            parallel_cascade: workers > 1,
            ..SigF4Options::default()
        }
    }

    fn counters(s: &SigF4Statistics) -> Vec<String> {
        vec![
            format!("{:?}", s.pair_work),
            format!(
                "{} {} {} {} {} {}",
                s.rejected_koszul,
                s.rejected_zero_row,
                s.rejected_rewrite,
                s.rejected_duplicate,
                s.batches,
                s.targets
            ),
        ]
    }

    /// Runs `system` with the team maps allowed or kept serial; returns the run and the team
    /// maps it engaged: select's, setup's and the serial pass's.
    fn run<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        workers: usize,
        serial: bool,
    ) -> (
        Vec<MultivariatePolynomial<N, F>>,
        SigF4Statistics,
        (usize, usize, usize),
    ) {
        SERIAL.set(serial);
        ENGAGED.set((0, 0, 0));
        let (basis, statistics) = sig_f4_reported(system, GREVLEX, &options(workers));
        SERIAL.set(false);
        (
            basis.expect("the engine finishes"),
            statistics,
            ENGAGED.get(),
        )
    }

    fn agrees<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        label: &str,
    ) {
        let (serial_basis, serial, none) = run(system, 4, true);
        assert_eq!(none, (0, 0, 0), "{label}: the oracle stays serial");
        for workers in [2, 4, 7] {
            let (basis, team, engaged) = run(system, workers, false);
            let label = format!("{label} w={workers}");
            assert!(
                engaged.0 > 0 && engaged.1 > 0 && engaged.2 > 0,
                "{label}: engaged {engaged:?}"
            );
            assert_eq!(basis, serial_basis, "{label}: basis");
            assert_eq!(team.pair_trace, serial.pair_trace, "{label}: pairs");
            assert_eq!(
                team.batch_trace, serial.batch_trace,
                "{label}: targets and rows"
            );
            assert_eq!(
                counters(&team),
                counters(&serial),
                "{label}: criteria counts"
            );
        }
    }

    /// On the team, select, setup and the serial pass's conversions (#2725) give the serial
    /// maps' basis, pairs, targets in order, rows and criteria counts, on systems large enough to
    /// engage all three.
    #[test]
    fn team_select_and_setup_match_the_serial_maps() {
        agrees(&katsura::<7, Zp32003>(), "katsura-7");
        let spec = BilinearSpec {
            x_variables: 3,
            equations: 6,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed: 2628,
        };
        agrees(&bilinear::<6, BabyBear>(&spec).generators, "bilinear-3x3");
    }

    /// Below either threshold a map has one member, so a small degree or batch spawns nothing;
    /// at the threshold it has the engine's team.
    #[test]
    fn small_maps_stay_on_the_calling_thread() {
        for min in [TEAM_ENTRIES, TEAM_ROWS, TEAM_FINALS] {
            assert_eq!(team_for(0, min, 8), 1);
            assert_eq!(team_for(min - 1, min, 8), 1);
            assert_eq!(team_for(min, min, 8), 8);
            assert_eq!(team_for(min, min, 0), 1);
        }
    }
}
