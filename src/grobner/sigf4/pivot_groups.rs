//! #2147's trace of the serial pass (`Engine::eliminate`'s loop in signature order) and what a
//! team could take from it. Per row, in pass order (signature order, promoted rows included): its
//! products on reducer rows, each application of an earlier row's final row, the column where the
//! claim cascade would wait for every earlier row to announce (its first column with no pivot),
//! and the row whose element promoted it.
//!
//! Three schedules replay one trace in products: the serial pass, the realized dependency graph
//! with unbounded workers (a lower bound no scheduler that discovers pivots as it goes can beat),
//! and a *dynamic-rank cascade*: the claim cascade's waits, with a promoted row inserted into the
//! rank order when its promoter announces, and a free worker taking the least rank available.
//!
//! `ZEEBRA_PIVOT_GROUPS_X=k` turns it on with the first `k` variables as the `x` block of the
//! signature's bidegree; each batch the pass reduces is then one `pivot-groups {json}` line on
//! standard error, and each batch the cascade takes one `pivot-groups-claim {json}` line.

use std::{
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap, HashMap},
    hash::Hash,
    sync::OnceLock,
};

use super::claim::Kind;

/// The `x` block's size from `ZEEBRA_PIVOT_GROUPS_X`, read once; `None` leaves the trace off.
pub(super) fn x_variables() -> Option<usize> {
    static X: OnceLock<Option<usize>> = OnceLock::new();
    *X.get_or_init(|| std::env::var("ZEEBRA_PIVOT_GROUPS_X").ok()?.parse().ok())
}

pub(super) type Class = (u32, u32);

/// A signature monomial's bidegree with the first `x` exponents as the `x` block.
pub(super) fn class_of(exponents: &[u32], x: usize) -> Class {
    let x = x.min(exponents.len());
    (exponents[..x].iter().sum(), exponents[x..].iter().sum())
}

/// One step of a row's reduction in the pass, in column order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Step {
    /// Products against reducer rows, which are read-only and never wait.
    Work(u64),
    /// Products applying the final row of the pass's row `j`, which must be finished.
    Final(u32, u64),
    /// The first column with no pivot: the cascade waits here until every earlier row announced,
    /// then announces this row.
    Lead,
}

#[derive(Clone, Debug)]
pub(super) struct Row {
    pub class: Class,
    pub kind: Kind,
    /// The row whose element promoted this reducer row (#961).
    pub promoter: Option<u32>,
    pub steps: Vec<Step>,
}

impl Row {
    fn cost(&self) -> u64 {
        self.steps
            .iter()
            .map(|s| match s {
                Step::Work(c) | Step::Final(_, c) => *c,
                Step::Lead => 0,
            })
            .sum()
    }

    /// Products before the row first needs anything of the batch: the reducer-only prefix a team
    /// can take against frozen pivots.
    fn prefix(&self) -> u64 {
        self.steps
            .iter()
            .take_while(|s| matches!(s, Step::Work(_)))
            .map(|s| match s {
                Step::Work(c) => *c,
                _ => 0,
            })
            .sum()
    }

    fn deps(&self) -> impl Iterator<Item = u32> + '_ {
        self.steps
            .iter()
            .filter_map(|s| match s {
                Step::Final(j, _) => Some(*j),
                _ => None,
            })
            .chain(self.promoter)
    }
}

/// One batch's serial pass as it is reduced, keyed by a row's signature `K` for promotions.
#[derive(Debug)]
pub(super) struct Trace<K> {
    pub rows: Vec<Row>,
    /// The promoted signature awaiting its row, and the row that promoted it.
    pending: HashMap<K, u32>,
    lead_seen: bool,
}

impl<K: Hash + Eq> Default for Trace<K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Hash + Eq> Trace<K> {
    pub(super) fn new() -> Self {
        Self {
            rows: Vec::new(),
            pending: HashMap::new(),
            lead_seen: false,
        }
    }

    /// The next row of the pass, before it is reduced.
    pub(super) fn start(&mut self, sig: &K, class: Class, promoted: bool) {
        let promoter = if promoted {
            self.pending.remove(sig)
        } else {
            None
        };
        self.rows.push(Row {
            class,
            kind: Kind::Zero,
            promoter,
            steps: Vec::new(),
        });
        self.lead_seen = false;
    }

    fn steps(&mut self) -> &mut Vec<Step> {
        &mut self.rows.last_mut().expect("a row is started").steps
    }

    pub(super) fn reducer(&mut self, products: u64) {
        let steps = self.steps();
        match steps.last_mut() {
            Some(Step::Work(c)) => *c += products,
            _ => steps.push(Step::Work(products)),
        }
    }

    pub(super) fn earlier(&mut self, j: u32, products: u64) {
        self.steps().push(Step::Final(j, products));
    }

    /// A column with no pivot; only the row's first matters.
    pub(super) fn unowned(&mut self) {
        if !self.lead_seen {
            self.lead_seen = true;
            self.steps().push(Step::Lead);
        }
    }

    /// The current row's element promoted the reducer row of signature `sig`.
    pub(super) fn promote(&mut self, sig: K) {
        let k = self.rows.len() as u32 - 1;
        self.pending.insert(sig, k);
    }

    pub(super) fn end(&mut self, kind: Kind) {
        self.rows.last_mut().expect("a row is started").kind = kind;
    }
}

/// The pass's products: what one thread spends.
pub(super) fn serial(rows: &[Row]) -> u64 {
    rows.iter().map(Row::cost).sum()
}

/// Every row on its own worker from the start (a promoted row from its promoter's lead), each
/// waiting only for the final rows it applies: the span of the realized dependency graph.
pub(super) fn oracle_span(rows: &[Row]) -> u64 {
    let mut lead = vec![0u64; rows.len()];
    let mut done = vec![0u64; rows.len()];
    for (u, row) in rows.iter().enumerate() {
        let mut t = row.promoter.map_or(0, |p| lead[p as usize]);
        let mut seen = false;
        for step in &row.steps {
            match *step {
                Step::Work(c) => t += c,
                Step::Final(j, c) => t = t.max(done[j as usize]) + c,
                Step::Lead => {
                    seen = true;
                    lead[u] = t;
                }
            }
        }
        if !seen {
            lead[u] = t;
        }
        done[u] = t;
    }
    done.into_iter().max().unwrap_or(0)
}

/// The dynamic-rank cascade with unbounded workers: [`oracle_span`] plus the wait at the lead
/// for every earlier row's announcement.
pub(super) fn cascade_span(rows: &[Row]) -> u64 {
    let mut announced = vec![0u64; rows.len()];
    let mut done = vec![0u64; rows.len()];
    let mut before = 0u64;
    for (u, row) in rows.iter().enumerate() {
        let mut t = row.promoter.map_or(0, |p| announced[p as usize]);
        let mut seen = false;
        for step in &row.steps {
            match *step {
                Step::Work(c) => t += c,
                Step::Final(j, c) => t = t.max(done[j as usize]) + c,
                Step::Lead => {
                    seen = true;
                    t = t.max(before);
                    announced[u] = t;
                }
            }
        }
        if !seen {
            announced[u] = t;
        }
        done[u] = t;
        before = before.max(announced[u]);
    }
    done.into_iter().max().unwrap_or(0)
}

/// What a schedule on `workers` workers did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Makespan {
    pub makespan: u64,
    /// Products spent waiting, summed over workers, before the last row finished.
    pub idle: u64,
}

#[derive(Clone, Copy, Debug)]
enum Wait {
    Final(u32),
    Counter(u32),
}

/// The dynamic-rank cascade on `workers` workers: a free worker takes the least rank available
/// (an original row, or a promoted one whose promoter has announced). `None` on a deadlock.
pub(super) fn cascade(rows: &[Row], workers: usize) -> Option<Makespan> {
    let n = rows.len();
    if n == 0 {
        return Some(Makespan {
            makespan: 0,
            idle: 0,
        });
    }
    let workers = workers.clamp(1, n);
    let mut announced: Vec<Option<u64>> = vec![None; n];
    let mut done: Vec<Option<u64>> = vec![None; n];
    let mut spawned: Vec<Option<u64>> = rows
        .iter()
        .map(|r| r.promoter.is_none().then_some(0))
        .collect();
    let mut promotes: Vec<Vec<u32>> = vec![Vec::new(); n];
    for (u, row) in rows.iter().enumerate() {
        if let Some(p) = row.promoter {
            promotes[p as usize].push(u as u32);
        }
    }
    // Rows below `counter` have announced; `prefix_max[u]` is the latest announcement below `u`.
    let mut counter = 0usize;
    let mut latest = 0u64;
    let mut prefix_max = vec![0u64; n + 1];
    // Available rows by rank, and the next original row.
    let mut ready: BinaryHeap<Reverse<u32>> = BinaryHeap::new();
    let mut taken = vec![false; n];
    // Per worker: its row and step, and its clock.
    let mut at: Vec<Option<(u32, usize)>> = vec![None; workers];
    let mut clock = vec![0u64; workers];
    let mut busy = vec![0u64; workers];
    let mut runnable: BinaryHeap<Reverse<(u64, usize)>> =
        (0..workers).map(|w| Reverse((0, w))).collect();
    let mut on_final: HashMap<u32, Vec<usize>> = HashMap::new();
    let mut on_counter: BTreeMap<u32, Vec<usize>> = BTreeMap::new();
    let mut idle_free: Vec<usize> = Vec::new();
    for (u, s) in spawned.iter().enumerate() {
        if s.is_some() {
            ready.push(Reverse(u as u32));
        }
    }
    let mut finished = 0usize;

    while let Some(Reverse((now, w))) = runnable.pop() {
        let now = now.max(clock[w]);
        clock[w] = now;
        let Some((u, s)) = at[w] else {
            // Free: take the least rank available at `now`.
            match ready.pop() {
                Some(Reverse(u)) => {
                    taken[u as usize] = true;
                    let start = spawned[u as usize].expect("a ready row is spawned");
                    clock[w] = now.max(start);
                    at[w] = Some((u, 0));
                    runnable.push(Reverse((clock[w], w)));
                }
                None => idle_free.push(w),
            }
            continue;
        };
        let row = &rows[u as usize];
        let mut wait = None;
        match row.steps.get(s) {
            Some(&Step::Work(c)) => {
                clock[w] += c;
                busy[w] += c;
            }
            Some(&Step::Final(j, c)) => match done[j as usize] {
                Some(t) => {
                    clock[w] = clock[w].max(t) + c;
                    busy[w] += c;
                }
                None => wait = Some(Wait::Final(j)),
            },
            Some(&Step::Lead) => {
                if counter >= u as usize {
                    clock[w] = clock[w].max(prefix_max[u as usize]);
                    announce(
                        u,
                        clock[w],
                        &mut announced,
                        &mut counter,
                        &mut latest,
                        &mut prefix_max,
                        &promotes,
                        &mut spawned,
                        &mut ready,
                    );
                } else {
                    wait = Some(Wait::Counter(u));
                }
            }
            None => {
                if announced[u as usize].is_none() {
                    announce(
                        u,
                        clock[w],
                        &mut announced,
                        &mut counter,
                        &mut latest,
                        &mut prefix_max,
                        &promotes,
                        &mut spawned,
                        &mut ready,
                    );
                }
                done[u as usize] = Some(clock[w]);
                finished += 1;
                at[w] = None;
                if let Some(waiters) = on_final.remove(&u) {
                    for v in waiters {
                        runnable.push(Reverse((clock[w].max(clock[v]), v)));
                    }
                }
                runnable.push(Reverse((clock[w], w)));
                wake_counter(&mut on_counter, counter, &clock, &mut runnable);
                for v in idle_free.drain(..) {
                    runnable.push(Reverse((clock[w].max(clock[v]), v)));
                }
                continue;
            }
        }
        match wait {
            Some(Wait::Final(j)) => on_final.entry(j).or_default().push(w),
            Some(Wait::Counter(u)) => on_counter.entry(u).or_default().push(w),
            None => {
                at[w] = Some((u, s + 1));
                runnable.push(Reverse((clock[w], w)));
                if matches!(row.steps[s], Step::Lead) {
                    wake_counter(&mut on_counter, counter, &clock, &mut runnable);
                    if !ready.is_empty() {
                        for v in idle_free.drain(..) {
                            runnable.push(Reverse((clock[w].max(clock[v]), v)));
                        }
                    }
                }
            }
        }
    }
    if finished < n {
        return None;
    }
    let makespan = done.iter().map(|d| d.unwrap_or(0)).max().unwrap_or(0);
    let idle = workers as u64 * makespan - busy.iter().sum::<u64>();
    debug_assert!(taken.iter().all(|&t| t));
    Some(Makespan { makespan, idle })
}

#[allow(clippy::too_many_arguments)]
fn announce(
    u: u32,
    t: u64,
    announced: &mut [Option<u64>],
    counter: &mut usize,
    latest: &mut u64,
    prefix_max: &mut [u64],
    promotes: &[Vec<u32>],
    spawned: &mut [Option<u64>],
    ready: &mut BinaryHeap<Reverse<u32>>,
) {
    announced[u as usize] = Some(t);
    for &p in &promotes[u as usize] {
        spawned[p as usize] = Some(t);
        ready.push(Reverse(p));
    }
    while *counter < announced.len() {
        match announced[*counter] {
            Some(a) => {
                *latest = (*latest).max(a);
                *counter += 1;
                prefix_max[*counter] = *latest;
            }
            None => break,
        }
    }
}

fn wake_counter(
    on_counter: &mut BTreeMap<u32, Vec<usize>>,
    counter: usize,
    clock: &[u64],
    runnable: &mut BinaryHeap<Reverse<(u64, usize)>>,
) {
    while let Some(entry) = on_counter.first_entry() {
        if (*entry.key() as usize) > counter {
            break;
        }
        for v in entry.remove() {
            runnable.push(Reverse((clock[v], v)));
        }
    }
}

/// Each row's depth in the realized dependency graph: 0 without a dependency, else one more than
/// the deepest row whose final row it applies or that promoted it. Rows of one depth are pairwise
/// independent: a group a team may reduce at once once the shallower ones are done.
pub(super) fn levels(rows: &[Row]) -> Vec<u32> {
    let mut level = vec![0u32; rows.len()];
    for (u, row) in rows.iter().enumerate() {
        level[u] = row.deps().map(|j| level[j as usize] + 1).max().unwrap_or(0);
    }
    level
}

/// Group sizes the summary buckets products by: 1, 2–7, 8–31, 32–255, 256 and more rows.
const BUCKETS: [usize; 5] = [1, 2, 8, 32, 256];

fn bucket(size: usize) -> usize {
    BUCKETS.iter().rposition(|&b| size >= b).unwrap_or(0)
}

/// One batch's figures, all in products.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Summary {
    pub rows: usize,
    pub promoted: usize,
    pub serial: u64,
    pub prefix: u64,
    pub oracle: u64,
    pub cascade_inf: u64,
    /// `(workers, makespan, idle)` of the dynamic-rank cascade.
    pub cascade: Vec<(usize, u64, u64)>,
    pub depth: u32,
    /// Products of rows in groups of each [`BUCKETS`] size.
    pub groups: [u64; 5],
    pub dominant: Class,
    pub dominant_rows: usize,
    pub dominant_products: u64,
    pub dominant_prefix: u64,
    /// The dominant class's products by the size of its rows' groups counted within the class.
    pub dominant_groups: [u64; 5],
    /// The dominant class's rows alone, every other row taken as done at time 0: its span and its
    /// depth.
    pub dominant_oracle: u64,
    pub dominant_depth: u32,
}

pub(super) fn summarize(rows: &[Row], workers: &[usize]) -> Summary {
    let level = levels(rows);
    let depth = level.iter().max().map_or(0, |d| d + 1);
    let mut size: HashMap<u32, usize> = HashMap::new();
    for &l in &level {
        *size.entry(l).or_default() += 1;
    }
    let mut groups = [0u64; 5];
    let mut by_class: BTreeMap<Class, u64> = BTreeMap::new();
    for (u, row) in rows.iter().enumerate() {
        groups[bucket(size[&level[u]])] += row.cost();
        *by_class.entry(row.class).or_default() += row.cost();
    }
    let dominant = by_class
        .iter()
        .max_by_key(|(c, p)| (**p, Reverse(**c)))
        .map_or((0, 0), |(c, _)| *c);
    // The dominant class alone: a dependency outside it is taken as satisfied at time 0.
    let inside: Vec<usize> = (0..rows.len())
        .filter(|&u| rows[u].class == dominant)
        .collect();
    let mut index = vec![u32::MAX; rows.len()];
    for (k, &u) in inside.iter().enumerate() {
        index[u] = k as u32;
    }
    let dominant_rows: Vec<Row> = inside
        .iter()
        .map(|&u| {
            let row = &rows[u];
            Row {
                class: row.class,
                kind: row.kind,
                promoter: row.promoter.and_then(|p| {
                    let k = index[p as usize];
                    (k != u32::MAX).then_some(k)
                }),
                steps: row
                    .steps
                    .iter()
                    .map(|s| match *s {
                        Step::Final(j, c) if index[j as usize] == u32::MAX => Step::Work(c),
                        Step::Final(j, c) => Step::Final(index[j as usize], c),
                        other => other,
                    })
                    .collect(),
            }
        })
        .collect();
    let inner = levels(&dominant_rows);
    let mut inner_size: HashMap<u32, usize> = HashMap::new();
    for &l in &inner {
        *inner_size.entry(l).or_default() += 1;
    }
    let mut dominant_groups = [0u64; 5];
    for (k, row) in dominant_rows.iter().enumerate() {
        dominant_groups[bucket(inner_size[&inner[k]])] += row.cost();
    }
    Summary {
        rows: rows.len(),
        promoted: rows.iter().filter(|r| r.promoter.is_some()).count(),
        serial: serial(rows),
        prefix: rows.iter().map(Row::prefix).sum(),
        oracle: oracle_span(rows),
        cascade_inf: cascade_span(rows),
        cascade: workers
            .iter()
            .map(|&w| {
                let m = cascade(rows, w).expect("the dynamic-rank cascade never deadlocks");
                (w, m.makespan, m.idle)
            })
            .collect(),
        depth,
        groups,
        dominant,
        dominant_rows: dominant_rows.len(),
        dominant_products: by_class.get(&dominant).copied().unwrap_or(0),
        dominant_prefix: dominant_rows.iter().map(Row::prefix).sum(),
        dominant_groups,
        dominant_oracle: oracle_span(&dominant_rows),
        dominant_depth: inner.iter().max().map_or(0, |d| d + 1),
    }
}

impl Summary {
    pub(super) fn to_json(&self, head: &str) -> String {
        let list = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
        let cascade = self
            .cascade
            .iter()
            .map(|(w, m, i)| format!("[{w},{m},{i}]"))
            .collect::<Vec<_>>()
            .join(",");
        format!(
            "{{{head},\"rows\":{},\"promoted\":{},\"serial\":{},\"prefix\":{},\"oracle\":{},\
             \"cascade_inf\":{},\"cascade\":[{cascade}],\"depth\":{},\"groups\":[{}],\
             \"dominant\":[{},{}],\"dominant_rows\":{},\"dominant_products\":{},\
             \"dominant_prefix\":{},\"dominant_groups\":[{}],\"dominant_oracle\":{},\
             \"dominant_depth\":{}}}",
            self.rows,
            self.promoted,
            self.serial,
            self.prefix,
            self.oracle,
            self.cascade_inf,
            self.depth,
            list(&self.groups),
            self.dominant.0,
            self.dominant.1,
            self.dominant_rows,
            self.dominant_products,
            self.dominant_prefix,
            list(&self.dominant_groups),
            self.dominant_oracle,
            self.dominant_depth,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(promoter: Option<u32>, steps: &[Step]) -> Row {
        Row {
            class: (1, 1),
            kind: Kind::Element,
            promoter,
            steps: steps.to_vec(),
        }
    }

    use Step::{Final, Lead, Work};

    /// Two rows that apply nothing of each other: the later one waits only for the earlier one's
    /// announcement, so both finish in the span of the longer.
    fn independent() -> Vec<Row> {
        vec![
            row(None, &[Work(10), Lead, Work(5)]),
            row(None, &[Work(3), Lead, Work(4)]),
        ]
    }

    /// A chain: the second row applies the first's final row.
    fn ordered() -> Vec<Row> {
        vec![
            row(None, &[Work(10), Lead, Work(5)]),
            row(None, &[Work(2), Final(0, 6), Lead, Work(1)]),
        ]
    }

    /// Row 0 promotes row 1, which lies before row 2 in signature order and is row 2's pivot.
    fn promoting() -> Vec<Row> {
        vec![
            row(None, &[Work(4), Lead, Work(6)]),
            row(Some(0), &[Final(0, 3), Lead, Work(2)]),
            row(None, &[Work(1), Final(1, 5), Lead]),
            row(None, &[Work(7), Lead, Work(1)]),
        ]
    }

    /// Independent rows overlap fully under the oracle; the cascade adds row 1's wait at its lead.
    #[test]
    fn independent_rows_overlap() {
        let rows = independent();
        assert_eq!(serial(&rows), 22);
        assert_eq!(oracle_span(&rows), 15);
        // Row 1 reaches its lead at 3, waits for row 0's at 10, ends at 14.
        assert_eq!(cascade_span(&rows), 15);
        assert_eq!(levels(&rows), vec![0, 0]);
    }

    /// An ordered row waits for its pivot's final row under every schedule.
    #[test]
    fn ordered_rows_wait_for_the_final_row() {
        let rows = ordered();
        assert_eq!(serial(&rows), 24);
        // Row 1: 2, waits for 15, +6 = 21, lead, +1 = 22.
        assert_eq!(oracle_span(&rows), 22);
        assert_eq!(cascade_span(&rows), 22);
        assert_eq!(levels(&rows), vec![0, 1]);
    }

    /// A promoted row starts at its promoter's lead and orders the rows that apply it.
    #[test]
    fn promoted_rows_start_at_the_promoters_lead() {
        let rows = promoting();
        // Row 0: lead 4, done 10. Row 1: from 4, waits for 10, +3 = 13, lead, +2 = 15.
        // Row 2: 1, waits for 15, +5 = 20, lead at 20. Row 3: 7, lead, +1 = 8; the cascade
        // holds its lead until row 2's at 20, so it ends at 21.
        assert_eq!(oracle_span(&rows), 20);
        assert_eq!(cascade_span(&rows), 21);
        assert_eq!(levels(&rows), vec![0, 1, 2, 0]);
        assert_eq!(serial(&rows), 29);
    }

    /// One worker is the serial pass: no schedule waits, so the makespan is every product.
    #[test]
    fn one_worker_is_the_serial_oracle() {
        for rows in [independent(), ordered(), promoting()] {
            let m = cascade(&rows, 1).expect("no deadlock");
            assert_eq!(m.makespan, serial(&rows));
            assert_eq!(m.idle, 0);
        }
    }

    /// As many workers as rows replay the unbounded cascade exactly.
    #[test]
    fn enough_workers_match_the_unbounded_cascade() {
        for rows in [independent(), ordered(), promoting()] {
            let m = cascade(&rows, rows.len()).expect("no deadlock");
            assert_eq!(m.makespan, cascade_span(&rows));
        }
    }

    /// Two workers that first take rows 0 and 2 do not deadlock on the promoted row 1 that row 2
    /// waits for: row 0's worker takes it when free, as the least rank available.
    #[test]
    fn a_promoted_row_is_taken_before_later_ranks() {
        let rows = promoting();
        let m = cascade(&rows, 2).expect("no deadlock");
        // W0: row 0 to 10, row 1 (spawned at 4) to 15, row 3 from 15 to 23. W1: row 2 waits on
        // row 1's final row and ends at 20.
        assert_eq!(m.makespan, 23);
        assert_eq!(m.idle, 2 * 23 - serial(&rows));
    }

    /// The trace links a promoted row to its promoter, merges reducer products and keeps only the
    /// first unowned column as the lead.
    #[test]
    fn trace_records_steps_and_promoters() {
        let mut trace: Trace<u32> = Trace::new();
        trace.start(&10, (2, 1), false);
        trace.reducer(3);
        trace.reducer(4);
        trace.unowned();
        trace.unowned();
        trace.promote(30);
        trace.end(Kind::Element);
        trace.start(&20, (1, 2), false);
        trace.earlier(0, 5);
        trace.end(Kind::Zero);
        trace.start(&30, (2, 1), true);
        trace.earlier(0, 2);
        trace.unowned();
        trace.end(Kind::Element);
        let rows = &trace.rows;
        assert_eq!(rows[0].steps, vec![Work(7), Lead]);
        assert_eq!(rows[1].steps, vec![Final(0, 5)]);
        assert_eq!(rows[1].kind, Kind::Zero);
        assert_eq!(rows[2].promoter, Some(0));
        assert_eq!(rows[2].steps, vec![Final(0, 2), Lead]);
    }

    /// The summary names the class with most products, splits its groups within the class and
    /// buckets every row by the size of its depth's group.
    #[test]
    fn summary_names_the_dominant_class() {
        let mut rows = promoting();
        rows[3].class = (0, 2);
        let s = summarize(&rows, &[1, 2]);
        assert_eq!(s.rows, 4);
        assert_eq!(s.promoted, 1);
        assert_eq!(s.dominant, (1, 1));
        assert_eq!(s.dominant_products, 21);
        assert_eq!(s.prefix, 4 + 1 + 7);
        // Depth 0 holds rows 0 and 3, a group of two; depths 1 and 2 one row each.
        assert_eq!(s.groups, [5 + 6, 10 + 8, 0, 0, 0]);
        assert_eq!(s.dominant_groups, [21, 0, 0, 0, 0]);
        assert_eq!(s.depth, 3);
        assert_eq!(s.dominant_depth, 3);
        assert_eq!(s.cascade, vec![(1, 29, 0), (2, 23, 17)]);
        assert_eq!(class_of(&[1, 0, 2, 1], 2), (1, 3));
    }
}
