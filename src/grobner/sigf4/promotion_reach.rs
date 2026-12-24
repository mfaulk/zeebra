//! #1918's count: what a promotion reaches in a batch the parallel cascade gave up
//! (`docs/research/1918-promotion-reach.md`).
//!
//! Above one worker `Engine::claim` abandons a batch in which a promoted reducer row (#961) ends
//! as an element, and the serial pass redoes every row. This module holds the two sides of one
//! such batch as plain indices, the rows the cascade left ([`Cascade`]) and the rows of the redo
//! ([`RedoRow`]), and counts from them:
//!
//! - the rows a promotion **reaches** in the redo ([`reached`], #1224's definition);
//! - the **wave** of each row ([`waves`]), whose greatest value is the batch's promotion depth;
//! - the reached set as the cascade's outcomes **foresee** it, before any redo ([`foreseen`]);
//! - the **frontier** ([`frontier`]): the targets a redo in signature order has to reduce again,
//!   known row by row as it goes;
//! - whether a target the redo did not reach ended as the cascade left it.
//!
//! The engine fills the two sides through `recorder::PromotionReach`. A batch's count goes to a
//! process-wide list: [`take`] before a run and after it. Runs in one process must not overlap.

use std::sync::{Mutex, PoisonError};

/// A column no row of interest leads.
const NONE: u32 = u32::MAX;

/// What the parallel cascade left of one target.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CascadeRow {
    /// Whether the row ended as an element.
    pub element: bool,
    /// The final row's columns, ascending: the first is its lead. Empty for a zero row.
    pub columns: Vec<u32>,
    /// The earlier targets whose final rows the cascade applied to this one.
    pub applied: Vec<u32>,
}

/// A promoted row as the cascade's outcomes show it: the walk of `Engine::reduce_promoted`,
/// carried on past the first promoted row that ends as an element.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Foreseen {
    /// The reducer row promoted.
    pub reducer: u32,
    /// The targets of smaller signature: it is reduced just before target `before`.
    pub before: u32,
    /// Its lead column, when it ends as an element.
    pub lead: Option<u32>,
}

/// One abandoned batch as the cascade left it. Everything here is known before the redo.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Cascade {
    /// The batch's columns.
    pub columns: usize,
    /// One row per target, in signature order.
    pub rows: Vec<CascadeRow>,
    /// The promoted rows the outcomes show, in signature order.
    pub foreseen: Vec<Foreseen>,
}

/// Where a row of the redo comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Source {
    /// Target `k` of the batch.
    Target(u32),
    /// A promoted reducer row, and the row of the redo whose element promoted it.
    Promoted { reducer: u32, trigger: u32 },
}

/// One row of the redo. Rows are numbered in the order the serial pass reduces them, which is
/// signature order, and `applied` and `trigger` use those numbers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RedoRow {
    pub source: Source,
    /// Its lead column, when it ends as an element.
    pub lead: Option<u32>,
    /// A target's final row is the row the cascade left, entry for entry. False for a promoted
    /// row, which the cascade never reduced.
    pub same: bool,
    /// The multiply-accumulates the serial pass spent on it.
    pub products: u64,
    /// The rows of the redo whose final rows it applied, in the order it applied them.
    pub applied: Vec<u32>,
}

impl RedoRow {
    fn promoted(&self) -> bool {
        matches!(self.source, Source::Promoted { .. })
    }
}

/// #1224's reached set: a promoted row, and any row that applies the final row of a reached row.
pub fn reached(redo: &[RedoRow]) -> Vec<bool> {
    let mut reached = vec![false; redo.len()];
    for (k, row) in redo.iter().enumerate() {
        reached[k] = row.promoted() || row.applied.iter().any(|&j| reached[j as usize]);
    }
    reached
}

/// Each row's wave. The cascade is round 0, and a row's wave is the first round after which its
/// final row can be known by a build that learns of a promoted row only from its trigger's final
/// row: 0 for a row no promotion reaches, the greatest wave among the rows it applies for a
/// reached target, and for a promoted row that or one more than its trigger's wave, whichever is
/// greater. The greatest wave of a batch is its promotion depth.
pub fn waves(redo: &[RedoRow]) -> Vec<u32> {
    let mut wave = vec![0u32; redo.len()];
    for (k, row) in redo.iter().enumerate() {
        let applied = row.applied.iter().map(|&j| wave[j as usize]).max();
        let found = match row.source {
            Source::Target(_) => 0,
            Source::Promoted { trigger, .. } => wave[trigger as usize] + 1,
        };
        wave[k] = applied.unwrap_or(0).max(found);
    }
    wave
}

/// The targets the cascade's outcomes foresee as reached, with nothing of the redo: a target
/// whose cascade row has a nonzero in the lead column of a foreseen promoted element of smaller
/// signature, and any target to which the cascade applied the row of such a target.
pub fn foreseen(cascade: &Cascade) -> Vec<bool> {
    // The least `before` among the foreseen elements that lead each column.
    let mut from = vec![NONE; cascade.columns];
    for row in &cascade.foreseen {
        if let Some(lead) = row.lead {
            let slot = &mut from[lead as usize];
            *slot = (*slot).min(row.before);
        }
    }
    let mut seen = vec![false; cascade.rows.len()];
    for (k, row) in cascade.rows.iter().enumerate() {
        seen[k] = row.columns.iter().any(|&c| from[c as usize] <= k as u32)
            || row.applied.iter().any(|&j| seen[j as usize]);
    }
    seen
}

/// The targets a redo in signature order has to reduce again, each known when its turn comes: a
/// target whose cascade row has a nonzero in the lead column of a new element of smaller
/// signature (a promoted row's, or a changed target's), or to which the cascade applied a target
/// that has since changed. A target is changed when its redo row is not its cascade row.
pub fn frontier(cascade: &Cascade, redo: &[RedoRow]) -> Vec<bool> {
    let mut fresh = vec![false; cascade.columns];
    let mut changed = vec![false; cascade.rows.len()];
    let mut dirty = vec![false; cascade.rows.len()];
    for row in redo {
        let is_new = match row.source {
            Source::Promoted { .. } => true,
            Source::Target(k) => {
                let left = &cascade.rows[k as usize];
                dirty[k as usize] = left.columns.iter().any(|&c| fresh[c as usize])
                    || left.applied.iter().any(|&j| changed[j as usize]);
                changed[k as usize] = !row.same;
                !row.same
            }
        };
        if let (true, Some(lead)) = (is_new, row.lead) {
            fresh[lead as usize] = true;
        }
    }
    dirty
}

/// Why the cascade's outcomes did not foresee a reached target: what the first reached row it
/// applied in the redo is.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Escape {
    /// A promoted row the outcomes do not show.
    UnforeseenPromotion = 0,
    /// A promoted row the outcomes show ending elsewhere: another lead, or not an element.
    MovedPromotion = 1,
    /// A target whose lead is not the lead the cascade left it.
    MovedTarget = 2,
    /// A target that itself escaped, lead unmoved.
    Inherited = 3,
    /// None of the above.
    Other = 4,
}

/// One wave's rows.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Wave {
    pub promoted: usize,
    pub promoted_elements: usize,
    pub targets: usize,
    /// The serial pass's products on the wave's rows.
    pub products: u64,
}

/// One abandoned batch, counted. A count of products is of the serial pass alone, as #1224's.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BatchCount {
    /// The batch's number in the run, its signature degree and its team: set by the engine.
    pub batch: usize,
    pub degree: u64,
    pub team: usize,
    pub reducers: usize,
    /// Targets whose cascade row a serial replay of the cascade did not reproduce: set by the
    /// engine, and 0 unless the replay that finds `CascadeRow::applied` is wrong.
    pub replay_mismatches: usize,

    pub columns: usize,
    pub targets: usize,
    pub promoted: usize,
    pub promoted_elements: usize,
    pub pass_products: u64,

    /// [`reached`]: targets, and products with the promoted rows'.
    pub reached_targets: usize,
    pub reached_products: u64,

    /// Targets whose redo row is not their cascade row, and products with the promoted rows'.
    pub changed_targets: usize,
    pub changed_products: u64,
    /// Of those, the ones the redo did not reach: the premise fails for each.
    pub changed_unreached: usize,
    /// Reached targets that ended as the cascade left them all the same.
    pub reached_unchanged: usize,

    /// [`waves`]: the greatest, and the rows of each wave from 1.
    pub depth: u32,
    pub waves: Vec<Wave>,
    /// Promoted rows by trigger: a target no promotion reaches, a reached target, a promoted row.
    pub triggers: [usize; 3],

    /// The cascade's foreseen promoted rows, and those the redo promoted with the same end.
    pub foreseen_promoted: usize,
    pub foreseen_promoted_right: usize,
    /// [`foreseen`]: targets, and products with the promoted rows'.
    pub foreseen_targets: usize,
    pub foreseen_products: u64,
    /// Reached targets not foreseen, their products, and those of them that changed.
    pub escaped: usize,
    pub escaped_products: u64,
    pub escaped_changed: usize,
    /// Escapes by [`Escape`], and the first few as (target, reason).
    pub escapes: [usize; 5],
    pub first_escapes: Vec<(u32, Escape)>,
    /// Foreseen targets the redo did not reach, and their products.
    pub over_reach: usize,
    pub over_reach_products: u64,

    /// [`frontier`]: targets, products with the promoted rows', and changed targets outside it.
    pub frontier_targets: usize,
    pub frontier_products: u64,
    pub frontier_misses: usize,

    /// Targets before the first promoted row that ends as an element, and their products.
    pub prefix_targets: usize,
    pub prefix_products: u64,
}

/// The escapes [`BatchCount::first_escapes`] lists.
const LISTED: usize = 8;

/// Counts one batch. The engine's fields of the count are left at their defaults.
pub fn count(cascade: &Cascade, redo: &[RedoRow]) -> BatchCount {
    let reach = reached(redo);
    let wave = waves(redo);
    let seen = foreseen(cascade);
    let dirty = frontier(cascade, redo);
    let mut count = BatchCount {
        columns: cascade.columns,
        targets: cascade.rows.len(),
        foreseen_promoted: cascade.foreseen.len(),
        depth: wave.iter().copied().max().unwrap_or(0),
        ..BatchCount::default()
    };
    count.waves = vec![Wave::default(); count.depth as usize];
    let foreseen_lead = |reducer: u32| {
        cascade
            .foreseen
            .iter()
            .find(|f| f.reducer == reducer)
            .map(|f| f.lead)
    };
    let mut in_prefix = true;
    for (k, row) in redo.iter().enumerate() {
        count.pass_products += row.products;
        if wave[k] > 0 {
            let w = &mut count.waves[wave[k] as usize - 1];
            w.products += row.products;
            match row.source {
                Source::Target(_) => w.targets += 1,
                Source::Promoted { .. } => {
                    w.promoted += 1;
                    w.promoted_elements += usize::from(row.lead.is_some());
                }
            }
        }
        let t = match row.source {
            Source::Target(t) => t as usize,
            Source::Promoted { reducer, trigger } => {
                count.promoted += 1;
                count.promoted_elements += usize::from(row.lead.is_some());
                count.reached_products += row.products;
                count.changed_products += row.products;
                count.foreseen_products += row.products;
                count.frontier_products += row.products;
                count.foreseen_promoted_right +=
                    usize::from(foreseen_lead(reducer) == Some(row.lead));
                let by = &redo[trigger as usize];
                count.triggers[match (by.promoted(), reach[trigger as usize]) {
                    (true, _) => 2,
                    (false, true) => 1,
                    (false, false) => 0,
                }] += 1;
                in_prefix &= row.lead.is_none();
                continue;
            }
        };
        if in_prefix {
            count.prefix_targets += 1;
            count.prefix_products += row.products;
        }
        if !row.same {
            count.changed_targets += 1;
            count.changed_products += row.products;
        }
        count.frontier_misses += usize::from(!row.same && !dirty[t]);
        if dirty[t] {
            count.frontier_targets += 1;
            count.frontier_products += row.products;
        }
        if seen[t] {
            count.foreseen_targets += 1;
            count.foreseen_products += row.products;
        }
        if !reach[k] {
            count.changed_unreached += usize::from(!row.same);
            if seen[t] {
                count.over_reach += 1;
                count.over_reach_products += row.products;
            }
            continue;
        }
        count.reached_targets += 1;
        count.reached_products += row.products;
        count.reached_unchanged += usize::from(row.same);
        if seen[t] {
            continue;
        }
        count.escaped += 1;
        count.escaped_products += row.products;
        count.escaped_changed += usize::from(!row.same);
        let first = row.applied.iter().find(|&&j| reach[j as usize]);
        let by = &redo[*first.expect("a reached target applies a reached row") as usize];
        let reason = match by.source {
            Source::Promoted { reducer, .. } => match foreseen_lead(reducer) {
                None => Escape::UnforeseenPromotion,
                Some(lead) if lead != by.lead => Escape::MovedPromotion,
                Some(_) => Escape::Other,
            },
            Source::Target(j) => {
                let j = j as usize;
                let left = &cascade.rows[j];
                let lead_left = left.columns.first().copied().filter(|_| left.element);
                if lead_left != by.lead {
                    Escape::MovedTarget
                } else if !seen[j] {
                    Escape::Inherited
                } else {
                    Escape::Other
                }
            }
        };
        count.escapes[reason as usize] += 1;
        if count.first_escapes.len() < LISTED {
            count.first_escapes.push((t as u32, reason));
        }
    }
    count
}

static COUNTS: Mutex<Vec<BatchCount>> = Mutex::new(Vec::new());

/// Adds one batch's count to the process-wide list.
pub(super) fn record(count: BatchCount) {
    COUNTS
        .lock()
        .unwrap_or_else(PoisonError::into_inner)
        .push(count);
}

/// The batches counted since the last call, in the order the run abandoned them.
pub fn take() -> Vec<BatchCount> {
    std::mem::take(&mut *COUNTS.lock().unwrap_or_else(PoisonError::into_inner))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn target(k: u32, lead: Option<u32>, same: bool, products: u64, applied: &[u32]) -> RedoRow {
        RedoRow {
            source: Source::Target(k),
            lead,
            same,
            products,
            applied: applied.to_vec(),
        }
    }

    fn promoted(
        reducer: u32,
        trigger: u32,
        lead: Option<u32>,
        products: u64,
        applied: &[u32],
    ) -> RedoRow {
        RedoRow {
            source: Source::Promoted { reducer, trigger },
            lead,
            same: false,
            products,
            applied: applied.to_vec(),
        }
    }

    fn left(element: bool, columns: &[u32], applied: &[u32]) -> CascadeRow {
        CascadeRow {
            element,
            columns: columns.to_vec(),
            applied: applied.to_vec(),
        }
    }

    /// Five targets: the second has a nonzero in column 7 and the fourth applied the second.
    fn five_targets(foreseen: Vec<Foreseen>) -> Cascade {
        Cascade {
            columns: 13,
            rows: vec![
                left(true, &[5, 9], &[]),
                left(true, &[6, 7], &[0]),
                left(true, &[8, 10], &[]),
                left(false, &[], &[1]),
                left(true, &[12], &[2]),
            ],
            foreseen,
        }
    }

    /// A promoted row is reached, and so is a row that applies a reached row's final row; a
    /// promoted row comes a wave after its trigger, and a reached row no earlier than what it
    /// applies.
    #[test]
    fn test_reach_and_waves_follow_applications_and_triggers() {
        let redo = [
            target(0, Some(5), true, 1, &[]),
            target(1, Some(6), true, 1, &[0]),
            promoted(9, 0, Some(7), 1, &[0]),
            target(2, Some(8), false, 1, &[2]),
            promoted(4, 3, Some(11), 1, &[]),
            target(3, None, true, 1, &[1]),
            target(4, Some(12), false, 1, &[4, 1]),
            promoted(6, 4, None, 1, &[]),
        ];
        assert_eq!(
            reached(&redo),
            [false, false, true, true, true, false, true, true]
        );
        assert_eq!(waves(&redo), [0, 0, 1, 1, 2, 0, 2, 3]);
    }

    /// A promoted row that applies a later wave's row waits for it, whatever its trigger.
    #[test]
    fn test_a_promoted_row_waits_for_the_rows_it_applies() {
        let redo = [
            target(0, Some(1), true, 1, &[]),
            promoted(7, 0, Some(2), 1, &[]),
            promoted(8, 1, Some(3), 1, &[]),
            target(1, Some(4), true, 1, &[]),
            promoted(9, 3, Some(5), 1, &[2]),
        ];
        assert_eq!(waves(&redo), [0, 1, 2, 0, 2]);
    }

    /// The outcomes foresee a target with a nonzero in a foreseen promoted element's lead column,
    /// if its signature is larger, and the targets the cascade reduced by it.
    #[test]
    fn test_foreseen_is_seeded_by_lead_columns_and_closed_under_applications() {
        let element = |before| Foreseen {
            reducer: 9,
            before,
            lead: Some(7),
        };
        assert_eq!(
            foreseen(&five_targets(vec![element(1)])),
            [false, true, false, true, false]
        );
        // The promoted row comes after the target with the nonzero: nothing is foreseen.
        assert_eq!(foreseen(&five_targets(vec![element(2)])), [false; 5]);
        // A promoted row that is no element is no pivot.
        let zero = Foreseen {
            reducer: 9,
            before: 1,
            lead: None,
        };
        assert_eq!(foreseen(&five_targets(vec![zero])), [false; 5]);
    }

    /// The frontier follows the redo: a changed target's new lead and a promoted element's lead
    /// make later targets dirty, and so does a changed target the cascade applied; a dirty target
    /// that ends the same passes nothing on.
    #[test]
    fn test_the_frontier_follows_new_leads_and_changed_rows() {
        let cascade = five_targets(Vec::new());
        let redo = [
            target(0, Some(5), true, 1, &[]),
            promoted(9, 0, Some(7), 1, &[0]),
            target(1, Some(10), false, 1, &[1]),
            target(2, Some(8), true, 1, &[2]),
            target(3, None, false, 1, &[2]),
            target(4, Some(12), true, 1, &[3]),
        ];
        assert_eq!(frontier(&cascade, &redo), [false, true, true, true, false]);
    }

    /// One batch counted whole: the reached set against the foreseen one, the escapes and why,
    /// the products of each set, and the prefix before the first promoted element.
    #[test]
    fn test_a_batch_is_counted_against_what_its_cascade_foresaw() {
        let cascade = five_targets(vec![Foreseen {
            reducer: 9,
            before: 1,
            lead: Some(7),
        }]);
        let redo = [
            target(0, Some(5), true, 10, &[]),
            promoted(9, 0, Some(7), 20, &[0]),
            target(1, Some(10), false, 30, &[1]),
            target(2, Some(8), true, 40, &[2]),
            target(3, None, false, 50, &[2]),
            target(4, Some(12), true, 60, &[3]),
        ];
        let c = count(&cascade, &redo);
        assert_eq!((c.columns, c.targets, c.promoted), (13, 5, 1));
        assert_eq!((c.promoted_elements, c.pass_products), (1, 210));
        assert_eq!((c.reached_targets, c.reached_products), (4, 200));
        assert_eq!((c.changed_targets, c.changed_unreached), (2, 0));
        assert_eq!((c.changed_products, c.reached_unchanged), (100, 2));
        assert_eq!(c.depth, 1);
        let wave = Wave {
            promoted: 1,
            promoted_elements: 1,
            targets: 4,
            products: 200,
        };
        assert_eq!(c.waves, [wave]);
        assert_eq!(c.triggers, [1, 0, 0]);
        assert_eq!((c.foreseen_promoted, c.foreseen_promoted_right), (1, 1));
        assert_eq!((c.foreseen_targets, c.foreseen_products), (2, 100));
        // Target 2 applies target 1, whose lead moved from 6 to 10; target 4 applies target 2.
        assert_eq!(
            (c.escaped, c.escaped_products, c.escaped_changed),
            (2, 100, 0)
        );
        assert_eq!(c.escapes, [0, 0, 1, 1, 0]);
        assert_eq!(
            c.first_escapes,
            [(2, Escape::MovedTarget), (4, Escape::Inherited)]
        );
        assert_eq!((c.over_reach, c.over_reach_products), (0, 0));
        assert_eq!((c.frontier_targets, c.frontier_products), (3, 140));
        assert_eq!(c.frontier_misses, 0);
        assert_eq!((c.prefix_targets, c.prefix_products), (1, 10));
    }

    /// An escape through a promoted row: one the outcomes show with another lead, and one they
    /// do not show at all, promoted by a reached target.
    #[test]
    fn test_escapes_through_promoted_rows_are_named() {
        let cascade = Cascade {
            columns: 10,
            rows: vec![
                left(true, &[3], &[]),
                left(true, &[4, 6], &[]),
                left(true, &[5, 8], &[]),
            ],
            foreseen: vec![Foreseen {
                reducer: 2,
                before: 1,
                lead: Some(7),
            }],
        };
        let redo = [
            target(0, Some(3), true, 1, &[]),
            promoted(2, 0, Some(6), 1, &[]),
            target(1, Some(9), false, 1, &[1]),
            promoted(3, 2, Some(8), 1, &[]),
            target(2, None, false, 1, &[3]),
        ];
        let c = count(&cascade, &redo);
        assert_eq!((c.reached_targets, c.foreseen_targets), (2, 0));
        assert_eq!((c.escaped, c.escaped_changed), (2, 2));
        assert_eq!(c.escapes, [1, 1, 0, 0, 0]);
        assert_eq!(
            c.first_escapes,
            [
                (1, Escape::MovedPromotion),
                (2, Escape::UnforeseenPromotion)
            ]
        );
        assert_eq!((c.foreseen_promoted, c.foreseen_promoted_right), (1, 0));
        assert_eq!(c.depth, 2);
        assert_eq!(c.triggers, [1, 1, 0]);
        assert_eq!((c.frontier_targets, c.frontier_misses), (2, 0));
        // Nothing comes before the first promoted element but target 0.
        assert_eq!(c.prefix_targets, 1);
    }

    /// A target the redo did not reach that differs from its cascade row is counted against the
    /// premise, and against the frontier when the frontier missed it too.
    #[test]
    fn test_a_changed_row_nothing_reached_is_counted() {
        let cascade = Cascade {
            columns: 4,
            rows: vec![left(true, &[1], &[]), left(true, &[2], &[])],
            foreseen: Vec::new(),
        };
        let redo = [
            target(0, Some(1), true, 1, &[]),
            promoted(5, 0, None, 1, &[]),
            target(1, Some(3), false, 1, &[]),
        ];
        let c = count(&cascade, &redo);
        assert_eq!((c.changed_targets, c.changed_unreached), (1, 1));
        assert_eq!((c.frontier_targets, c.frontier_misses), (0, 1));
        // The promoted row ended zero, so every target is in the prefix.
        assert_eq!(c.prefix_targets, 2);
    }
}
