//! #1637's count: what the parallel cascade wastes on a batch it abandons at a promotion.
//!
//! The cascade (`Engine::claim`) reduces a batch's targets on the team with the target set fixed.
//! When the serial pass would promote a reducer row to a target (#961), the cascade's rows are
//! dropped and the serial pass redoes the batch whole. The cascade does not stop at the promoting
//! row: it has finished every target before the promotion is found.
//!
//! For each such batch the census keeps the cascade's outcomes, lets the serial pass run, and
//! sorts the targets by what the promotions did to them:
//!
//! - **settled**: up to the first promoting row, itself included. The cascade's outcomes there
//!   are the serial pass's by construction (`Engine::claim`).
//! - **below**: after it, with a signature below every promoted row's. A promoted row can be a
//!   pivot only for a larger signature, so these rows are out of every promotion's reach.
//! - **equal**: above some promoted row's signature, and the cascade's outcome is the serial
//!   pass's all the same.
//! - **changed**: the serial pass's outcome differs.
//!
//! Products are the cascade's own on each class. They are in no engine counter: a batch's
//! products are counted when it settles, and an abandoned attempt never does.

use super::claim::Kind;

/// One target's outcome: how it ended, its row in field form, and the products it cost.
pub(super) type Outcome<F> = (Kind, Vec<(u32, F)>, u64);

/// One row the serial pass reduced, in its order.
pub(super) struct Redone<F> {
    /// A target of the batch as built, and not a promoted reducer row.
    pub(super) original: bool,
    pub(super) outcome: Outcome<F>,
}

/// A promotion the serial pass made.
#[derive(Clone, Copy, Debug)]
pub(super) struct Promotion {
    /// The promoting row's place among the rows the serial pass reduced.
    pub(super) by: usize,
    /// How many targets of the batch as built have a signature below the promoted row's.
    pub(super) below: usize,
}

/// A count of targets and the cascade's products on them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Class {
    pub targets: usize,
    pub products: u64,
}

/// One batch the cascade finished and the engine abandoned.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AbandonedBatch {
    /// The batch's number in the run, from 0.
    pub batch: usize,
    pub targets: usize,
    pub reducers: usize,
    pub columns: usize,
    /// Promotions the serial pass made.
    pub promotions: usize,
    pub settled: Class,
    pub below: Class,
    pub equal: Class,
    pub changed: Class,
    /// Targets counted `settled` or `below` whose outcomes differ. The arguments above say there
    /// are none.
    pub settled_changed: usize,
    pub below_changed: usize,
    /// The serial pass's products on the targets, its share of the reducer-block pass included.
    pub redone_products: u64,
    /// The part of it on the `changed` targets: what redoing only those would have cost.
    pub changed_redone_products: u64,
    /// The serial pass's products on the promoted rows.
    pub promoted_products: u64,
    /// Promoted rows that ended as basis elements, and so as pivots for the rows after them.
    pub promoted_elements: usize,
    /// Promoted rows that ended singular. The rest reduced to zero.
    pub promoted_singular: usize,
}

impl AbandonedBatch {
    /// The cascade's products on the whole batch.
    pub fn cascade_products(&self) -> u64 {
        self.settled.products + self.below.products + self.equal.products + self.changed.products
    }
}

/// Sorts the targets of an abandoned batch. `cascade` holds the cascade's outcome for each
/// target in signature order, `redone` the rows the serial pass reduced in its order, and
/// `promotions` its promotions in the order it made them, of which there is at least one.
pub(super) fn compare<F: PartialEq>(
    (batch, reducers, columns): (usize, usize, usize),
    cascade: &[Outcome<F>],
    redone: &[Redone<F>],
    promotions: &[Promotion],
) -> AbandonedBatch {
    // No promoted row comes before the first promoting row, so its place is its target's.
    let settled = promotions[0].by + 1;
    let reach = promotions.iter().map(|p| p.below).min().expect("one");
    let mut record = AbandonedBatch {
        batch,
        targets: cascade.len(),
        reducers,
        columns,
        promotions: promotions.len(),
        ..AbandonedBatch::default()
    };
    let originals = redone.iter().filter(|row| row.original);
    for (i, (attempt, row)) in cascade.iter().zip(originals).enumerate() {
        record.redone_products += row.outcome.2;
        let same = attempt.0 == row.outcome.0 && attempt.1 == row.outcome.1;
        let class = if i < settled {
            record.settled_changed += usize::from(!same);
            &mut record.settled
        } else if i < reach {
            record.below_changed += usize::from(!same);
            &mut record.below
        } else if same {
            &mut record.equal
        } else {
            record.changed_redone_products += row.outcome.2;
            &mut record.changed
        };
        class.targets += 1;
        class.products += attempt.2;
    }
    for row in redone.iter().filter(|row| !row.original) {
        record.promoted_products += row.outcome.2;
        record.promoted_elements += usize::from(row.outcome.0 == Kind::Element);
        record.promoted_singular += usize::from(row.outcome.0 == Kind::Singular);
    }
    record
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::eco,
            sigf4::{sig_f4_reported, SigF4Options},
        },
        MonomialOrder,
    };

    fn row(kind: Kind, lead: u32, products: u64) -> Outcome<u32> {
        (kind, vec![(lead, 1), (lead + 9, 7)], products)
    }

    /// Six targets; the second promotes a row that lands after the fourth, and that promoted row
    /// promotes another after the fifth. Targets 0–1 are settled, 2–3 below, 4 equal though above
    /// the first promoted row, 5 changed.
    #[test]
    fn test_targets_are_sorted_by_what_the_promotions_reach() {
        let cascade: Vec<Outcome<u32>> = (0..6)
            .map(|i| row(Kind::Element, i, 10 * (u64::from(i) + 1)))
            .collect();
        let original = |i: u32, products| Redone {
            original: true,
            outcome: row(Kind::Element, i, products),
        };
        let promoted = |lead, products| Redone {
            original: false,
            outcome: row(Kind::Element, lead, products),
        };
        let redone = vec![
            original(0, 1),
            original(1, 2),
            original(2, 3),
            original(3, 4),
            promoted(50, 100),
            original(4, 5),
            promoted(60, 200),
            Redone {
                original: true,
                outcome: row(Kind::Zero, 5, 6),
            },
        ];
        let promotions = [Promotion { by: 1, below: 4 }, Promotion { by: 4, below: 5 }];
        let record = compare((3, 40, 90), &cascade, &redone, &promotions);
        let class = |targets, products| Class { targets, products };
        let expected = AbandonedBatch {
            batch: 3,
            targets: 6,
            reducers: 40,
            columns: 90,
            promotions: 2,
            settled: class(2, 30),
            below: class(2, 70),
            equal: class(1, 50),
            changed: class(1, 60),
            settled_changed: 0,
            below_changed: 0,
            redone_products: 21,
            changed_redone_products: 6,
            promoted_products: 300,
            promoted_elements: 2,
            promoted_singular: 0,
        };
        assert_eq!(record, expected);
        assert_eq!(record.cascade_products(), 210);
    }

    /// A target counted below that the serial pass ends differently is reported, not hidden.
    #[test]
    fn test_a_changed_row_below_every_promotion_is_reported() {
        let cascade = vec![row(Kind::Element, 0, 1), row(Kind::Element, 1, 1)];
        let redone = vec![
            Redone {
                original: true,
                outcome: row(Kind::Element, 0, 1),
            },
            Redone {
                original: true,
                outcome: row(Kind::Singular, 1, 1),
            },
            Redone {
                original: false,
                outcome: row(Kind::Zero, 7, 1),
            },
        ];
        let record = compare(
            (0, 1, 1),
            &cascade,
            &redone,
            &[Promotion { by: 0, below: 2 }],
        );
        assert_eq!((record.below.targets, record.below_changed), (1, 1));
    }

    /// On Eco-7 with the cascade on, the census has a batch for every promotion fallback, each
    /// with every target in one class and none changed below the promotions' reach, and the basis
    /// is the serial engine's. Without the cascade nothing is abandoned.
    #[test]
    fn test_the_census_holds_every_abandoned_batch() {
        let system = eco::<7, Zp32003>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (serial, statistics) = sig_f4_reported(&system, order, &SigF4Options::default());
        assert!(statistics.abandoned.is_empty());
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                // Compare only promotions from abandoned batches with the promotion total.
                keep_cascade: false,
                ..(SigF4Options::default()).tuning
            },
            workers: 3,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        let (basis, statistics) = sig_f4_reported(&system, order, &options);
        assert_eq!(basis.unwrap(), serial.unwrap());
        assert!(statistics.claim_promotion_fallbacks > 0);
        assert_eq!(
            statistics.abandoned.len(),
            statistics.claim_promotion_fallbacks
        );
        let promotions: usize = statistics.abandoned.iter().map(|b| b.promotions).sum();
        assert_eq!(promotions, statistics.promoted_reducers);
        for batch in &statistics.abandoned {
            let classes = [batch.settled, batch.below, batch.equal, batch.changed];
            assert_eq!(
                classes.iter().map(|c| c.targets).sum::<usize>(),
                batch.targets
            );
            assert!(batch.settled.targets >= 1 && batch.promotions >= 1);
            assert_eq!((batch.settled_changed, batch.below_changed), (0, 0));
            assert!(batch.promoted_elements + batch.promoted_singular <= batch.promotions);
            assert!(batch.batch < statistics.batches);
        }
    }
}
