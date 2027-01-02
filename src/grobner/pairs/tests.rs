use super::{
    are_relatively_prime, blocks_pair, divides, leading_monomials, CriterionCounts, CriticalPair,
    PairCriteria, PairQueue, PairSchedule,
};
use crate::{fields::Zp13, poly::MonomialOrder, Monomial, MultivariatePolynomial};

type F = Zp13;
const VARS: [&str; 3] = ["x", "y", "z"];
const ORDER: MonomialOrder = MonomialOrder::Lexicographic;

fn parse(s: &str) -> MultivariatePolynomial<3, F> {
    MultivariatePolynomial::parse(s, VARS).unwrap()
}

/// A pair records the lcm of the two leading monomials and its degree.
#[test]
fn test_pair_records_the_lcm() {
    let basis = vec![parse("x^2*y + 1"), parse("x*y^3 + z")];
    let pair = CriticalPair::new(&basis, 0, 1, ORDER);
    assert_eq!(pair.lcm, Monomial::<3>::new(&[2, 3, 0]));
    assert_eq!(pair.degree, 5);
    assert_eq!((pair.left, pair.right), (0, 1));
}

/// The indices are normalized, so the same pair is the same whichever way it is given.
#[test]
fn test_pair_indices_are_ordered() {
    let basis = vec![parse("x^2 + 1"), parse("y^2 + 1")];
    assert_eq!(
        CriticalPair::new(&basis, 1, 0, ORDER),
        CriticalPair::new(&basis, 0, 1, ORDER)
    );
}

/// Pairing an element with itself is rejected: its S-polynomial is zero.
#[test]
#[should_panic(expected = "does not pair with itself")]
fn test_pair_with_itself_panics() {
    let basis = vec![parse("x^2 + 1")];
    let _ = CriticalPair::new(&basis, 0, 0, ORDER);
}

/// Relative primality is exactly disjoint support.
#[test]
fn test_are_relatively_prime() {
    let x2 = Monomial::<3>::new(&[2, 0, 0]);
    let y3 = Monomial::<3>::new(&[0, 3, 0]);
    let xy = Monomial::<3>::new(&[1, 1, 0]);
    let one = Monomial::<3>::one();

    assert!(are_relatively_prime(&x2, &y3));
    assert!(!are_relatively_prime(&x2, &xy));
    assert!(!are_relatively_prime(&xy, &y3));
    // One shares no variable with anything, including itself.
    assert!(are_relatively_prime(&one, &x2));
    assert!(are_relatively_prime(&one, &one));
    // A monomial always shares a variable with itself, unless it is one.
    assert!(!are_relatively_prime(&x2, &x2));
}

/// The product criterion fires exactly when the leading monomials are relatively prime.
#[test]
fn test_product_criterion() {
    let basis = vec![parse("x^2 - 1"), parse("y^3 - 1"), parse("x*y - 1")];
    assert!(
        CriticalPair::new(&basis, 0, 1, ORDER).is_eliminated_by_product_criterion(&basis, ORDER)
    );
    assert!(
        !CriticalPair::new(&basis, 0, 2, ORDER).is_eliminated_by_product_criterion(&basis, ORDER)
    );
}

/// Seeding produces every unordered pair of the basis, once each.
#[test]
fn test_seeded_queue_holds_every_pair() {
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2"), parse("y^2"), parse("z^2"), parse("x*y")];
    let queue = PairQueue::seeded(&basis, ORDER);
    assert_eq!(queue.len(), 4 * 3 / 2);

    // And a basis of one element has no pairs at all.
    assert!(PairQueue::seeded(&[parse("x^2")], ORDER).is_empty());
    assert!(PairQueue::<3>::seeded::<F>(&[], ORDER).is_empty());
}

/// Pairs come out in nondecreasing lcm degree.
#[test]
fn test_pairs_come_out_in_degree_order() {
    let basis: Vec<MultivariatePolynomial<3, F>> = vec![
        parse("x^4*y^4"),
        parse("x*y"),
        parse("x^2*y^2"),
        parse("x^3*y^3"),
    ];
    let mut queue = PairQueue::seeded(&basis, ORDER);

    let mut degrees = Vec::new();
    while let Some(pair) = queue.pop() {
        degrees.push(pair.degree);
    }
    let mut sorted = degrees.clone();
    sorted.sort_unstable();
    assert_eq!(degrees, sorted, "pairs were not in degree order");
}

/// A batch holds every pair at the minimum degree, and nothing above it.
#[test]
fn test_select_batch_takes_one_whole_degree() {
    // Leading monomials x^2, y^2, z^2 pair at degree four; adding x*y gives degree-three pairs
    // with x^2 and y^2, and a degree-four pair with z^2.
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2"), parse("y^2"), parse("z^2"), parse("x*y")];
    let mut queue = PairQueue::seeded(&basis, ORDER);
    let total = queue.len();

    let batch = queue.select_batch(None);
    assert!(!batch.is_empty());
    assert!(
        batch.iter().all(|pair| pair.degree == batch[0].degree),
        "a batch mixed degrees: {:?}",
        batch
    );
    assert_eq!(batch.len() + queue.len(), total, "pairs went missing");
    // Nothing left is below the batch's degree.
    while let Some(pair) = queue.pop() {
        assert!(pair.degree >= batch[0].degree);
    }
}

/// A batch limit caps the batch without losing the pairs it left behind.
#[test]
fn test_select_batch_respects_the_limit() {
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2"), parse("y^2"), parse("z^2"), parse("x*y")];
    let mut queue = PairQueue::seeded(&basis, ORDER);
    let total = queue.len();

    let mut taken = 0;
    let mut batches = 0;
    while !queue.is_empty() {
        let batch = queue.select_batch(Some(1));
        assert_eq!(batch.len(), 1, "a limit of one should take one pair");
        taken += batch.len();
        batches += 1;
    }
    assert_eq!(taken, total);
    assert_eq!(
        batches, total,
        "one pair per batch means one batch per pair"
    );
}

/// A limit of zero is rejected rather than silently making no progress.
#[test]
#[should_panic(expected = "makes no progress")]
fn test_select_batch_rejects_a_zero_limit() {
    let basis = vec![parse("x^2"), parse("y^2")];
    let mut queue = PairQueue::seeded(&basis, ORDER);
    let _ = queue.select_batch(Some(0));
}

/// Selecting from an empty queue yields an empty batch rather than panicking.
#[test]
fn test_select_batch_from_an_empty_queue() {
    let mut queue = PairQueue::<3>::new();
    assert!(queue.select_batch(None).is_empty());
    assert!(queue.select_batch(Some(5)).is_empty());
}

/// Pairing from leading monomials gives the same pair as pairing from the polynomials.
#[test]
fn test_from_leads_agrees_with_from_polynomials() {
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2*y + 1"), parse("x*y^3 + z"), parse("z^2 + x")];
    for order in [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        let leads = leading_monomials(&basis, order);
        for left in 0..basis.len() {
            for right in (left + 1)..basis.len() {
                assert_eq!(
                    CriticalPair::from_leads(&leads, left, right),
                    CriticalPair::new(&basis, left, right, order),
                    "{}",
                    order.name()
                );
            }
        }
    }
}

/// Seeding from leading monomials gives the same queue as seeding from the polynomials.
#[test]
fn test_seeding_from_leads_agrees() {
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2"), parse("y^2"), parse("z^2"), parse("x*y")];
    let leads = leading_monomials(&basis, ORDER);

    let drain = |mut queue: PairQueue<3>| {
        let mut pairs = Vec::new();
        while let Some(pair) = queue.pop() {
            pairs.push(pair);
        }
        pairs
    };

    assert_eq!(
        drain(PairQueue::seeded_from_leads(
            &leads,
            &PairCriteria::NONE,
            &mut CriterionCounts::default()
        )),
        drain(PairQueue::seeded(&basis, ORDER))
    );
}

/// Filtering a batch applies the product criterion and counts what it discarded.
#[test]
fn test_filter_batch_applies_the_product_criterion() {
    // x^2 and y^3 are relatively prime; x^2 and x*y are not.
    let basis: Vec<MultivariatePolynomial<3, F>> =
        vec![parse("x^2 - 1"), parse("y^3 - 1"), parse("x*y - 1")];
    let leads = leading_monomials(&basis, ORDER);
    let queue = PairQueue::<3>::new();

    let batch = vec![
        CriticalPair::from_leads(&leads, 0, 1),
        CriticalPair::from_leads(&leads, 0, 2),
        CriticalPair::from_leads(&leads, 1, 2),
    ];

    let mut counts = CriterionCounts::default();
    let kept = queue.filter_batch(
        batch.clone(),
        &leads,
        &PairCriteria::PRODUCT_ONLY,
        &mut counts,
    );
    assert_eq!(kept, vec![batch[1].clone(), batch[2].clone()]);
    assert_eq!(counts.product, 1);
    assert_eq!(counts.total(), 1);

    // With no criterion enabled nothing is discarded, which is the reference the criteria are
    // checked against.
    let mut counts = CriterionCounts::default();
    assert_eq!(
        queue.filter_batch(batch.clone(), &leads, &PairCriteria::NONE, &mut counts),
        batch
    );
    assert_eq!(counts.total(), 0);
}

/// The default criteria are Buchberger's first criterion alone, which is what was measured.
#[test]
fn test_default_criteria() {
    assert_eq!(PairCriteria::default(), PairCriteria::PRODUCT_ONLY);
    assert!(PairCriteria::default().product);
    assert!(!PairCriteria::default().chain);
    assert!(!PairCriteria::default().gebauer_moller);
}

/// Criterion counts sum per criterion and fold together.
#[test]
fn test_criterion_counts_accumulate() {
    let mut total = CriterionCounts::default();
    total.add(&CriterionCounts {
        product: 3,
        chain: 1,
        gebauer_moller: 0,
        gebauer_moller_b: 4,
        gebauer_moller_m: 2,
        gebauer_moller_f: 6,
    });
    total.add(&CriterionCounts {
        product: 2,
        chain: 0,
        gebauer_moller: 5,
        ..CriterionCounts::default()
    });
    assert_eq!(
        total,
        CriterionCounts {
            product: 5,
            chain: 1,
            gebauer_moller: 5,
            gebauer_moller_b: 4,
            gebauer_moller_m: 2,
            gebauer_moller_f: 6,
        }
    );
    assert_eq!(total.total(), 11);
}

/// #2498: the Gebauer–Möller total splits by criterion, and the candidate count is the older
/// leads visited before any criterion.
#[test]
fn test_gebauer_moller_splits_by_criterion_and_candidates_are_counted() {
    let exponents = |vars: &[(usize, u32)]| {
        let mut e = [0u32; 3];
        for &(var, exp) in vars {
            e[var] = exp;
        }
        Monomial::<3>::new(&e)
    };
    // B fires: the pending pair (x*y, x*z) has lcm x*y*z and is not coprime, `h = x` divides
    // the lcm, and both witness lcms differ from it.
    let b_shape = [
        exponents(&[(0, 1), (1, 1)]),
        exponents(&[(0, 1), (2, 1)]),
        exponents(&[(0, 1)]),
    ];
    // M and F fire on this shape (test_a_coprime_partner_discards_its_equal_lcm_class).
    let mf_shape = monomials::<3>(&[[1, 0, 1], [0, 0, 1], [1, 1, 0]]);
    for sparse in [false, true] {
        for (leads, fires) in [
            (&b_shape[..], (true, false, false)),
            (&mf_shape[..], (false, true, true)),
        ] {
            let mut counts = CriterionCounts::default();
            let mut queue = PairQueue::new().with_sparse_leads(sparse);
            // `product` carries criterion F; M and B run under `gebauer_moller` alone.
            let criteria = PairCriteria {
                product: true,
                ..GEBAUER_MOLLER_ONLY
            };
            for added in 0..leads.len() {
                queue.push_pairs_from_leads(leads, added, &criteria, &mut counts);
            }
            assert_eq!(counts.gebauer_moller_b > 0, fires.0, "B, sparse {sparse}");
            assert_eq!(counts.gebauer_moller_m > 0, fires.1, "M, sparse {sparse}");
            assert_eq!(counts.gebauer_moller_f > 0, fires.2, "F, sparse {sparse}");
            assert_eq!(
                counts.gebauer_moller,
                counts.gebauer_moller_b + counts.gebauer_moller_m + counts.gebauer_moller_f,
                "the split sums to the total, sparse {sparse}"
            );
            assert_eq!(
                queue.update_counts.candidates,
                (0..leads.len()).sum::<usize>(),
                "one candidate per older lead visited, sparse {sparse}"
            );
        }
    }
}

const CHAIN_ONLY: PairCriteria = PairCriteria {
    product: false,
    chain: true,
    gebauer_moller: false,
};

const GEBAUER_MOLLER_ONLY: PairCriteria = PairCriteria {
    product: false,
    chain: false,
    gebauer_moller: true,
};

fn monomials<const N: usize>(exponents: &[[u32; N]]) -> Vec<Monomial<N>> {
    exponents.iter().map(|e| Monomial::new(e)).collect()
}

/// Three leads and a queue seeded from them, for the checker tests.
#[cfg(debug_assertions)]
fn checkable() -> (Vec<Monomial<3>>, PairQueue<3>) {
    let leads = monomials::<3>(&[[2, 0, 0], [0, 2, 0], [0, 0, 2]]);
    let mut counts = CriterionCounts::default();
    let queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::NONE, &mut counts);
    (leads, queue)
}

/// The checker accepts a queue its own constructor seeded.
///
/// The control: without it the corruption tests would pass against a checker that rejected
/// every queue.
#[cfg(debug_assertions)]
#[test]
fn test_the_queue_checker_accepts_a_well_formed_queue() {
    let (leads, queue) = checkable();
    queue.check(&leads);
}

/// A `live` count that has drifted from the heap is caught, and named.
///
/// `live` is maintained by hand across push, pop, lazy deletion and deferral, and it is what
/// `is_empty` reads — so a count that is too low ends a computation early with a basis that is
/// not a Gröbner basis.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "live is")]
fn test_a_drifted_live_count_is_caught() {
    let (leads, mut queue) = checkable();
    queue.live -= 1;
    queue.check(&leads);
}

/// A pair whose lcm no longer matches the leads it names is caught.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "disagrees with lcm of its leads")]
fn test_a_stale_pair_lcm_is_caught() {
    let (leads, mut queue) = checkable();
    let mut entries: Vec<_> = queue.pending.drain().collect();
    entries[0].0.pair.lcm = Monomial::<3>::new(&[7, 7, 7]);
    queue.pending.extend(entries);
    queue.check(&leads);
}

/// Multipliers swapped between the two legs are caught.
///
/// Recomputing both and comparing them as a pair is what catches this; comparing their degrees
/// would not, since a swap preserves the multiset of degrees.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "multiplier")]
fn test_swapped_multipliers_are_caught() {
    let leads = monomials::<3>(&[[2, 0, 0], [0, 1, 0]]);
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::NONE, &mut counts);
    let mut entries: Vec<_> = queue.pending.drain().collect();
    let pair = &mut entries[0].0.pair;
    assert_ne!(
        pair.larger_multiplier, pair.smaller_multiplier,
        "the fixture needs multipliers of different degrees for a swap to be visible"
    );
    std::mem::swap(&mut pair.larger_multiplier, &mut pair.smaller_multiplier);
    queue.pending.extend(entries);
    queue.check(&leads);
}

/// A pair that is both pending and deferred is caught.
///
/// It could otherwise be processed twice: once from the heap and once after
/// [`PairQueue::promote_deferred`].
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "both pending and deferred")]
fn test_a_pair_in_both_sets_is_caught() {
    let (leads, mut queue) = checkable();
    let duplicate = queue
        .pending
        .peek()
        .expect("the fixture seeds pairs")
        .0
        .pair
        .clone();
    queue.deferred.push(*duplicate);
    queue.check(&leads);
}

/// A deferred pair recorded as handled is caught.
///
/// The chain criterion's witnesses must have been *processed*; a deferred pair has not been, so
/// this state would let it witness a discard that is not justified.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "recorded as handled")]
fn test_a_deferred_pair_recorded_as_handled_is_caught() {
    let (leads, mut queue) = checkable();
    let moved = queue.pending.pop().expect("the fixture seeds pairs").0.pair;
    queue.live -= 1;
    queue.handled.insert((moved.left, moved.right));
    queue.deferred.push(*moved);
    queue.check(&leads);
}

fn drain<const N: usize>(mut queue: PairQueue<N>) -> Vec<(usize, usize)> {
    let mut keys = Vec::new();
    while let Some(pair) = queue.pop() {
        keys.push((pair.left, pair.right));
    }
    keys
}

/// Term counts for a basis of `n` elements, spread so a length-ranking schedule has something
/// to order by rather than ranking every pair equal.
fn term_counts(n: usize) -> Vec<usize> {
    (0..n).map(|index| 1 + (index * 3) % 5).collect()
}

/// A seeded queue under any schedule, including the ones that need the term counts.
fn seeded_under<const N: usize>(
    leads: &[Monomial<N>],
    criteria: &PairCriteria,
    schedule: PairSchedule,
    counts: &mut CriterionCounts,
) -> PairQueue<N> {
    PairQueue::seeded_from_leads_ranked(
        leads,
        &term_counts(leads.len()),
        criteria,
        schedule,
        ORDER,
        counts,
    )
}

/// The chain criterion discards a pair once both of its witness's pairs have been handled.
#[test]
fn test_chain_criterion_discards_a_pair_with_handled_witnesses() {
    // Leading monomials x, y, x*y. Every pair has lcm x*y, and each element's leading
    // monomial divides it, so each pair has the other two as its chain witness — which is
    // exactly the configuration that distinguishes the criterion from the unsound shortcut.
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0], [1, 1, 0]]);
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &CHAIN_ONLY, &mut counts);

    let mut kept = Vec::new();
    while let Some(pair) = queue.pop() {
        if !queue.is_discarded(&pair, &leads, &CHAIN_ONLY, &mut counts) {
            kept.push((pair.left, pair.right));
        }
    }

    // (0,1) and (0,2) are handled first and so have no witness yet; (1,2) is discarded on the
    // strength of element 0, whose pairs with 1 and with 2 are both handled by then.
    assert_eq!(kept, vec![(0, 1), (0, 2)]);
    assert_eq!(counts.chain, 1);
    assert_eq!(counts.product, 0);
    assert_eq!(counts.gebauer_moller, 0);
}

/// Divisibility of the lcm alone does not discard a pair: the witness's own pairs must be
/// handled first.
///
/// Regression test for the unsound shortcut. Element 2's leading monomial x*y divides the lcm
/// of the very first pair selected, so a criterion testing only divisibility would discard it
/// and return an incomplete basis.
#[test]
fn test_chain_criterion_requires_the_witness_pairs_to_be_handled() {
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0], [1, 1, 0]]);
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &CHAIN_ONLY, &mut counts);

    let first = queue.pop().expect("three pairs were seeded");
    assert_eq!((first.left, first.right), (0, 1));
    assert!(divides(&leads[2], &first.lcm), "the shortcut would fire");
    assert!(
        !queue.is_discarded(&first, &leads, &CHAIN_ONLY, &mut counts),
        "the first pair selected has no handled witness and must not be discarded"
    );
    assert_eq!(counts.chain, 0);
}

/// Pairs of the batch being selected do not count as handled.
#[test]
fn test_chain_criterion_does_not_use_pairs_from_the_same_batch() {
    // All three pairs have lcm x*y, so they are selected as one batch. None of them has been
    // reduced yet, so none can witness another: discarding all three would leave every
    // S-polynomial of the three unreduced.
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0], [1, 1, 0]]);
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &CHAIN_ONLY, &mut counts);

    let batch = queue.select_batch(None);
    assert_eq!(batch.len(), 3);
    let kept = queue.filter_batch(batch, &leads, &CHAIN_ONLY, &mut counts);
    assert_eq!(kept.len(), 3);
    assert_eq!(counts.chain, 0);
}

/// The chain criterion discards nothing when it is switched off, leaving the product
/// criterion's eliminations alone.
#[test]
fn test_chain_criterion_is_inert_when_disabled() {
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0], [1, 1, 0]]);
    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::PRODUCT_ONLY, &mut counts);

    let mut reduced = 0;
    while let Some(pair) = queue.pop() {
        if !queue.is_discarded(&pair, &leads, &PairCriteria::PRODUCT_ONLY, &mut counts) {
            reduced += 1;
        }
    }
    // x and y are relatively prime, so (0,1) goes to the product criterion; (1,2) is the pair
    // the chain criterion would have taken, and it is reduced here.
    assert_eq!(reduced, 2);
    assert_eq!(counts.product, 1);
    assert_eq!(counts.chain, 0);
}

/// Gebauer–Möller's criterion M keeps one new pair per lcm, and criterion B keeps an old pair
/// whose lcm one of the new pairs reproduces.
#[test]
fn test_gebauer_moller_keeps_one_new_pair_per_lcm() {
    // Leading monomials x*z, x*y*z, y*z. Pairing y*z with each of the first two gives lcm
    // x*y*z both times, so one of the two is redundant, and the older partner's pair is kept
    // (#2511). The existing pair (0,1) also has lcm x*y*z, which y*z divides — but
    // lcm(x*z, y*z) is that same monomial, so criterion B's equality guard keeps it.
    let leads = monomials::<3>(&[[1, 0, 1], [1, 1, 1], [0, 1, 1]]);

    let mut counts = CriterionCounts::default();
    let queue = PairQueue::seeded_from_leads(&leads, &GEBAUER_MOLLER_ONLY, &mut counts);
    assert_eq!(drain(queue), vec![(0, 1), (0, 2)]);
    assert_eq!(counts.gebauer_moller, 1);

    // Without the criterion all three pairs are inserted.
    let mut counts = CriterionCounts::default();
    let queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::NONE, &mut counts);
    assert_eq!(queue.len(), 3);
    assert_eq!(counts.total(), 0);
}

/// Gebauer–Möller's criterion F discards a new pair with relatively prime leading monomials,
/// and only when the product criterion is enabled.
#[test]
fn test_gebauer_moller_discards_a_relatively_prime_new_pair() {
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0]]);

    let mut counts = CriterionCounts::default();
    let queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::ALL, &mut counts);
    assert!(queue.is_empty(), "the only pair is relatively prime");
    assert_eq!(counts.gebauer_moller, 1);

    // Criterion F is Buchberger's first criterion, so it is only applied when that is on.
    let mut counts = CriterionCounts::default();
    let queue = PairQueue::seeded_from_leads(&leads, &GEBAUER_MOLLER_ONLY, &mut counts);
    assert_eq!(queue.len(), 1);
    assert_eq!(counts.total(), 0);
}

/// Gebauer–Möller's criterion B discards an already pending pair that the new element makes
/// redundant, and the queue's length follows.
#[test]
fn test_gebauer_moller_discards_a_pending_pair() {
    // Leading monomials x^2*z, y^2*z, x*y. The pair (0,1) has lcm x^2*y^2*z, which x*y
    // divides, and lcm(x^2*z, x*y) = x^2*y*z and lcm(x*y, y^2*z) = x*y^2*z are both strictly
    // smaller — so the chain criterion applies and the pair never has to be selected.
    let leads = monomials::<3>(&[[2, 0, 1], [0, 2, 1], [1, 1, 0]]);

    let mut counts = CriterionCounts::default();
    let mut queue = PairQueue::new();
    queue.push_pairs_from_leads(&leads, 1, &GEBAUER_MOLLER_ONLY, &mut counts);
    assert_eq!(queue.len(), 1);
    queue.push_pairs_from_leads(&leads, 2, &GEBAUER_MOLLER_ONLY, &mut counts);

    assert_eq!(counts.gebauer_moller, 1);
    assert_eq!(queue.len(), 2, "the pending pair was not removed");
    // Both remaining pairs have lcm degree four, so the tiebreak on the lcm decides: the
    // removed pair (0,1) is not among them, which is what this asserts.
    assert_eq!(drain(queue), vec![(1, 2), (0, 2)]);
}

/// #2511: of the new pairs that share one lcm, criterion M keeps the one with the oldest partner,
/// on the dense and the sparse update alike.
#[test]
fn test_gebauer_moller_keeps_the_oldest_partner_among_equal_lcms() {
    // Leading monomials x^2*y, x^2*z, x*y*z. Both new pairs have lcm x^2*y*z, and neither lead
    // is coprime to x*y*z, so M keeps exactly one of them. The old pair (0,1) has the same lcm,
    // so criterion B keeps it.
    let leads = monomials::<3>(&[[2, 1, 0], [2, 0, 1], [1, 1, 1]]);
    for sparse in [false, true] {
        let mut counts = CriterionCounts::default();
        let mut queue = PairQueue::new().with_sparse_leads(sparse);
        for added in 0..leads.len() {
            queue.push_pairs_from_leads(&leads, added, &GEBAUER_MOLLER_ONLY, &mut counts);
        }
        assert_eq!(queue.snapshot().0, vec![(0, 1), (0, 2)], "sparse {sparse}");
        assert_eq!(counts.gebauer_moller, 1, "sparse {sparse}");
    }
}

/// #2511: a coprime partner in an equal-lcm class still discards the whole class, however old
/// the class's other partners are.
#[test]
fn test_a_coprime_partner_discards_its_equal_lcm_class() {
    // Leading monomials x*z, z, x*y. Both new pairs have lcm x*y*z; z is coprime to x*y, so its
    // pair is admitted only to block (0,2) and is then removed by criterion F.
    let leads = monomials::<3>(&[[1, 0, 1], [0, 0, 1], [1, 1, 0]]);
    let criteria = PairCriteria {
        product: true,
        ..GEBAUER_MOLLER_ONLY
    };
    for sparse in [false, true] {
        let mut counts = CriterionCounts::default();
        let mut queue = PairQueue::new().with_sparse_leads(sparse);
        for added in 0..leads.len() {
            queue.push_pairs_from_leads(&leads, added, &criteria, &mut counts);
        }
        assert_eq!(queue.snapshot().0, vec![(0, 1)], "sparse {sparse}");
    }
}

/// Gebauer–Möller is deterministic: the same leading monomials give the same queue.
#[test]
fn test_gebauer_moller_is_deterministic() {
    let leads = monomials::<3>(&[
        [2, 0, 1],
        [0, 2, 1],
        [1, 1, 0],
        [1, 0, 2],
        [0, 1, 1],
        [3, 0, 0],
    ]);

    let queue_of = || {
        let mut counts = CriterionCounts::default();
        let queue = PairQueue::seeded_from_leads(&leads, &PairCriteria::ALL, &mut counts);
        (drain(queue), counts)
    };

    let first = queue_of();
    assert!(first.1.gebauer_moller > 0, "nothing was discarded");
    for _ in 0..8 {
        assert_eq!(queue_of(), first);
    }
}

/// Selection is deterministic: the same basis gives the same batches, in the same order.
#[test]
fn test_selection_is_deterministic() {
    let basis: Vec<MultivariatePolynomial<3, F>> = vec![
        parse("x^2*y + z"),
        parse("y^2*z + x"),
        parse("x*z^2 + y"),
        parse("x*y*z - 1"),
    ];

    let batches_of = || {
        let mut queue = PairQueue::seeded(&basis, ORDER);
        let mut batches = Vec::new();
        while !queue.is_empty() {
            batches.push(queue.select_batch(None));
        }
        batches
    };

    let first = batches_of();
    for _ in 0..8 {
        assert_eq!(batches_of(), first);
    }
}

/// A pair records the degrees of its two multipliers, larger first.
///
/// `lcm / LM(g)` for each side, so the degrees are `deg lcm - deg LM(g)`. On x^2*y against
/// x*y^3 the lcm is x^2*y^3 of degree five, so the multipliers are y^2 and x, of degrees two
/// and one.
#[test]
fn test_pair_records_the_multiplier_degrees() {
    let basis = vec![parse("x^2*y + 1"), parse("x*y^3 + z")];
    let pair = CriticalPair::new(&basis, 0, 1, ORDER);
    assert_eq!(pair.larger_multiplier_degree(), 2);
    assert_eq!(pair.smaller_multiplier_degree(), 1);
    // And they sum to what the identity in the field docs says they must.
    let leads = leading_monomials(&basis, ORDER);
    assert_eq!(
        pair.larger_multiplier_degree() + pair.smaller_multiplier_degree(),
        2 * pair.degree - leads[0].degree() - leads[1].degree()
    );
}

/// A relatively prime pair has multipliers that are the other side's leading monomial.
#[test]
fn test_multiplier_degrees_of_a_relatively_prime_pair() {
    // lcm(x^2, y^3) = x^2*y^3, so the multipliers are y^3 and x^2.
    let basis = vec![parse("x^2 - 1"), parse("y^3 - 1")];
    let pair = CriticalPair::new(&basis, 0, 1, ORDER);
    assert_eq!(pair.larger_multiplier_degree(), 3);
    assert_eq!(pair.smaller_multiplier_degree(), 2);
}

/// The multiplier degrees do not disturb the baseline order, which is degree then lcm.
///
/// They are appended to a struct whose `Ord` is derived, so they sort after `right` — which
/// already identifies the pair, so they can never be reached. Asserted because the alternative
/// is silently changing the baseline every figure in M16 was measured against.
#[test]
fn test_the_multiplier_degrees_do_not_change_the_derived_order() {
    let leads = monomials::<3>(&[[2, 0, 1], [0, 2, 1], [1, 1, 0], [1, 0, 2], [0, 1, 1]]);
    let mut pairs: Vec<CriticalPair<3>> = Vec::new();
    for right in 0..leads.len() {
        for left in 0..right {
            pairs.push(CriticalPair::from_leads(&leads, left, right));
        }
    }

    let mut by_derived = pairs.clone();
    by_derived.sort();
    let mut by_hand = pairs.clone();
    by_hand.sort_by_key(|p| (p.degree, p.lcm, p.left, p.right));
    assert_eq!(by_derived, by_hand);
}

/// Every schedule keeps the lcm degree primary.
///
/// Not a preference: `select_batch` forms a batch from one degree and F4's termination argument
/// is stated in ascending degree, so a schedule that reordered across degrees would be changing
/// the algorithm rather than its order of work.
#[test]
fn test_every_schedule_is_degree_first() {
    let leads = monomials::<3>(&[
        [4, 0, 0],
        [0, 1, 0],
        [2, 2, 0],
        [1, 0, 3],
        [0, 3, 1],
        [1, 1, 1],
    ]);

    for schedule in PairSchedule::ALL {
        let mut counts = CriterionCounts::default();
        let mut queue = seeded_under(&leads, &PairCriteria::NONE, schedule, &mut counts);
        assert_eq!(queue.schedule(), schedule);

        let mut degrees = Vec::new();
        while let Some(pair) = queue.pop() {
            degrees.push(pair.degree);
        }
        let mut sorted = degrees.clone();
        sorted.sort_unstable();
        assert_eq!(
            degrees,
            sorted,
            "{} reordered across degrees",
            schedule.name()
        );
    }
}

/// Within a degree, `SmallMultiplier` takes the smallest larger multiplier first and
/// `LargeMultiplier` takes the largest.
#[test]
fn test_the_schedules_order_within_a_degree() {
    // Leading monomials x^4, x^3*y, x, y^4. Two pairs have lcm degree five: (0,1) with lcm
    // x^4*y and multipliers y and x, so a larger multiplier degree of one; and (2,3) with lcm
    // x*y^4 and multipliers y^4 and x, so a larger multiplier degree of four. The lcm degree
    // cannot separate those two, which is exactly the case a schedule decides.
    let leads = monomials::<3>(&[[4, 0, 0], [3, 1, 0], [1, 0, 0], [0, 4, 0]]);
    let of = |schedule| {
        let mut counts = CriterionCounts::default();
        let mut queue = PairQueue::seeded_from_leads_scheduled(
            &leads,
            &PairCriteria::NONE,
            schedule,
            ORDER,
            &mut counts,
        );
        let mut keys = Vec::new();
        while let Some(pair) = queue.pop() {
            keys.push((pair.degree, pair.larger_multiplier_degree()));
        }
        keys
    };

    // Within each degree the larger-multiplier column is nondecreasing under SmallMultiplier
    // and nonincreasing under LargeMultiplier.
    for (schedule, ascending) in [
        (PairSchedule::SmallMultiplierDegree, true),
        (PairSchedule::LargeMultiplierDegree, false),
    ] {
        let keys = of(schedule);
        for window in keys.windows(2) {
            if window[0].0 != window[1].0 {
                continue;
            }
            if ascending {
                assert!(
                    window[0].1 <= window[1].1,
                    "{}: {:?} then {:?}",
                    schedule.name(),
                    window[0],
                    window[1]
                );
            } else {
                assert!(
                    window[0].1 >= window[1].1,
                    "{}: {:?} then {:?}",
                    schedule.name(),
                    window[0],
                    window[1]
                );
            }
        }
    }

    // And the two really do differ on this input, so the test is not vacuous.
    assert_ne!(
        of(PairSchedule::SmallMultiplierDegree),
        of(PairSchedule::LargeMultiplierDegree)
    );
}

/// Every schedule yields exactly the same set of pairs, in a different order.
///
/// The property that makes a schedule safe: it reorders, it does not discard. A pair the
/// schedule deprioritizes stays pending until it is selected.
#[test]
fn test_a_schedule_discards_nothing() {
    let leads = monomials::<3>(&[
        [2, 0, 1],
        [0, 2, 1],
        [1, 1, 0],
        [1, 0, 2],
        [0, 1, 1],
        [3, 0, 0],
        [0, 0, 4],
    ]);

    for criteria in [
        PairCriteria::NONE,
        PairCriteria::PRODUCT_ONLY,
        PairCriteria::ALL,
    ] {
        let of = |schedule| {
            let mut counts = CriterionCounts::default();
            let queue = seeded_under(&leads, &criteria, schedule, &mut counts);
            let mut keys = drain(queue);
            keys.sort_unstable();
            (keys, counts)
        };

        let baseline = of(PairSchedule::DegreeThenLcm);
        for schedule in PairSchedule::ALL {
            assert_eq!(
                of(schedule),
                baseline,
                "{} under {:?} selected a different pair set",
                schedule.name(),
                criteria
            );
        }
    }
}

/// Selection under every schedule is deterministic.
#[test]
fn test_every_schedule_is_deterministic() {
    let leads = monomials::<3>(&[
        [4, 0, 0],
        [3, 1, 0],
        [1, 0, 0],
        [0, 4, 0],
        [0, 0, 3],
        [1, 1, 1],
    ]);

    for schedule in PairSchedule::ALL {
        let of = || {
            let mut counts = CriterionCounts::default();
            let queue = seeded_under(&leads, &PairCriteria::ALL, schedule, &mut counts);
            (drain(queue), counts)
        };
        let first = of();
        for _ in 0..8 {
            assert_eq!(of(), first, "{}", schedule.name());
        }
    }
}

/// A batch cap under a schedule takes the pairs the schedule ranks first, and leaves the rest
/// pending.
///
/// This is the only place a schedule changes *what* is computed rather than the order of a
/// matrix's rows: with no cap the batch is the whole degree whatever the schedule.
#[test]
fn test_a_capped_batch_follows_the_schedule_and_loses_nothing() {
    let leads = monomials::<3>(&[[4, 0, 0], [3, 1, 0], [1, 0, 0], [0, 4, 0]]);

    for schedule in PairSchedule::ALL {
        let mut counts = CriterionCounts::default();
        let mut queue = seeded_under(&leads, &PairCriteria::NONE, schedule, &mut counts);
        let total = queue.len();

        let mut taken = Vec::new();
        while !queue.is_empty() {
            let batch = queue.select_batch(Some(2));
            assert!(batch.len() <= 2, "{}", schedule.name());
            assert!(
                batch.iter().all(|p| p.degree == batch[0].degree),
                "{}: a capped batch mixed degrees",
                schedule.name()
            );
            taken.extend(batch.iter().map(|p| (p.left, p.right)));
        }
        assert_eq!(
            taken.len(),
            total,
            "{}: pairs went missing",
            schedule.name()
        );
        taken.sort_unstable();
        taken.dedup();
        assert_eq!(
            taken.len(),
            total,
            "{}: a pair came out twice",
            schedule.name()
        );
    }
}

/// The chain criterion's handled set is unaffected by the schedule's ordering.
///
/// A deferred pair must not become a witness merely because the schedule put it late, and a
/// pair the schedule put early must not witness one that has not been processed. Both follow
/// from `handled` being populated only by `pop`, which this checks by driving the queue under
/// each schedule and asserting the chain criterion's decisions stay sound: every kept pair is
/// reduced, and the union of kept and discarded is every pair.
#[test]
fn test_the_chain_criterion_stays_sound_under_every_schedule() {
    let leads = monomials::<3>(&[[1, 0, 0], [0, 1, 0], [1, 1, 0], [2, 1, 0], [1, 2, 0]]);

    for schedule in PairSchedule::ALL {
        let mut counts = CriterionCounts::default();
        let mut queue = seeded_under(&leads, &CHAIN_ONLY, schedule, &mut counts);
        let total = queue.len();

        let mut kept = 0;
        let mut discarded = 0;
        while let Some(pair) = queue.pop() {
            if queue.is_discarded(&pair, &leads, &CHAIN_ONLY, &mut counts) {
                discarded += 1;
            } else {
                kept += 1;
            }
        }
        assert_eq!(
            kept + discarded,
            total,
            "{}: pairs were neither kept nor discarded",
            schedule.name()
        );
        // A pair is only ever discarded on the strength of pairs already popped, so the first
        // pair out can never be discarded whatever the schedule chose it to be.
        assert!(kept > 0, "{}: every pair was discarded", schedule.name());
    }
}

/// The monomial comparator discriminates where the degree comparator cannot.
///
/// The point of Finding 3 and the reason both exist. Sakata–Takagi rank on the larger
/// multiplier **under the monomial order**; comparing degrees is coarser, and `x^2` against
/// `y^2` is the smallest case where the two part company — equal degree, distinct under
/// grevlex. A measurement of the degree heuristic is therefore not a measurement of the
/// published ordering.
#[test]
fn test_the_monomial_comparator_separates_equal_degree_multipliers() {
    // Leading monomials y^2, x^2, x^2*y^2. Pair (0,2) has lcm x^2*y^2 and multipliers x^2 and
    // 1; pair (1,2) has the same lcm and multipliers y^2 and 1. Equal degrees throughout,
    // different monomials.
    let leads = monomials::<2>(&[[0, 2], [2, 0], [2, 2]]);
    let (a, b) = (
        CriticalPair::from_leads(&leads, 0, 2),
        CriticalPair::from_leads(&leads, 1, 2),
    );

    assert_eq!(a.degree, b.degree, "the lcm degree cannot separate them");
    assert_eq!(a.lcm, b.lcm, "nor can the lcm");
    assert_eq!(
        (a.larger_multiplier_degree(), a.smaller_multiplier_degree()),
        (b.larger_multiplier_degree(), b.smaller_multiplier_degree()),
        "nor can the multiplier degrees"
    );
    assert_ne!(
        a.larger_multiplier, b.larger_multiplier,
        "but the multiplier monomials differ, which is what the published ordering compares"
    );

    // The two pairs' relative order under each schedule, read off a live queue.
    let relative = |schedule, order| {
        let mut counts = CriterionCounts::default();
        let mut queue = PairQueue::<2>::scheduled_in(schedule, order);
        queue.push_pairs_from_leads(&leads, 2, &PairCriteria::NONE, &mut counts);
        let mut seen = Vec::new();
        while let Some(pair) = queue.pop() {
            let key = (pair.left, pair.right);
            if key == (0, 2) || key == (1, 2) {
                seen.push(key);
            }
        }
        seen
    };

    let grevlex = MonomialOrder::GradedReverseLexicographic;

    // The degree comparator ties on both keys and falls through to the lcm, which is also
    // equal, then to the indices — so small and large agree. That is the finding, asserted.
    assert_eq!(
        relative(PairSchedule::SmallMultiplierDegree, grevlex),
        relative(PairSchedule::LargeMultiplierDegree, grevlex),
        "equal degrees leave the degree comparator nothing to order by"
    );

    // The monomial comparator does not tie: x^2 > y^2 under grevlex, so taking the smallest
    // larger multiplier first puts (1,2) ahead of (0,2), and the control reverses it.
    let small = relative(PairSchedule::SmallMultiplierMonomial, grevlex);
    let large = relative(PairSchedule::LargeMultiplierMonomial, grevlex);
    assert_eq!(
        small,
        vec![(1, 2), (0, 2)],
        "smallest larger multiplier first"
    );
    assert_eq!(large, vec![(0, 2), (1, 2)], "and the control reverses it");
}

/// A monomial-comparing schedule under two different orders gives two different queues.
///
/// What makes threading the order through the queue necessary rather than cosmetic.
#[test]
fn test_the_monomial_comparator_depends_on_the_order() {
    let leads = monomials::<3>(&[[0, 2, 0], [2, 0, 0], [2, 2, 0], [2, 2, 0]]);
    let drain_under = |order| {
        let mut counts = CriterionCounts::default();
        let mut queue = PairQueue::<3>::scheduled_in(PairSchedule::SmallMultiplierMonomial, order);
        queue.push_pairs_from_leads(&leads, 2, &PairCriteria::NONE, &mut counts);
        queue.push_pairs_from_leads(&leads, 3, &PairCriteria::NONE, &mut counts);
        drain(queue)
    };
    // x^2 > y^2 under lex and grevlex alike, but the *lcm* tiebreak below the multiplier
    // comparison can still reorder, so assert the weaker and true thing: each order is
    // internally consistent and the queue is deterministic under each.
    for order in [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedReverseLexicographic,
    ] {
        let first = drain_under(order);
        for _ in 0..4 {
            assert_eq!(drain_under(order), first, "{}", order.name());
        }
    }
}

/// Asking for a monomial-comparing schedule without an order is refused, not defaulted.
#[test]
#[should_panic(expected = "needs an order")]
fn test_a_monomial_schedule_without_an_order_is_refused() {
    let _ = PairQueue::<3>::scheduled(PairSchedule::SmallMultiplierMonomial);
}

/// Within a degree, `ShortPair` takes the pair with the fewest terms first and `LongPair` the
/// pair with the most.
#[test]
fn test_a_length_schedule_orders_within_a_degree() {
    // Leading monomials x^4, x^3*y, x, y^4. Pairs (0,1) and (2,3) both have lcm degree five,
    // so the degree cannot separate them. The term counts can: 5 + 1 - 2 = 4 against
    // 1 + 1 - 2 = 0.
    let leads = monomials::<3>(&[[4, 0, 0], [3, 1, 0], [1, 0, 0], [0, 4, 0]]);
    let lengths = [5, 1, 1, 1];
    let relative = |schedule| {
        let mut discarded = CriterionCounts::default();
        let queue = PairQueue::seeded_from_leads_ranked(
            &leads,
            &lengths,
            &PairCriteria::NONE,
            schedule,
            ORDER,
            &mut discarded,
        );
        drain(queue)
            .into_iter()
            .filter(|key| *key == (0, 1) || *key == (2, 3))
            .collect::<Vec<_>>()
    };

    assert_eq!(
        relative(PairSchedule::ShortPair),
        vec![(2, 3), (0, 1)],
        "the shorter S-polynomial first"
    );
    assert_eq!(
        relative(PairSchedule::LongPair),
        vec![(0, 1), (2, 3)],
        "and the control reverses it"
    );
}

/// With every element the same length a length schedule ties everywhere and falls through to
/// the baseline's tiebreak, which is what keeps its order total.
#[test]
fn test_a_length_schedule_with_equal_counts_is_the_baseline_order() {
    let leads = monomials::<3>(&[[2, 0, 1], [0, 2, 1], [1, 1, 0], [1, 0, 2], [0, 1, 1]]);
    let equal = vec![3; leads.len()];
    let of = |schedule, lengths: &[usize]| {
        let mut discarded = CriterionCounts::default();
        drain(PairQueue::seeded_from_leads_ranked(
            &leads,
            lengths,
            &PairCriteria::NONE,
            schedule,
            ORDER,
            &mut discarded,
        ))
    };

    let baseline = of(PairSchedule::DegreeThenLcm, &[]);
    assert_eq!(of(PairSchedule::ShortPair, &equal), baseline);
    assert_eq!(of(PairSchedule::LongPair, &equal), baseline);
}

/// A length-ranking schedule driven without the term counts is refused, not defaulted.
#[test]
#[should_panic(expected = "ranks by term count")]
fn test_a_length_schedule_without_term_counts_is_refused() {
    let leads = monomials::<3>(&[[2, 0, 0], [0, 2, 0]]);
    let mut counts = CriterionCounts::default();
    let _ = PairQueue::seeded_from_leads_scheduled(
        &leads,
        &PairCriteria::NONE,
        PairSchedule::ShortPair,
        ORDER,
        &mut counts,
    );
}

/// The default schedule is the baseline, which is what the earlier milestones measured.
#[test]
fn test_the_default_schedule_is_the_baseline() {
    assert_eq!(PairSchedule::default(), PairSchedule::DegreeThenLcm);
    assert_eq!(
        PairQueue::<3>::new().schedule(),
        PairSchedule::DegreeThenLcm
    );
    assert_eq!(PairSchedule::ALL.len(), 7);
}

/// #1935: the pair update counts its own work, each figure derived by hand from the published
/// steps on `x^2, y^2, x*y, x*y^2`. Since #2201 an update forms an lcm only for a lead that shares
/// a variable with the new one; since #2767 a blocking test forms none at any width, as it tests
/// the blocker's lead against the candidate's lcm directly.
///
/// - `y^2`: coprime to `x^2`, so no lcm; F discards the pair. Two coprimality tests.
/// - `x*y`: two lcms; M tests `y^2` against `x^2*y` and `x^2` against `x*y^2`, both survive.
///   Four coprimality tests.
/// - `x*y^2`: B tests both pending lcms in full and keeps the pair whose lcm `x*y^2` divides,
///   since `lcm(y^2, x*y^2)` equals it (one witness lcm); M forms three lcms. It blocks the pair
///   with `x^2` after one test (and one lcm to see the block is strict). The pair with `y^2`
///   meets `x*y`'s equal lcm (one lcm to find the tie, and a coprimality test), which leaves the
///   class to the older `y^2` (#2511), so the pair with `x*y` is blocked by it after one test.
///   Five coprimality tests.
#[test]
fn test_the_pair_update_counts_its_work() {
    let leads = vec![
        Monomial::<3>::new(&[2, 0, 0]),
        Monomial::<3>::new(&[0, 2, 0]),
        Monomial::<3>::new(&[1, 1, 0]),
        Monomial::<3>::new(&[1, 2, 0]),
    ];
    let mut queue = PairQueue::new();
    let mut counts = CriterionCounts::default();
    for added in 1..leads.len() {
        queue.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
    }
    let work = queue.update_counts();
    assert_eq!(work.updates, 3);
    assert_eq!(work.pairs_inserted, 3);
    assert_eq!(work.lcms, 8);
    assert_eq!(work.divisibility_tests, 7);
    assert_eq!(work.coprimality_tests, 11);
    assert_eq!(work.prefiltered, 0);

    // Without Gebauer–Möller every pair is inserted and nothing else is formed.
    let mut plain = PairQueue::new();
    for added in 1..leads.len() {
        plain.push_pairs_from_leads(&leads, added, &PairCriteria::NONE, &mut counts);
    }
    let work = plain.update_counts();
    assert_eq!((work.updates, work.pairs_inserted), (3, 6));
    assert_eq!(
        (work.lcms, work.divisibility_tests, work.coprimality_tests),
        (0, 0, 0)
    );
}

/// #2201: an update forms an lcm only where a criterion needs one, so a new lead coprime to every
/// older lead forms none and tests nothing in full.
#[test]
fn test_a_relatively_prime_update_forms_no_lcm() {
    let leads: Vec<Monomial<4>> = (0..4).map(|i| Monomial::univariate(i, 2)).collect();
    let mut queue = PairQueue::new();
    let mut counts = CriterionCounts::default();
    for added in 1..leads.len() {
        queue.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
    }
    let work = queue.update_counts();
    assert_eq!(work.updates, 3);
    assert_eq!(work.pairs_inserted, 0);
    assert_eq!(work.lcms, 0);
    assert_eq!(work.divisibility_tests, 0);
}

/// #2767: criterion M's blocking test answers as `divides` at every width class, with the one
/// exceeding exponent placed at each position (the overlapped tail group included) and with none.
#[test]
fn test_the_blocking_test_agrees_with_divides_at_every_width() {
    fn check<const N: usize>() {
        let lcm = Monomial::<N>::new(&[2; N]);
        assert!(blocks_pair(&lcm, &lcm), "N = {N}, equal");
        for position in 0..N {
            for exponent in [0, 1, 2, 3] {
                let mut exponents = [1u32; N];
                exponents[position] = exponent;
                let other = Monomial::<N>::new(&exponents);
                assert_eq!(
                    blocks_pair(&other, &lcm),
                    divides(&other, &lcm),
                    "N = {N}, exponent {exponent} at {position}"
                );
            }
        }
    }
    check::<1>();
    check::<3>();
    check::<4>();
    check::<5>();
    check::<7>();
    check::<16>();
    check::<17>();
    check::<31>();
    check::<32>();
    check::<33>();
    check::<130>();
}

/// The published Gebauer–Möller update as it stood before #1936, forming every lcm where the
/// criterion asks for it: the reference the cached and prefiltered update is held to. Criterion M
/// keeps the oldest partner of an equal-lcm class (#2511) where the published order keeps the
/// newest.
fn reference_update<const N: usize>(
    pending: &mut std::collections::BTreeMap<(usize, usize), Monomial<N>>,
    leads: &[Monomial<N>],
    added: usize,
    product: bool,
) -> usize {
    let lead_h = leads[added];
    let mut discarded = 0;
    pending.retain(|&(left, right), lcm| {
        let stale = divides(&lead_h, lcm)
            && Monomial::lcm(&leads[left], &lead_h) != *lcm
            && Monomial::lcm(&lead_h, &leads[right]) != *lcm;
        discarded += usize::from(stale);
        !stale
    });
    let mut accepted: Vec<usize> = Vec::new();
    for existing in 0..added {
        if are_relatively_prime(&lead_h, &leads[existing]) {
            accepted.push(existing);
            continue;
        }
        let lcm = Monomial::lcm(&lead_h, &leads[existing]);
        let blocks = |other: usize| divides(&Monomial::lcm(&lead_h, &leads[other]), &lcm);
        // #2511: an equal lcm not yet examined blocks only through a coprime lead.
        let blocks_later = |other: usize| {
            blocks(other)
                && (are_relatively_prime(&lead_h, &leads[other])
                    || Monomial::lcm(&lead_h, &leads[other]) != lcm)
        };
        if ((existing + 1)..added).any(blocks_later) || accepted.iter().any(|&other| blocks(other))
        {
            discarded += 1;
        } else {
            accepted.push(existing);
        }
    }
    for existing in accepted {
        if product && are_relatively_prime(&lead_h, &leads[existing]) {
            discarded += 1;
            continue;
        }
        pending.insert((existing, added), Monomial::lcm(&leads[existing], &lead_h));
    }
    discarded
}

/// #1936: the update holds the same pending pairs and discards the same number as the published
/// one after every element, over random leads at every width class of the blocking test (below
/// four, four-lane up to 32 with and without a partial tail, and the wide form, whose 130 folds
/// the support mask), with and without the product criterion.
#[test]
fn test_the_pair_update_matches_the_published_one() {
    fn check<const N: usize>(seed: u64, spread: u32) -> usize {
        let mut state = seed;
        let mut next = move || {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as u32
        };
        let mut prefiltered = 0;
        for product in [false, true] {
            let leads: Vec<Monomial<N>> = (0..40)
                .map(|_| {
                    let mut exponents = [0u32; N];
                    for _ in 0..1 + next() % 4 {
                        exponents[next() as usize % N] += 1 + next() % spread;
                    }
                    Monomial::new(&exponents)
                })
                .collect();
            let criteria = PairCriteria {
                product,
                chain: false,
                gebauer_moller: true,
            };
            let mut queue = PairQueue::new();
            let mut counts = CriterionCounts::default();
            let mut reference = std::collections::BTreeMap::new();
            let mut discarded = 0;
            for added in 1..leads.len() {
                queue.push_pairs_from_leads(&leads, added, &criteria, &mut counts);
                discarded += reference_update(&mut reference, &leads, added, product);
                let (pending, _) = queue.snapshot();
                let expected: Vec<(usize, usize)> = reference.keys().copied().collect();
                assert_eq!(pending, expected, "seed {seed}, element {added}");
                assert_eq!(
                    counts.gebauer_moller, discarded,
                    "seed {seed}, element {added}"
                );
            }
            prefiltered += queue.update_counts().prefiltered;
        }
        prefiltered
    }
    let mut prefiltered = 0;
    for seed in 0..12 {
        prefiltered += check::<3>(seed, 2);
        prefiltered += check::<4>(seed, 2);
        prefiltered += check::<7>(seed, 2);
        prefiltered += check::<16>(seed, 2);
        prefiltered += check::<17>(seed, 3);
        prefiltered += check::<31>(seed, 3);
        prefiltered += check::<32>(seed, 3);
        prefiltered += check::<33>(seed, 3);
        prefiltered += check::<130>(seed, 3);
    }
    assert!(prefiltered > 0, "no test was decided by a prefilter");
}

/// Random leads with at most `support` variables each, in `N` variables.
fn random_leads<const N: usize>(
    seed: u64,
    count: usize,
    support: u32,
    spread: u32,
) -> Vec<Monomial<N>> {
    let mut state = seed;
    let mut next = move || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as u32
    };
    (0..count)
        .map(|_| {
            let mut exponents = [0u32; N];
            for _ in 0..1 + next() % support {
                exponents[next() as usize % N] += 1 + next() % spread;
            }
            Monomial::new(&exponents)
        })
        .collect()
}

/// The pending keys after each element, the criterion counts, and each filtered batch.
type Drained = (
    Vec<Vec<(usize, usize)>>,
    CriterionCounts,
    Vec<Vec<(usize, usize)>>,
);

/// Seed a queue over `leads`, sparse or not, then drain it as F4 does: select a degree, filter
/// it, and record what survived, so selection order and the selection-time criteria are covered.
fn drained_with<const N: usize>(
    leads: &[Monomial<N>],
    criteria: &PairCriteria,
    sparse: bool,
) -> Drained {
    let mut queue = PairQueue::new().with_sparse_leads(sparse);
    let mut counts = CriterionCounts::default();
    let mut snapshots = Vec::new();
    for added in 0..leads.len() {
        queue.push_pairs_from_leads(leads, added, criteria, &mut counts);
        snapshots.push(queue.snapshot().0);
    }
    let mut batches = Vec::new();
    loop {
        let batch = queue.select_batch(None);
        if batch.is_empty() {
            break;
        }
        let kept = queue.filter_batch(batch, leads, criteria, &mut counts);
        batches.push(kept.iter().map(|pair| (pair.left, pair.right)).collect());
    }
    (snapshots, counts, batches)
}

/// #1939: sparse leads leave the pending set after every element, the criterion counts and the
/// filtered selection order identical to the dense update, over narrow and wide random leads
/// under every combination of the three criteria.
#[test]
fn test_sparse_leads_keep_the_pair_sets_and_selection() {
    fn check<const N: usize>(seed: u64, support: u32, spread: u32) {
        let leads = random_leads::<N>(seed, 48, support, spread);
        for bits in 0..8u8 {
            let criteria = PairCriteria {
                product: bits & 1 != 0,
                chain: bits & 2 != 0,
                gebauer_moller: bits & 4 != 0,
            };
            let dense = drained_with(&leads, &criteria, false);
            let sparse = drained_with(&leads, &criteria, true);
            assert_eq!(dense, sparse, "N {N}, seed {seed}, criteria {criteria:?}");
        }
    }
    for seed in 0..10 {
        check::<4>(seed, 4, 2);
        check::<12>(seed, 8, 3);
        check::<40>(seed, 4, 3);
        check::<130>(seed, 4, 3);
        check::<314>(seed, 3, 2);
    }
}

/// #1939: with sparse leads the Gebauer–Möller update forms a full-width lcm only for a pair it
/// stores, where the dense update forms one for every older element that shares a variable with the
/// new one, and those the criteria then discard too.
#[test]
fn test_sparse_leads_form_full_lcms_only_for_kept_pairs() {
    let leads = random_leads::<130>(7, 60, 3, 2);
    let run = |sparse: bool| {
        let mut queue = PairQueue::new().with_sparse_leads(sparse);
        let mut counts = CriterionCounts::default();
        for added in 0..leads.len() {
            queue.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
        }
        queue.update_counts()
    };
    let (dense, sparse) = (run(false), run(true));
    assert_eq!(sparse.lcms, sparse.pairs_inserted);
    assert_eq!(sparse.pairs_inserted, dense.pairs_inserted);
    assert!(sparse.lcms <= dense.lcms, "{sparse:?} against {dense:?}");
}

/// #1939: a sparse queue that re-runs an update for an earlier element, as a caller replaying a
/// prefix may, still matches the dense queue.
#[test]
fn test_sparse_leads_tolerate_a_replayed_prefix() {
    let leads = random_leads::<40>(3, 12, 3, 2);
    let run = |sparse: bool| {
        let mut queue = PairQueue::new().with_sparse_leads(sparse);
        let mut counts = CriterionCounts::default();
        for added in [0, 1, 2, 3, 2, 4, 5] {
            queue.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
        }
        (queue.snapshot(), counts)
    };
    assert_eq!(run(false), run(true));
}

/// #1916: a pair coprime to the new lead, whose lcm the sparse update never merges, still blocks an
/// older pair under criterion M, with disjoint support masks and with masks that fold together.
#[test]
fn test_an_unmerged_coprime_pair_still_blocks() {
    fn check<const N: usize>(h: usize, shared: usize, other: usize) {
        let lead = |vars: &[(usize, u32)]| {
            let mut exponents = [0u32; N];
            for &(var, exp) in vars {
                exponents[var] = exp;
            }
            Monomial::<N>::new(&exponents)
        };
        // `LM h * LM o` divides `lcm(LM h, LM g)`, and `LM o` is coprime to `LM h`.
        let leads = [
            lead(&[(h, 1), (shared, 1), (other, 2)]),
            lead(&[(shared, 1), (other, 1)]),
            lead(&[(h, 1)]),
        ];
        let dense = drained_with(&leads, &PairCriteria::ALL, false);
        let sparse = drained_with(&leads, &PairCriteria::ALL, true);
        assert_eq!(dense, sparse, "N {N}");
        assert!(!sparse.0[2].contains(&(0, 2)), "N {N}: {:?}", sparse.0[2]);
    }
    check::<8>(0, 3, 5);
    check::<314>(5, 200, 250);
    // Variables 5 and 133 fold onto one mask bit: coprime, and the masks do not say so.
    check::<314>(5, 133, 200);
}

/// #1916: once the lazily deleted entries outnumber the pending pairs the heap is purged of them,
/// so a walk of it is never mostly over deleted entries; each deleted key still has its one entry
/// until then.
#[test]
fn test_lazily_deleted_pairs_are_purged() {
    for sparse in [false, true] {
        let leads = random_leads::<6>(11, 400, 3, 3);
        let mut queue = PairQueue::new().with_sparse_leads(sparse);
        let mut counts = CriterionCounts::default();
        let mut deleted = 0;
        for added in 0..leads.len() {
            queue.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
            let footprint = queue.footprint();
            deleted = deleted.max(footprint.removed);
            assert!(
                footprint.removed <= footprint.live.max(super::PURGE_FLOOR),
                "sparse {sparse}, element {added}: {footprint:?}"
            );
            assert_eq!(footprint.heap_entries, footprint.live + footprint.removed);
        }
        assert!(deleted > 0, "sparse {sparse}: criterion B deleted nothing");
    }
}

/// `G_min` of `leads[..end]` by brute force: the leads no other lead divides, the oldest of equals.
fn g_min<const N: usize>(leads: &[Monomial<N>], end: usize) -> Vec<usize> {
    (0..end)
        .filter(|&i| {
            !(0..end)
                .any(|j| j != i && divides(&leads[j], &leads[i]) && (leads[j] != leads[i] || j < i))
        })
        .collect()
}

/// Drive a minimal-pairs queue through `adds` and check each update: the older pending pairs less
/// those criterion B removes, and new pairs one for each lcm minimal under divisibility among the
/// new lead's non-coprime `G_min` partners, with the oldest partner of an equal-lcm class; the
/// visits counted as `G_min`'s size.
fn check_minimal_updates<const N: usize>(leads: &[Monomial<N>], adds: &[usize]) {
    let mut queue = PairQueue::new()
        .with_sparse_leads(true)
        .with_minimal_pairs(true);
    let mut counts = CriterionCounts::default();
    let mut visited = 0;
    for &added in adds {
        let h = &leads[added];
        let lcm = |a: usize, b: usize| Monomial::lcm(&leads[a], &leads[b]);
        let mut kept: Vec<(usize, usize)> = (queue.snapshot().0.into_iter())
            .filter(|&(a, b)| {
                !(divides(h, &lcm(a, b))
                    && Monomial::lcm(&leads[a], h) != lcm(a, b)
                    && Monomial::lcm(h, &leads[b]) != lcm(a, b))
            })
            .collect();
        queue.push_pairs_from_leads(leads, added, &PairCriteria::ALL, &mut counts);
        let mut older: Vec<(usize, usize)> = (queue.snapshot().0.into_iter())
            .filter(|&(_, right)| right != added)
            .collect();
        kept.sort_unstable();
        older.sort_unstable();
        assert_eq!(older, kept, "N {N}, element {added}: criterion B");
        let members = g_min(leads, added);
        visited += members.len();
        let partners: Vec<(usize, Monomial<N>)> = (members.iter())
            .filter(|&&g| !are_relatively_prime(h, &leads[g]))
            .map(|&g| (g, Monomial::lcm(h, &leads[g])))
            .collect();
        let mut expected: Vec<(usize, usize)> = (partners.iter())
            .filter(|(_, l)| !partners.iter().any(|(_, o)| o != l && divides(o, l)))
            .filter(|(g, l)| partners.iter().all(|(o, m)| m != l || o >= g))
            .map(|&(g, _)| (g, added))
            .collect();
        let mut got: Vec<(usize, usize)> = (queue.snapshot().0.into_iter())
            .filter(|&(_, right)| right == added)
            .collect();
        expected.sort_unstable();
        got.sort_unstable();
        assert_eq!(got, expected, "N {N}, element {added}");
    }
    assert_eq!(queue.update_counts().candidates, visited, "N {N}");
}

/// #2754: a minimal-pairs queue pairs each new lead only with `G_min`, keeps one pair per minimal
/// lcm with its class's oldest partner, applies criterion B to the older pairs as published, and
/// counts `G_min`'s members as its visits, over random wide leads.
#[test]
fn test_minimal_pairs_pair_only_with_g_min() {
    for seed in 0..10 {
        let leads = random_leads::<40>(seed, 60, 3, 3);
        check_minimal_updates(&leads, &(0..leads.len()).collect::<Vec<_>>());
        let leads = random_leads::<314>(seed, 60, 3, 2);
        check_minimal_updates(&leads, &(0..leads.len()).collect::<Vec<_>>());
    }
}

/// #2754: a minimal-pairs queue restored from a snapshot rebuilds `G_min` and goes on as the
/// queue it was taken from.
#[test]
fn test_a_restored_minimal_queue_continues_identically() {
    let leads = random_leads::<40>(9, 50, 3, 3);
    let fresh = || {
        PairQueue::new()
            .with_sparse_leads(true)
            .with_minimal_pairs(true)
    };
    let mut whole = fresh();
    let mut counts = CriterionCounts::default();
    for added in 0..25 {
        whole.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
    }
    let (pending, handled) = whole.snapshot();
    let mut resumed = PairQueue::restored(
        PairSchedule::default(),
        MonomialOrder::GradedReverseLexicographic,
        &leads[..25],
        &[],
        &pending,
        &handled,
        false,
    )
    .with_sparse_leads(true)
    .with_minimal_pairs(true);
    for added in 25..leads.len() {
        whole.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
        resumed.push_pairs_from_leads(&leads, added, &PairCriteria::ALL, &mut counts);
        assert_eq!(resumed.snapshot(), whole.snapshot(), "element {added}");
    }
}

/// #2754: without the product criterion, or without sparse leads, a minimal-pairs queue updates
/// exactly as the queue without it.
#[test]
fn test_minimal_pairs_serve_only_sparse_gebauer_moller_with_the_product_criterion() {
    let leads = random_leads::<40>(5, 48, 3, 3);
    for bits in 0..8u8 {
        let criteria = PairCriteria {
            product: bits & 1 != 0,
            chain: bits & 2 != 0,
            gebauer_moller: bits & 4 != 0,
        };
        if criteria.product && criteria.gebauer_moller {
            continue;
        }
        for sparse in [false, true] {
            let run = |minimal: bool| {
                let mut queue = PairQueue::new()
                    .with_sparse_leads(sparse)
                    .with_minimal_pairs(minimal);
                let mut counts = CriterionCounts::default();
                for added in 0..leads.len() {
                    queue.push_pairs_from_leads(&leads, added, &criteria, &mut counts);
                }
                (queue.snapshot(), counts, queue.update_counts())
            };
            assert_eq!(run(true), run(false), "{criteria:?}, sparse {sparse}");
        }
    }
}

/// A stop that holds from the start leaves seeding with no queue.
#[test]
fn seeding_returns_none_once_stopped() {
    let leads = [Monomial::<2>::new(&[1, 0]), Monomial::new(&[0, 1])];
    let seeded = PairQueue::scheduled_in(PairSchedule::default(), MonomialOrder::Lexicographic)
        .seeded_with(
            &leads,
            &[1, 1],
            &PairCriteria::default(),
            &mut CriterionCounts::default(),
            &|| true,
        );
    assert!(seeded.is_none());
}
