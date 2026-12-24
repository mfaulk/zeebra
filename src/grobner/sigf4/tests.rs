//! The signature engine's output must equal the shipping F4's reduced basis coefficient for
//! coefficient (RFC §4 step 5); a plausible leading-term set is not evidence.

use proptest::prelude::*;

#[cfg(feature = "external-runners")]
use super::corpus::{correctness_constructions, Construction};
use super::{
    sig_f4, sig_f4_reported,
    signature::{mask, Signature, SyzygySource, SyzygyStore},
    SigF4Error, SigF4Options,
};
use crate::{
    fields::{BabyBear, Mersenne31, PrimeFieldElement64, Zp13, Zp2147483647, Zp32003},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura, noon, reimer},
        f4::{certify_f4_output, f4, F4Error},
        reference::buchberger_reference,
    },
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GRADED: [MonomialOrder; 2] = [
    MonomialOrder::GradedReverseLexicographic,
    MonomialOrder::GradedLexicographic,
];

/// [`SigF4Options::checked`] accepting graded-lex (#1049): every system here is small, so #961
/// does not apply.
fn checked_any_graded() -> SigF4Options {
    SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            ..(SigF4Options::checked()).tuning
        },
        ..SigF4Options::checked()
    }
}

fn agrees_with_f4<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) {
    let expected = f4(system, order).expect("shipping F4 finishes");
    let (result, statistics) = sig_f4_reported(system, order, &checked_any_graded());
    let actual = result.expect("signature engine finishes");
    assert_eq!(actual, expected, "reduced bases differ under {order:?}");
    let report = certify_f4_output(system, &actual, order);
    assert!(report.checks_passed(), "{:?}", report.first_failure());
    assert!(statistics.signature_basis_elements >= actual.len());
}

fn monomial<const N: usize>(exponents: [u32; N]) -> Monomial<N> {
    Monomial::new(&exponents)
}

/// Shifted signatures order by monomial first and break ties by index (Schreyer, RFC §3.1).
#[test]
fn test_signatures_compare_by_shifted_monomial_then_index() {
    let low = Signature::new(monomial([1, 0]), 1);
    let high = Signature::new(monomial([2, 0]), 0);
    assert!(low.cmp_in(&high, GREVLEX).is_lt());
    let same_low_index = Signature::new(monomial([2, 0]), 0);
    let same_high_index = Signature::new(monomial([2, 0]), 1);
    assert!(same_low_index.cmp_in(&same_high_index, GREVLEX).is_lt());
    assert!(high.cmp_in(&same_low_index, GREVLEX).is_eq());
}

/// Signature divisibility requires the same index and monomial divisibility.
#[test]
fn test_signature_divisibility_needs_the_same_index() {
    let s = Signature::new(monomial([1, 1]), 2);
    assert!(s.divides(&Signature::new(monomial([2, 1]), 2)));
    assert!(!s.divides(&Signature::new(monomial([2, 1]), 1)));
    assert!(!s.divides(&Signature::new(monomial([2, 0]), 2)));
}

/// The syzygy store keeps only minimal generators and reports which source covers a signature.
#[test]
fn test_syzygy_store_is_minimal_and_attributes_sources() {
    let mut store = SyzygyStore::<2>::new(2);
    assert!(store.insert(Signature::new(monomial([2, 1]), 0), SyzygySource::Koszul));
    assert!(store.insert(Signature::new(monomial([1, 0]), 0), SyzygySource::ZeroRow));
    // Dominated by the second entry, so it is not kept.
    assert!(!store.insert(Signature::new(monomial([3, 0]), 0), SyzygySource::Koszul));
    assert_eq!(
        store.len(),
        1,
        "the first entry is a multiple of the second"
    );
    assert_eq!(
        store.covering(&Signature::new(monomial([4, 4]), 0)),
        Some(SyzygySource::ZeroRow)
    );
    assert_eq!(store.covering(&Signature::new(monomial([4, 4]), 1)), None);
}

/// #1806: within a round the store answers from the round's entries alone what the whole store
/// answers for a signature nothing covered as the round began, with and without the level index.
#[test]
fn test_syzygy_store_round_reads_only_the_entries_since_it_began() {
    use super::signature::{InsertWork, ScanWork};
    for mut store in [SyzygyStore::<3>::new(2), SyzygyStore::<3>::with_levels(2)] {
        let sig = |e, index| Signature::new(monomial(e), index);
        assert!(store.insert(sig([5, 0, 0], 0), SyzygySource::ZeroRow));
        assert!(store.insert(sig([0, 3, 0], 0), SyzygySource::Koszul));
        store.begin_round();
        let mut scan = ScanWork::default();
        assert!(!store.covering_in_round(&sig([5, 3, 0], 0), &mut scan));
        let mut work = InsertWork::default();
        // Drops the first old entry and joins the round.
        let dropping = sig([4, 0, 0], 0);
        let mut drops = Vec::new();
        store.dividing_positions(&dropping, &mut scan, &mut drops);
        assert_eq!(drops, [0]);
        assert!(store.insert_in_round(dropping, SyzygySource::Koszul, &drops, &mut work));
        assert_eq!((work.calls, work.kept, work.dropped), (1, 1, 1));
        assert!(store.covering_in_round(&sig([4, 0, 1], 0), &mut scan));
        assert!(!store.covering_in_round(&sig([0, 3, 1], 0), &mut scan));
        assert!(!store.covering_in_round(&sig([4, 0, 1], 1), &mut scan));
        // Covered by the round's entry, so refused; a divisor of it replaces it.
        let refused = sig([4, 1, 0], 0);
        assert!(!store.insert_in_round(refused, SyzygySource::Koszul, &[], &mut work));
        // It divided nothing stored as the round began, so only the round's entries are swept.
        let divisor = sig([2, 0, 0], 0);
        assert!(store.insert_in_round(divisor, SyzygySource::Koszul, &[], &mut work));
        assert_eq!((work.calls, work.kept, work.dropped), (3, 2, 2));
        assert_eq!(store.len(), 2);
        assert!(store.covering_in_round(&sig([2, 0, 0], 0), &mut scan));
        // The dropped old entry keeps its place until the round ends.
        assert!(store.dropped_in_round(0, 0));
        assert!(!store.dropped_in_round(0, 1));
        assert_eq!(
            store.covering_live(&sig([5, 3, 0], 0), &mut scan),
            Some(SyzygySource::Koszul)
        );
        store.end_round();
        assert!(!store.dropped_in_round(0, 0));
        assert_eq!(
            store.covering(&sig([0, 3, 0], 0)),
            Some(SyzygySource::Koszul)
        );
        assert_eq!(
            store.covering_position(&sig([2, 3, 0], 0), &mut scan),
            Some((0, SyzygySource::Koszul))
        );
        assert_eq!(
            store.covering_position(&sig([2, 0, 0], 0), &mut scan),
            Some((1, SyzygySource::Koszul))
        );
        store.begin_round();
        assert!(!store.covering_in_round(&sig([2, 0, 0], 0), &mut scan));
    }
}

/// #1874: a round's drops of entries stored before it are marks, counted once however many of its
/// inserts divide the entry, and the store the round ends with is the serial inserts', entry for
/// entry and count for count, with and without the level index.
#[test]
fn test_syzygy_store_round_marks_drops_and_matches_serial_inserts() {
    use super::signature::{InsertWork, ScanWork};
    let sig = |e, index| Signature::new(monomial(e), index);
    let old = [
        (sig([4, 4, 0], 0), SyzygySource::ZeroRow),
        (sig([0, 0, 5], 0), SyzygySource::Koszul),
        (sig([3, 3, 1], 0), SyzygySource::ZeroRow),
    ];
    let round = [sig([2, 2, 0], 0), sig([1, 1, 0], 0), sig([0, 0, 2], 0)];
    let probes = [sig([4, 4, 5], 0), sig([3, 3, 1], 0), sig([1, 1, 3], 0)];
    for levels in [false, true] {
        let fresh = || {
            let mut store = if levels {
                SyzygyStore::<3>::with_levels(1)
            } else {
                SyzygyStore::<3>::new(1)
            };
            for (s, source) in old {
                assert!(store.insert(s, source));
            }
            store
        };
        let (mut serial, mut marked) = (fresh(), fresh());
        marked.begin_round();
        let mut scan = ScanWork::default();
        let drops: Vec<Vec<u32>> = round
            .iter()
            .map(|s| {
                let mut out = Vec::new();
                marked.dividing_positions(s, &mut scan, &mut out);
                out
            })
            .collect();
        assert_eq!(drops, [vec![0, 2], vec![0, 2], vec![1]]);
        let (mut expected, mut actual) = (InsertWork::default(), InsertWork::default());
        for (s, drops) in round.iter().zip(&drops) {
            let kept = serial.insert_counted(*s, SyzygySource::Koszul, &mut expected);
            assert_eq!(
                marked.insert_in_round(*s, SyzygySource::Koszul, drops, &mut actual),
                kept
            );
            assert_eq!(marked.len(), serial.len());
        }
        assert!(marked.dropped_in_round(0, 0) && marked.dropped_in_round(0, 1));
        for probe in &probes {
            assert_eq!(
                marked.covering_live(probe, &mut scan),
                serial.covering(probe)
            );
        }
        marked.end_round();
        let answered = |w: &InsertWork| {
            (
                w.calls,
                w.kept,
                w.dropped,
                w.covering.calls,
                w.covering.hits,
                w.sweep.calls,
                w.sweep.hits,
            )
        };
        assert_eq!(answered(&actual), answered(&expected));
        assert_eq!(marked.len(), 2);
        for probe in probes.iter().chain(&round) {
            assert_eq!(
                marked.covering_position(probe, &mut scan),
                serial.covering_position(probe, &mut scan)
            );
        }
    }
}

/// When two stored signatures cover a query, the earlier-inserted one names the source, also after
/// a removal compacts the bucket.
#[test]
fn test_syzygy_store_attributes_the_earliest_covering_entry() {
    let mut store = SyzygyStore::<3>::new(1);
    assert!(store.insert(Signature::new(monomial([5, 0, 0]), 0), SyzygySource::Koszul));
    assert!(store.insert(
        Signature::new(monomial([0, 1, 0]), 0),
        SyzygySource::ZeroRow
    ));
    assert!(store.insert(Signature::new(monomial([0, 0, 1]), 0), SyzygySource::Koszul));
    // Removes the first entry, so the zero-row entry becomes the earliest.
    assert!(store.insert(Signature::new(monomial([4, 0, 0]), 0), SyzygySource::Koszul));
    assert_eq!(store.len(), 3);
    let both = Signature::new(monomial([0, 1, 1]), 0);
    assert_eq!(store.covering(&both), Some(SyzygySource::ZeroRow));
    assert_eq!(
        store.covering(&Signature::new(monomial([4, 0, 1]), 0)),
        Some(SyzygySource::Koszul)
    );
}

/// Across more entries than one filter word holds, covering still names the earliest entry, in
/// the first word, a later word and the remainder.
#[test]
fn test_syzygy_store_finds_the_earliest_cover_past_one_word() {
    let mut store = SyzygyStore::<2>::new(1);
    for i in 0..20u32 {
        let source = if i % 3 == 0 {
            SyzygySource::ZeroRow
        } else {
            SyzygySource::Koszul
        };
        assert!(store.insert(Signature::new(monomial([i, 19 - i]), 0), source));
    }
    assert_eq!(store.len(), 20, "the entries are pairwise incomparable");
    let cover = |a, b| store.covering(&Signature::new(monomial([a, b]), 0));
    assert_eq!(cover(19, 19), Some(SyzygySource::ZeroRow), "entry 0");
    assert_eq!(cover(19, 18), Some(SyzygySource::Koszul), "entry 1");
    assert_eq!(cover(19, 10), Some(SyzygySource::ZeroRow), "entry 9");
    assert_eq!(cover(19, 1), Some(SyzygySource::ZeroRow), "entry 18");
    assert_eq!(cover(19, 0), Some(SyzygySource::Koszul), "entry 19");
    assert_eq!(cover(8, 9), None);
}

/// The divisibility mask sets, per variable band, one bit per exponent level up to the band width.
#[test]
fn test_mask_matches_its_per_level_definition() {
    fn reference<const N: usize>(m: &Monomial<N>) -> u64 {
        let band = (64 / N.max(1)).max(1);
        let mut mask = 0u64;
        for (v, &e) in m.exponents().iter().enumerate() {
            for k in 0..(e as usize).min(band) {
                if v * band + k < 64 {
                    mask |= 1 << (v * band + k);
                }
            }
        }
        mask
    }
    for e in 0..9u32 {
        let twelve = monomial([e, 0, 1, 2, 3, 4, 5, 6, 7, 8, e, 9]);
        assert_eq!(mask(&twelve), reference(&twelve));
        let one = monomial([e * 9]);
        assert_eq!(mask(&one), reference(&one));
        let seventy = Monomial::<70>::new(&[e; 70]);
        assert_eq!(mask(&seventy), reference(&seventy));
    }
}

/// Pair and rejection counts by mechanism on Eco-7 and Katsura-7 stay pinned, so bookkeeping
/// changes cannot move which pairs are rejected or why. Re-pinned for #961, whose promoted reducer
/// rows reduce in their own batch pairs a later batch used to take.
#[test]
fn test_rejection_counts_by_mechanism_are_pinned() {
    let counts = |s: &super::SigF4Statistics| {
        [
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.coefficient_products as usize,
            s.signature_basis_elements,
            s.syzygy_signatures,
        ]
    };
    let eco = sig_f4_reported(&eco::<7, Goldilocks>(), GREVLEX, &SigF4Options::default()).1;
    let katsura = sig_f4_reported(
        &katsura::<7, Goldilocks>(),
        GREVLEX,
        &SigF4Options::default(),
    )
    .1;
    assert_eq!(counts(&eco), ECO_7);
    assert_eq!(counts(&katsura), KATSURA_7);
}

const ECO_7: [usize; 13] = [2126, 19, 772, 629, 493, 120, 38, 92, 462, 26, 28322, 66, 57];
const KATSURA_7: [usize; 13] = [1030, 5, 417, 383, 137, 26, 19, 58, 377, 12, 79607, 46, 54];

/// Katsura-4 agrees with the shipping F4 over GF(32003) and Goldilocks under both graded orders.
#[test]
fn test_katsura_4_matches_f4() {
    for order in GRADED {
        agrees_with_f4(&katsura::<4, Zp32003>(), order);
        agrees_with_f4(&katsura::<4, Goldilocks>(), order);
    }
}

/// Small systems also equal the independent Buchberger reference, not only the shipping F4.
#[test]
fn test_small_systems_match_the_buchberger_reference() {
    for order in GRADED {
        let system = katsura::<3, Zp13>();
        assert_eq!(
            sig_f4_reported(&system, order, &checked_any_graded())
                .0
                .unwrap(),
            buchberger_reference(&system, order)
        );
        let system = cyclic::<3, Zp32003>();
        assert_eq!(
            sig_f4_reported(&system, order, &checked_any_graded())
                .0
                .unwrap(),
            buchberger_reference(&system, order)
        );
    }
}

/// Positive-dimensional cyclic-4 and the non-regular Eco-5 agree with the shipping F4.
#[test]
fn test_positive_dimensional_and_non_regular_inputs_match_f4() {
    agrees_with_f4(&cyclic::<4, Zp32003>(), GREVLEX);
    agrees_with_f4(&cyclic::<4, Goldilocks>(), GREVLEX);
    agrees_with_f4(&eco::<5, Goldilocks>(), GREVLEX);
}

/// Every predeclared correctness construction (RFC §10.1) agrees with F4 at both fields.
#[cfg(feature = "external-runners")]
#[test]
fn test_correctness_constructions_match_f4() {
    for construction in correctness_constructions() {
        match construction.variables() {
            4 => {
                agrees_with_f4(&construction.system::<4, Zp32003>(), GREVLEX);
                agrees_with_f4(&construction.system::<4, Goldilocks>(), GREVLEX);
            }
            10 => {
                agrees_with_f4(&construction.system::<10, Zp32003>(), GREVLEX);
                agrees_with_f4(&construction.system::<10, Goldilocks>(), GREVLEX);
            }
            n => panic!("no arity {n} instantiation for {}", construction.name),
        }
    }
}

/// The construction digests are pinned before any timing, as RFC §10.1 requires.
#[cfg(feature = "external-runners")]
#[test]
fn test_correctness_construction_digests_are_pinned() {
    let digests: Vec<(&str, u64, String)> = correctness_constructions()
        .iter()
        .flat_map(|c: &Construction| {
            [32_003, 18_446_744_069_414_584_321]
                .into_iter()
                .map(move |p| (c.name, p, c.instance(p).digest()))
        })
        .collect();
    let expected: Vec<(&str, u64, String)> = super::corpus::PINNED_DIGESTS
        .iter()
        .map(|(name, p, digest)| (*name, *p, digest.to_string()))
        .collect();
    assert_eq!(digests, expected);
}

/// Lex and other non-graded orders are refused with a typed error rather than computed.
#[test]
fn test_non_graded_orders_are_unsupported() {
    let system = katsura::<3, Zp13>();
    assert!(matches!(
        sig_f4(&system, MonomialOrder::Lexicographic),
        Err(SigF4Error::Unsupported { .. })
    ));
}

/// Graded-lex is refused unless the caller opts in (#1049): #961's memory and stall behaviour is
/// otherwise reachable by forcing the engine past the dispatcher.
#[test]
fn test_graded_lex_requires_opt_in() {
    let system = katsura::<3, Zp13>();
    let grlex = MonomialOrder::GradedLexicographic;
    assert!(matches!(
        sig_f4(&system, grlex),
        Err(SigF4Error::Unsupported { .. })
    ));
    let (result, _) = sig_f4_reported(&system, grlex, &SigF4Options::default());
    assert!(matches!(result, Err(SigF4Error::Unsupported { .. })));
    let opted_in = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            ..(SigF4Options::checked()).tuning
        },
        ..SigF4Options::checked()
    };
    let (result, _) = sig_f4_reported(&system, grlex, &opted_in);
    assert_eq!(result.unwrap(), f4(&system, grlex).unwrap());
}

/// Degenerate inputs follow F4's contract: zero ideal empty, inconsistent system `{1}`.
#[test]
fn test_degenerate_inputs_follow_the_f4_contract() {
    let zero = MultivariatePolynomial::<2, Zp13>::zero();
    assert_eq!(
        sig_f4(std::slice::from_ref(&zero), GREVLEX).unwrap(),
        Vec::new()
    );
    let x = MultivariatePolynomial::<2, Zp13>::parse("x", ["x", "y"]).unwrap();
    let x_minus_one = MultivariatePolynomial::<2, Zp13>::parse("x - 1", ["x", "y"]).unwrap();
    assert_eq!(
        sig_f4(&[x.clone(), x_minus_one, zero], GREVLEX).unwrap(),
        vec![MultivariatePolynomial::one()]
    );
    assert_eq!(
        sig_f4(&[x.clone(), x.scale(&Zp13::new(3))], GREVLEX).unwrap(),
        vec![x]
    );
}

/// A basis-size budget surfaces as the shipping F4's typed error.
#[test]
fn test_basis_budget_returns_a_typed_error() {
    let options = SigF4Options {
        max_basis_elements: Some(3),
        ..SigF4Options::default()
    };
    let (result, _) = sig_f4_reported(&katsura::<4, Zp32003>(), GREVLEX, &options);
    assert!(matches!(
        result,
        Err(SigF4Error::Budget(F4Error::TooManyBasisElements {
            limit: 3,
            ..
        }))
    ));
}

/// A zero wall budget stops after the first batch with the shipping F4's typed error.
#[test]
fn test_wall_budget_returns_a_typed_error() {
    let options = SigF4Options {
        max_wall_time: Some(std::time::Duration::ZERO),
        ..SigF4Options::default()
    };
    let (result, statistics) = sig_f4_reported(&katsura::<5, Zp32003>(), GREVLEX, &options);
    assert!(matches!(
        result,
        Err(SigF4Error::Budget(F4Error::TimeBudgetExceeded { .. }))
    ));
    assert_eq!(statistics.batches, 1, "one batch is always reduced");
}

/// #1271: the live budget charges the same bytes at every worker count and on either cascade, so
/// a budget of exactly the one-worker peak completes at any team size and one byte less refuses.
#[test]
fn test_live_budget_does_not_depend_on_the_worker_count() {
    fn independent<F: FiniteField>() {
        let system = katsura::<6, F>();
        let one = SigF4Options {
            workers: 1,
            parallel_cascade: false,
            ..SigF4Options::checked()
        };
        let (result, s) = sig_f4_reported(&system, GREVLEX, &one);
        let basis = result.expect("the default budget suffices");
        let peak = s.claim_peak_live_bytes;
        assert_eq!(s.claim_peak_scratch_bytes, 0, "one worker holds no scratch");
        for (workers, parallel_cascade) in
            [(1, true), (2, false), (4, true), (16, false), (16, true)]
        {
            let exact = SigF4Options {
                workers,
                parallel_cascade,
                max_live_bytes: Some(peak),
                ..SigF4Options::checked()
            };
            let (result, s) = sig_f4_reported(&system, GREVLEX, &exact);
            let label = format!("{workers} workers, parallel cascade {parallel_cascade}");
            assert_eq!(
                result.unwrap_or_else(|e| panic!("{label}: {e:?}")),
                basis,
                "{label}"
            );
            assert_eq!(s.claim_peak_live_bytes, peak, "{label}");
            assert!(s.claim_peak_scratch_bytes > 0, "{label}");
            let short = SigF4Options {
                max_live_bytes: Some(peak - 1),
                ..exact
            };
            let (result, _) = sig_f4_reported(&system, GREVLEX, &short);
            assert!(
                matches!(
                    result,
                    Err(SigF4Error::Budget(F4Error::TooManyLiveBytes { .. }))
                ),
                "{label}"
            );
        }
    }
    independent::<Zp32003>();
    independent::<Goldilocks>();
    independent::<Mersenne31>();
    independent::<Zp2147483647>();
}

/// #1384: over a 31-bit prime the lane's reuse rule is per worker, so a batch one worker reduces
/// in lane form sixteen reduce in field form. The charge does not depend on the form.
#[test]
fn test_live_charge_does_not_depend_on_the_lane() {
    fn charged<F: FiniteField>() {
        let system = katsura::<6, F>();
        let run = |workers| {
            let options = SigF4Options {
                workers,
                parallel_cascade: false,
                ..SigF4Options::checked()
            };
            sig_f4_reported(&system, GREVLEX, &options).1
        };
        let (one, sixteen) = (run(1), run(16));
        assert!(one.lane_batches > sixteen.lane_batches, "the teams differ");
        assert_eq!(one.claim_peak_live_bytes, sixteen.claim_peak_live_bytes);
    }
    charged::<Mersenne31>();
    charged::<Zp2147483647>();
}

/// The serial cascades (design 1 at one worker, design 2's pre-reduction at four) charge the live
/// budget (#962): a small limit is a typed refusal that abandons the batch unsettled, at two
/// fields, and a finished run reports a peak above it and within the default limit.
#[test]
fn test_serial_cascade_charges_the_live_budget() {
    fn charged<F: FiniteField>() {
        let system = katsura::<5, F>();
        for workers in [1, 4] {
            let serial = SigF4Options {
                workers,
                parallel_cascade: false,
                ..SigF4Options::checked()
            };
            let tight = SigF4Options {
                max_live_bytes: Some(2_000),
                ..serial.clone()
            };
            let (result, s) = sig_f4_reported(&system, GREVLEX, &tight);
            assert!(
                matches!(
                    result,
                    Err(SigF4Error::Budget(F4Error::TooManyLiveBytes {
                        limit: 2_000,
                        ..
                    }))
                ),
                "{workers} workers: {result:?}"
            );
            assert_eq!(
                s.batch_trace.len() + 1,
                s.batches,
                "the refused batch is abandoned before any target is settled"
            );
            let (result, s) = sig_f4_reported(&system, GREVLEX, &serial);
            result.expect("the default budget suffices");
            assert!(s.claim_peak_live_bytes > 2_000, "{workers} workers");
            assert!(s.claim_peak_live_bytes <= serial.max_live_bytes.expect("default is set"));
        }
    }
    charged::<Zp32003>();
    charged::<Goldilocks>();
}

/// The counters partition as RFC §10.1 reports them: zero-row work is part of the total.
#[test]
fn test_statistics_are_internally_consistent() {
    let (result, s) = sig_f4_reported(&katsura::<5, Zp32003>(), GREVLEX, &SigF4Options::default());
    let basis = result.unwrap();
    assert!(s.products_on_zero_rows + s.products_on_singular_rows <= s.coefficient_products);
    assert_eq!(s.zero_rows, s.reductions_to_zero);
    assert_eq!(
        s.rows_adding_no_rank,
        s.reductions_to_zero + s.singular_rows,
        "a target adds no rank when it ends zero or singular"
    );
    assert_eq!(s.signature_basis_elements, s.elements_added);
    assert!(s.signature_basis_elements >= basis.len());
    assert_eq!(s.reduced_basis_elements, basis.len());
    assert!(s.targets >= s.elements_added + s.rows_adding_no_rank);
    assert!(s.signature_metadata_bytes > 0);
}

/// Final interreduction runs in the engine's column space, not through polynomials, and its
/// reduced basis is the shipping F4's on every family and field here (#971 G2-2).
#[test]
fn test_interreduction_runs_in_the_engines_columns() {
    let (_, s) = sig_f4_reported(&katsura::<6, Zp32003>(), GREVLEX, &SigF4Options::default());
    assert!(s.interreduction_in_columns);
    assert!(s.interreduction_columns > 0);
    assert!(s.interreduction_rows >= s.reduced_basis_elements);
    assert!(s.interreduction_products > 0);
    agrees_with_f4(&katsura::<6, Goldilocks>(), GREVLEX);
    agrees_with_f4(&eco::<7, Wide>(), GREVLEX);
    agrees_with_f4(&cyclic::<5, Wide>(), MonomialOrder::GradedLexicographic);
    agrees_with_f4(&noon::<5, Zp32003>(), GREVLEX);
}

/// A seed is its own pivot (#1293): an input that is already a reduced basis needs no reducer
/// row, and no minimal element is built a second time at its own lead.
#[test]
fn test_interreduction_builds_no_second_row_at_a_seed_lead() {
    let one = Zp32003::new(1);
    let square = |i: usize| {
        let mut e = [0; 2];
        e[i] = 2;
        MultivariatePolynomial::new(&[(monomial(e), one), (Monomial::one(), -one)])
    };
    let system = [square(0), square(1)];
    let (basis, s) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    assert_eq!(basis.unwrap().len(), 2);
    assert!(s.interreduction_in_columns);
    assert_eq!((s.interreduction_rows, s.interreduction_products), (2, 0));
}

/// #1291: the column-space interreduction answers to the run's own limits: its matrix sides, and
/// the entries its live-byte budget pays for over the field, unbounded when that is `None`.
#[test]
fn test_column_interreduction_takes_the_runs_limits() {
    use super::engine::interreduction_limits;
    use crate::grobner::F4Options;
    let defaults = SigF4Options::default();
    let entry = F4Options::bytes_per_entry::<Goldilocks>();
    let limits = interreduction_limits::<Goldilocks>(&defaults);
    assert_eq!(
        (limits.rows, limits.columns),
        (defaults.max_matrix_rows, defaults.max_matrix_columns)
    );
    assert_eq!(
        limits.live_entries,
        defaults.max_live_bytes.unwrap() / entry
    );
    let raised = SigF4Options {
        max_live_bytes: Some(48 << 30),
        max_matrix_rows: 7,
        ..SigF4Options::default()
    };
    let limits = interreduction_limits::<Goldilocks>(&raised);
    assert_eq!((limits.rows, limits.live_entries), (7, (48 << 30) / entry));
    let unbounded = SigF4Options {
        max_live_bytes: None,
        ..SigF4Options::default()
    };
    assert_eq!(
        interreduction_limits::<Goldilocks>(&unbounded).live_entries,
        usize::MAX
    );
    let forced = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            interreduction_live_entries: Some(10),
            ..(raised).research
        },
        ..raised
    };
    assert_eq!(
        interreduction_limits::<Goldilocks>(&forced).live_entries,
        10
    );
}

/// A refused column-space interreduction falls back to the polynomial route with the same basis.
#[test]
fn test_refused_column_interreduction_falls_back_to_polynomials() {
    let system = katsura::<6, Goldilocks>();
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            interreduction_live_entries: Some(10),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    let (fallback, s) = sig_f4_reported(&system, GREVLEX, &options);
    assert!(!s.interreduction_in_columns);
    assert_eq!((s.interreduction_rows, s.interreduction_products), (0, 0));
    assert_eq!(fallback.unwrap(), f4(&system, GREVLEX).unwrap());
}

/// A raised column-space interreduction budget stays in columns and returns the same basis (#1272).
#[test]
fn test_raised_column_interreduction_budget_keeps_the_basis() {
    let system = katsura::<6, Goldilocks>();
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            interreduction_live_entries: Some(usize::MAX),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    let (raised, s) = sig_f4_reported(&system, GREVLEX, &options);
    assert!(s.interreduction_in_columns);
    assert_eq!(raised.unwrap(), f4(&system, GREVLEX).unwrap());
}

/// Hashing new elements' terms is clocked on its own, inside bookkeeping (#971 Gate C). Only
/// full terms carry hashes; id-backed terms have none to compute.
#[test]
fn test_element_hashing_is_clocked_inside_bookkeeping() {
    let full = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            id_terms: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (result, s) = sig_f4_reported(&katsura::<6, Zp32003>(), GREVLEX, &full);
    result.unwrap();
    assert!(s.element_hashing > std::time::Duration::ZERO);
    assert!(s.element_hashing <= s.bookkeeping);
}

/// Every criterion fires on Katsura-6, so the equality tests are not passing on a criterion-free
/// engine, and fewer targets reduce to zero than pairs are rejected.
#[test]
fn test_every_criterion_rejects_something_on_katsura_6() {
    let (result, s) = sig_f4_reported(&katsura::<6, Zp32003>(), GREVLEX, &SigF4Options::checked());
    result.unwrap();
    assert!(s.rejected_koszul > 0, "{s:?}");
    assert!(s.rejected_rewrite > 0, "{s:?}");
    assert!(s.rejected_product > 0, "{s:?}");
    assert!(s.reductions_to_zero < s.rejected_rewrite + s.rejected_koszul);
}

/// Design 2's parallel pre-reduction returns the same basis and does the same work-avoiding
/// decisions as the serial design 1, on a field that crosses threads.
#[test]
fn test_parallel_pre_reduction_matches_the_serial_engine() {
    let system = katsura::<6, Goldilocks>();
    let (serial, s) = sig_f4_reported(&system, GREVLEX, &SigF4Options::checked());
    let options = SigF4Options {
        workers: 4,
        ..SigF4Options::checked()
    };
    let (parallel, p) = sig_f4_reported(&system, GREVLEX, &options);
    assert_eq!(parallel.unwrap(), serial.unwrap());
    assert_eq!(
        (p.targets, p.reductions_to_zero, p.elements_added),
        (s.targets, s.reductions_to_zero, s.elements_added)
    );
    assert_eq!(p.rejected_rewrite, s.rejected_rewrite);
}

fn polynomial_strategy<F: FiniteField + 'static>(
    modulus: u64,
) -> impl Strategy<Value = MultivariatePolynomial<3, F>> {
    prop::collection::vec(((0u32..3, 0u32..3, 0u32..3), 1..modulus), 1..5).prop_map(|terms| {
        let terms: Vec<(Monomial<3>, F)> = terms
            .into_iter()
            .map(|((a, b, c), v)| (Monomial::new(&[a, b, c]), F::new(v)))
            .collect();
        MultivariatePolynomial::new(&terms)
    })
}

/// Interreduction sweeps tails against the fixed closure (#879), so its live entries never exceed
/// the built matrix plus one dense working row, and the basis still equals F4's.
#[test]
fn test_interreduction_never_grows_past_its_construction() {
    for system in [eco::<7, Goldilocks>(), katsura::<7, Goldilocks>()] {
        let expected = f4(&system, GREVLEX).unwrap();
        let (result, statistics) = sig_f4_reported(&system, GREVLEX, &SigF4Options::checked());
        assert_eq!(result.unwrap(), expected);
        assert!(statistics.interreduction_nonzeros > 0, "a matrix was built");
        assert!(
            statistics.interreduction_peak_nonzeros
                <= statistics.interreduction_nonzeros + statistics.interreduction_columns,
            "peak {} against {} built over {} columns",
            statistics.interreduction_peak_nonzeros,
            statistics.interreduction_nonzeros,
            statistics.interreduction_columns
        );
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    /// Random small systems over GF(13) agree with F4 under both graded orders.
    #[test]
    fn test_random_systems_over_gf13_match_f4(
        system in prop::collection::vec(polynomial_strategy::<Zp13>(13), 1..5),
        grlex in any::<bool>(),
    ) {
        let order = GRADED[usize::from(grlex)];
        let expected = f4(&system, order).unwrap();
        let actual = sig_f4_reported(&system, order, &checked_any_graded()).0.unwrap();
        prop_assert_eq!(actual, expected);
    }

    /// Random small systems over GF(32003) agree with F4 under grevlex.
    #[test]
    fn test_random_systems_over_gf32003_match_f4(
        system in prop::collection::vec(polynomial_strategy::<Zp32003>(32003), 2..6),
    ) {
        let expected = f4(&system, GREVLEX).unwrap();
        let actual = sig_f4_reported(&system, GREVLEX, &SigF4Options::checked()).0.unwrap();
        prop_assert_eq!(actual, expected);
    }
}

/// FNV-1a over a trace's text: stable across toolchains, unlike `DefaultHasher`.
fn fnv1a(text: &str) -> u64 {
    text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// Every batch's rows and outcomes, the reduced basis and the matrix shape, digested.
fn trace_digest<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) -> u64 {
    let (result, s) = sig_f4_reported(system, order, options);
    let basis = result.expect("signature engine finishes");
    let text = format!(
        "{:?}|{:?}|{:?}",
        s.batch_trace,
        basis,
        (
            s.targets,
            s.reducer_rows,
            s.coefficient_products,
            s.max_matrix_rows,
            s.max_matrix_columns
        )
    );
    fnv1a(&text)
}

type Wide = PrimeFieldElement64<18446744073709551263>;

/// Batch traces and reduced bases on every family here, and the wide prime, stay bit-identical to
/// the engine before #971's run-wide monomial table.
#[test]
fn test_batch_traces_are_pinned_across_families() {
    // The pins are the full signature runs; #1140's stop would end the graded-lex rows early.
    let checked = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            allow_graded_lex: true,
            lead_ideal_stop: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let cascade = SigF4Options {
        workers: 3,
        parallel_cascade: true,
        ..checked.clone()
    };
    let lex = MonomialOrder::GradedLexicographic;
    let digests = [
        trace_digest(&eco::<7, Goldilocks>(), GREVLEX, &checked),
        trace_digest(&eco::<8, Wide>(), GREVLEX, &checked),
        trace_digest(&katsura::<6, Wide>(), GREVLEX, &checked),
        trace_digest(&katsura::<7, Goldilocks>(), GREVLEX, &checked),
        trace_digest(&katsura::<5, Zp32003>(), lex, &checked),
        trace_digest(&cyclic::<5, Zp32003>(), GREVLEX, &checked),
        trace_digest(&cyclic::<5, Wide>(), lex, &checked),
        trace_digest(&noon::<5, Wide>(), GREVLEX, &checked),
        trace_digest(&reimer::<4, Zp32003>(), GREVLEX, &checked),
        trace_digest(&katsura::<6, Goldilocks>(), GREVLEX, &cascade),
        trace_digest(&eco::<9, Wide>(), GREVLEX, &checked),
        trace_digest(&katsura::<8, Wide>(), GREVLEX, &checked),
    ];
    assert_eq!(digests, PINNED_TRACES, "{digests:#x?}");
}

/// Re-pinned for #961: promoted reducer rows change the batches of every row whose engine run
/// promotes one; the reduced bases are unchanged. Earlier, re-pinned for #1056. The digest includes the reduced basis's `Debug` text. Before #1022 that
/// text listed terms in `HashMap` iteration order, which follows hashbrown's SIMD group width, so
/// these pins held on x86_64 only. #1022 made `Debug` canonical, which moved every digest and made
/// them the same on aarch64 and x86_64. The batch traces print no polynomial, so only the basis
/// part moved.
const PINNED_TRACES: [u64; 12] = [
    0x7aa4379e59afc74e,
    0x75ee21999af59906,
    0xa6e80d160fce6ba0,
    0x2cdd6ca4dc84f8f8,
    0x8b8760c931cc325a,
    0x5c758ef80a2bfee5,
    0x8a8d2a386756505b,
    0xee08298a80bbe28e,
    0x508de2381fee4a34,
    0x8b44df1ac45806d4,
    0x1ac9454fb8972d6d,
    0xfdd3f1c32a46b688,
];

/// Dense planted quadratics in `N` variables, `2N` equations: #945's family, small.
pub(super) fn dense_quadratics<const N: usize, F: FiniteField>(
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    use rand::{rngs::StdRng, Rng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(seed);
    let point: Vec<F> = (0..N).map(|_| F::new(rng.gen_range(0..u64::MAX))).collect();
    let mut support = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut e = [0; N];
            e[i] += 1;
            e[j] += 1;
            support.push(Monomial::new(&e));
        }
        let mut e = [0; N];
        e[i] = 1;
        support.push(Monomial::new(&e));
    }
    (0..2 * N)
        .map(|_| {
            let mut terms: Vec<(Monomial<N>, F)> = support
                .iter()
                .map(|m| (*m, F::new(rng.gen_range(1..u64::MAX))))
                .collect();
            let value = terms.iter().fold(F::zero(), |acc, (m, c)| {
                let mut v = *c;
                for (x, e) in point.iter().zip(m.exponents()) {
                    for _ in 0..*e {
                        v *= *x;
                    }
                }
                acc + v
            });
            terms.push((Monomial::new(&[0; N]), -value));
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn lane_agrees<const N: usize, F: FiniteField>(seed: u64) {
    let system = dense_quadratics::<N, F>(seed);
    for (workers, parallel_cascade) in [(1, false), (3, false), (4, true)] {
        let options = |small_prime_lane| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                check_signatures: true,
                ..(SigF4Options::default()).tuning
            },
            workers,
            parallel_cascade,
            small_prime_lane,
            ..SigF4Options::default()
        };
        let (field, field_stats) = sig_f4_reported(&system, GREVLEX, &options(false));
        let (lane, lane_stats) = sig_f4_reported(&system, GREVLEX, &options(true));
        assert_eq!(lane.unwrap(), field.unwrap(), "{workers} workers");
        // #945's corrective iteration: lane mode holds each pivot once, in lane form only.
        assert!(
            lane_stats.claim_peak_live_bytes <= field_stats.claim_peak_live_bytes,
            "{workers} workers: lane {} > field {} live bytes",
            lane_stats.claim_peak_live_bytes,
            field_stats.claim_peak_live_bytes
        );
        assert_eq!(
            (lane_stats.targets, lane_stats.elements_added),
            (field_stats.targets, field_stats.elements_added)
        );
    }
}

/// #945: the lane route returns the field route's basis on dense quadratics over GF(31) and
/// GF(32003), on design 1, design 2 and the parallel cascade, within the field route's live bytes.
#[test]
fn test_small_prime_lane_keeps_the_basis() {
    for seed in 0..3 {
        lane_agrees::<6, crate::fields::Zp31>(seed);
        lane_agrees::<6, Zp32003>(seed);
    }
}

/// #945: a field without a lane ignores the option.
#[test]
fn test_small_prime_lane_is_ignored_on_a_wide_field() {
    lane_agrees::<5, Goldilocks>(1);
}

/// #1843: the small lane is on by default, under its rule.
#[test]
fn test_small_prime_lane_is_on_by_default() {
    assert!(SigF4Options::default().small_prime_lane);
    assert!(checked_any_graded().small_prime_lane);
    assert_eq!(SigF4Options::default().small_prime_lane_min_reuse, 4);
}

/// #1183: the 31-bit lane's basis, targets and elements against the field route's, on design 1,
/// design 2 and the parallel cascade, with the lane forced on every batch and the small lane off.
/// Returns each run's lane and field peak live bytes.
fn prime31_lane_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> Vec<(usize, usize)> {
    let mut bytes = Vec::new();
    for (workers, parallel_cascade) in [(1, false), (3, false), (4, true)] {
        let options = |prime31_lane| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane,
                prime31_lane_min_reuse: 0,
                check_signatures: true,
                ..(SigF4Options::default()).tuning
            },
            small_prime_lane: false,
            workers,
            parallel_cascade,
            ..SigF4Options::default()
        };
        let (field, field_stats) = sig_f4_reported(system, GREVLEX, &options(false));
        let (lane, lane_stats) = sig_f4_reported(system, GREVLEX, &options(true));
        assert_eq!(lane.unwrap(), field.unwrap(), "{workers} workers");
        assert_eq!(field_stats.lane_batches, 0);
        assert_eq!(
            lane_stats.lane_batches > 0,
            crate::linalg::dispatch::LaneOptions::PRIME31
                .select::<F>()
                .is_some(),
            "{workers} workers"
        );
        assert_eq!(
            (lane_stats.targets, lane_stats.elements_added),
            (field_stats.targets, field_stats.elements_added)
        );
        bytes.push((
            lane_stats.claim_peak_live_bytes,
            field_stats.claim_peak_live_bytes,
        ));
    }
    bytes
}

/// #1183: the 31-bit lane keeps the basis over Mersenne31, BabyBear and KoalaBear, on dense
/// quadratics and on Katsura-5 and Eco-6.
#[test]
fn test_prime31_lane_keeps_the_basis() {
    use crate::fields::{BabyBear, KoalaBear, Mersenne31};
    for seed in 0..2 {
        prime31_lane_agrees(&dense_quadratics::<6, Mersenne31>(seed));
        prime31_lane_agrees(&dense_quadratics::<6, BabyBear>(seed));
        prime31_lane_agrees(&dense_quadratics::<6, KoalaBear>(seed));
    }
    prime31_lane_agrees(&katsura::<5, Mersenne31>());
    prime31_lane_agrees(&eco::<6, KoalaBear>());
}

/// #1183: over the `u64`-backed 2^31 - 1 the lane halves coefficient bytes, so it holds no more
/// live bytes than the field route.
#[test]
fn test_prime31_lane_on_a_u64_field_keeps_the_basis_within_its_bytes() {
    use crate::fields::Zp2147483647;
    for seed in 0..2 {
        for (lane, field) in prime31_lane_agrees(&dense_quadratics::<6, Zp2147483647>(seed)) {
            assert!(lane <= field, "lane {lane} > field {field} live bytes");
        }
    }
}

/// #1183: fields outside the 31-bit range ignore the option.
#[test]
fn test_prime31_lane_is_ignored_outside_its_range() {
    prime31_lane_agrees(&dense_quadratics::<5, Goldilocks>(1));
    prime31_lane_agrees(&dense_quadratics::<5, Zp32003>(1));
}

/// #1273: the 31-bit lane is on by default, under its rule.
#[test]
fn test_prime31_lane_is_on_by_default() {
    assert!(SigF4Options::default().prime31_lane);
    assert!(checked_any_graded().prime31_lane);
}

/// #1273: a default solve over BabyBear reduces batches in the lane and returns the basis the
/// run with the lane off returns.
#[test]
fn test_default_solve_over_babybear_takes_the_lane_and_keeps_the_basis() {
    use crate::fields::BabyBear;
    let system = katsura::<7, BabyBear>();
    let off = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (basis, statistics) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    let (field, field_statistics) = sig_f4_reported(&system, GREVLEX, &off);
    assert!(statistics.lane_batches > 0);
    assert_eq!(field_statistics.lane_batches, 0);
    assert_eq!(basis.unwrap(), field.unwrap());
}

/// The batches a run over `system` reduced in the 31-bit lane under `min_reuse`, after checking
/// its basis against the run with the lane off.
fn prime31_lane_batches<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    min_reuse: u32,
) -> (usize, usize) {
    prime31_lane_batches_at(system, min_reuse, 1)
}

/// [`prime31_lane_batches`] on `workers` workers.
fn prime31_lane_batches_at<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    min_reuse: u32,
    workers: usize,
) -> (usize, usize) {
    let options = |prime31_lane| SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane,
            prime31_lane_min_reuse: min_reuse,
            ..(SigF4Options::default()).tuning
        },
        workers,
        parallel_cascade: workers > 1,
        ..SigF4Options::default()
    };
    let (field, _) = sig_f4_reported(system, GREVLEX, &options(false));
    let (lane, statistics) = sig_f4_reported(system, GREVLEX, &options(true));
    assert_eq!(lane.unwrap(), field.unwrap());
    (statistics.lane_batches, statistics.batches)
}

/// #1273: the frozen rule (4 products per entry) keeps the lane off every Noon-6 batch, whose
/// reducers are used about once, and takes it on Katsura-7, whose reducers are reused; the basis
/// is the field route's on both.
#[test]
fn test_prime31_lane_rule_follows_reducer_reuse() {
    use crate::{fields::BabyBear, grobner::benchmark_systems::noon};
    assert_eq!(SigF4Options::default().prime31_lane_min_reuse, 4);
    assert_eq!(prime31_lane_batches(&noon::<6, BabyBear>(), 4).0, 0);
    let (lane, batches) = prime31_lane_batches(&katsura::<7, BabyBear>(), 4);
    assert!(0 < lane && lane < batches, "{lane} of {batches} batches");
}

/// #1273: the threshold is per worker. Putting a batch in lane form is serial and the products it
/// repays are spread over the team, so four workers admit fewer Katsura-7 batches than one, and
/// as many as one worker at four times the threshold.
#[test]
fn test_prime31_lane_rule_scales_with_the_workers() {
    use crate::fields::BabyBear;
    let system = katsura::<7, BabyBear>();
    let (one, _) = prime31_lane_batches_at(&system, 4, 1);
    let (four, _) = prime31_lane_batches_at(&system, 4, 4);
    assert!(four < one, "{four} batches at four workers, {one} at one");
    assert_eq!(prime31_lane_batches_at(&system, 1, 4).0, one);
}

// #1408: the 64-bit lane.

/// 2^64 - 59 and the first prime above 2^32, both held in Montgomery form.
type Gf59 = PrimeFieldElement64<18_446_744_073_709_551_557>;
type Above32 = PrimeFieldElement64<4_294_967_311>;

/// #1408: the 64-bit lane's basis, targets and elements against the field route's, on design 1,
/// design 2 and the parallel cascade, with the lane forced on every batch and the other two off.
fn prime64_lane_agrees<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
    for (workers, parallel_cascade) in [(1, false), (3, false), (4, true)] {
        let options = |prime64_lane| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                prime64_lane,
                prime64_lane_min_reuse: 0,
                check_signatures: true,
                ..(SigF4Options::default()).tuning
            },
            small_prime_lane: false,
            workers,
            parallel_cascade,
            ..SigF4Options::default()
        };
        let (field, field_stats) = sig_f4_reported(system, GREVLEX, &options(false));
        let (lane, lane_stats) = sig_f4_reported(system, GREVLEX, &options(true));
        assert_eq!(lane.unwrap(), field.unwrap(), "{workers} workers");
        assert_eq!(field_stats.lane_batches, 0);
        assert_eq!(
            lane_stats.lane_batches > 0,
            crate::linalg::dispatch::LaneOptions::PRIME64
                .select::<F>()
                .is_some(),
            "{workers} workers"
        );
        assert_eq!(
            (lane_stats.targets, lane_stats.elements_added),
            (field_stats.targets, field_stats.elements_added)
        );
    }
}

/// #1408: the 64-bit lane keeps the basis over Goldilocks, 2^64 - 59 and 2^32 + 15, on dense
/// quadratics and on Katsura-5 and Eco-6.
#[test]
fn test_prime64_lane_keeps_the_basis() {
    for seed in 0..2 {
        prime64_lane_agrees(&dense_quadratics::<6, Goldilocks>(seed));
        prime64_lane_agrees(&dense_quadratics::<6, Gf59>(seed));
        prime64_lane_agrees(&dense_quadratics::<6, Above32>(seed));
    }
    prime64_lane_agrees(&katsura::<5, Goldilocks>());
    prime64_lane_agrees(&eco::<6, Gf59>());
}

/// #1408: fields below 2^32 ignore the option.
#[test]
fn test_prime64_lane_is_ignored_outside_its_range() {
    use crate::fields::Zp2147483647;
    prime64_lane_agrees(&dense_quadratics::<5, Zp2147483647>(1));
    prime64_lane_agrees(&dense_quadratics::<5, Zp32003>(1));
}

/// #1408: the 64-bit lane takes the 31-bit lane's per-batch rule, with its own threshold: at four
/// products per entry it stays off every Noon-6 batch and takes some Katsura-7 batches, and the
/// basis is the field route's on both.
#[test]
fn test_prime64_lane_rule_follows_reducer_reuse() {
    assert_eq!(prime64_lane_batches(&noon::<6, Goldilocks>()).0, 0);
    let (lane, total) = prime64_lane_batches(&katsura::<7, Goldilocks>());
    assert!(0 < lane && lane < total, "{lane} of {total} batches");
}

/// The batches a run over `system` reduced in the 64-bit lane at four products per entry, after
/// checking its basis against the run with the lane off.
fn prime64_lane_batches<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> (usize, usize) {
    let options = |prime64_lane| SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime64_lane,
            prime64_lane_min_reuse: 4,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (field, _) = sig_f4_reported(system, GREVLEX, &options(false));
    let (lane, statistics) = sig_f4_reported(system, GREVLEX, &options(true));
    assert_eq!(lane.unwrap(), field.unwrap());
    (statistics.lane_batches, statistics.batches)
}

/// #1273: a zero threshold forces the lane on every batch that eliminates, the run's first
/// included, and an unreachable one keeps it off every batch.
#[test]
fn test_prime31_lane_min_reuse_bounds_the_rule() {
    use crate::fields::BabyBear;
    let system = katsura::<6, BabyBear>();
    let (forced, _) = prime31_lane_batches(&system, 0);
    let (ruled, _) = prime31_lane_batches(&system, 4);
    assert!(ruled < forced, "{ruled} ruled, {forced} forced");
    assert_eq!(prime31_lane_batches(&system, u32::MAX).0, 0);
}

/// The basis and `(scan_batches, lane_batches, batches)` of a run with `column_scan` set.
fn column_scan_run<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    column_scan: bool,
    workers: usize,
) -> (Vec<MultivariatePolynomial<N, F>>, (usize, usize, usize)) {
    let options = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            column_scan,
            ..(SigF4Options::default()).tuning
        },
        workers,
        parallel_cascade: workers > 1,
        ..SigF4Options::default()
    };
    let (basis, statistics) = sig_f4_reported(system, GREVLEX, &options);
    (
        basis.unwrap(),
        (
            statistics.scan_batches,
            statistics.lane_batches,
            statistics.batches,
        ),
    )
}

/// #1407: over a 64-bit field the column scan is on by default, takes some Katsura-7 batches and
/// never the first, and leaves the basis the touched-word route's, serially and on a team.
#[test]
fn test_column_scan_keeps_the_basis_over_goldilocks() {
    use crate::fields::Zp18446744069414584321 as Goldilocks;
    assert!(SigF4Options::default().column_scan);
    let system = katsura::<7, Goldilocks>();
    let (expected, (none, _, _)) = column_scan_run(&system, false, 1);
    assert_eq!(none, 0);
    for workers in [1, 4] {
        let (basis, (scans, lanes, batches)) = column_scan_run(&system, true, workers);
        assert_eq!(basis, expected, "{workers} workers");
        assert_eq!(lanes, 0);
        assert!(0 < scans && scans < batches, "{scans} of {batches} batches");
    }
}

/// #1407: Noon's batches are wide and spend few products on each target, so the rule scans a
/// smaller share of them than of Katsura's, and the basis is unchanged either way.
#[test]
fn test_column_scan_rule_scans_less_of_noon() {
    use crate::{fields::Zp18446744069414584321 as Goldilocks, grobner::benchmark_systems::noon};
    let system = noon::<6, Goldilocks>();
    let (expected, _) = column_scan_run(&system, false, 1);
    let (basis, (noon_scans, _, noon_batches)) = column_scan_run(&system, true, 1);
    assert_eq!(basis, expected);
    let (_, (scans, _, batches)) = column_scan_run(&katsura::<7, Goldilocks>(), true, 1);
    assert!(
        noon_scans * batches < scans * noon_batches,
        "Noon {noon_scans} of {noon_batches}, Katsura {scans} of {batches}"
    );
}

/// #1434: the run with the reducer search's lead index off against the default: the same pairs,
/// batches (rows and outcomes, term for term), counters and reduced basis. Returns the default
/// run's index queries; the other run must make none.
fn lead_index_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    workers: usize,
) -> u64 {
    let indexed = SigF4Options {
        workers,
        parallel_cascade: workers > 1,
        ..SigF4Options::default()
    };
    let scanning = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            lead_index: false,
            ..(indexed.clone()).tuning
        },
        ..indexed.clone()
    };
    let (expected, before) = sig_f4_reported(system, GREVLEX, &scanning);
    let (actual, after) = sig_f4_reported(system, GREVLEX, &indexed);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.elements_added,
            s.signature_basis_elements,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
    assert_eq!(
        before.lead_index_queries, 0,
        "the scanning run asked the index"
    );
    after.lead_index_queries
}

/// #1434: the lead index is on by default and is asked on Noon-7 and Katsura-8, and turning it off
/// changes no pair, batch, counter or basis, at a 64-bit and a 31-bit prime, serially and on a team.
#[test]
fn test_lead_index_keeps_the_batches_and_basis() {
    use crate::{
        fields::{Mersenne31, Zp18446744069414584321 as Goldilocks},
        grobner::benchmark_systems::noon,
    };
    assert!(SigF4Options::default().lead_index);
    for workers in [1, 4] {
        assert!(lead_index_agrees(&noon::<7, Goldilocks>(), workers) > 0);
        assert!(lead_index_agrees(&katsura::<8, Goldilocks>(), workers) > 0);
        assert!(lead_index_agrees(&noon::<7, Mersenne31>(), workers) > 0);
    }
}

/// #1407: a lane batch does not scan; the two counts are disjoint.
#[test]
fn test_column_scan_yields_to_the_lane() {
    use crate::fields::BabyBear;
    let (_, (scans, lanes, batches)) = column_scan_run(&katsura::<7, BabyBear>(), true, 1);
    assert!(
        lanes > 0 && scans + lanes <= batches,
        "{scans} + {lanes} of {batches}"
    );
}

/// #1240: the run with id-backed basis terms against the default, under `options`: the same
/// pairs, batches (rows and outcomes, term for term), counters and reduced basis. Returns the two
/// runs' basis term bytes, default first.
fn id_terms_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) -> (usize, usize) {
    let ids = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            id_terms: true,
            ..(options.clone()).tuning
        },
        ..options.clone()
    };
    let full = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            id_terms: false,
            ..(options.clone()).tuning
        },
        ..options.clone()
    };
    let (expected, before) = sig_f4_reported(system, order, &full);
    let (actual, after) = sig_f4_reported(system, order, &ids);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.reductions_to_zero,
            s.elements_added,
            s.signature_basis_elements,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            usize::from(s.interreduction_in_columns),
            usize::from(s.lead_ideal_stop),
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
    (
        before.signature_basis_term_bytes,
        after.signature_basis_term_bytes,
    )
}

/// #1240: id-backed terms keep every batch and basis on each family, field and cascade here, on
/// the graded-lex handoff, both lanes and the polynomial interreduction fallback.
#[test]
fn test_id_terms_keep_the_batches_and_basis() {
    use crate::fields::{Mersenne31, Zp31};
    let checked = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let design2 = SigF4Options {
        workers: 3,
        ..checked.clone()
    };
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..checked.clone()
    };
    let grlex = MonomialOrder::GradedLexicographic;
    let lex = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            ..(checked.clone()).tuning
        },
        ..checked.clone()
    };
    let lanes = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: true,
            ..(checked.clone()).tuning
        },
        small_prime_lane: true,
        ..checked.clone()
    };
    let fallback = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            interreduction_live_entries: Some(10),
            ..(checked.clone()).research
        },
        ..checked.clone()
    };
    id_terms_agree(&eco::<7, Goldilocks>(), GREVLEX, &checked);
    id_terms_agree(&eco::<8, Wide>(), GREVLEX, &design2);
    id_terms_agree(&katsura::<6, Wide>(), GREVLEX, &cascade);
    id_terms_agree(&katsura::<7, Goldilocks>(), GREVLEX, &checked);
    id_terms_agree(&katsura::<6, Zp32003>(), grlex, &lex);
    id_terms_agree(&cyclic::<5, Zp32003>(), GREVLEX, &checked);
    id_terms_agree(&cyclic::<6, Zp32003>(), grlex, &lex);
    id_terms_agree(&noon::<5, Wide>(), GREVLEX, &cascade);
    id_terms_agree(&reimer::<4, Zp32003>(), GREVLEX, &checked);
    id_terms_agree(&dense_quadratics::<6, Zp31>(2), GREVLEX, &lanes);
    id_terms_agree(&dense_quadratics::<6, Mersenne31>(1), GREVLEX, &lanes);
    id_terms_agree(&katsura::<6, Goldilocks>(), GREVLEX, &fallback);
    // The research instruments read products through the table under id-backed terms.
    #[cfg(feature = "research-adjacent")]
    for adjacent in [
        super::adjacent::AdjacentMode::Reuse,
        super::adjacent::AdjacentMode::Flat,
        super::adjacent::AdjacentMode::FlatGated,
    ] {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                adjacent,
                ..Default::default()
            },
            ..checked.clone()
        };
        id_terms_agree(&katsura::<6, Zp32003>(), GREVLEX, &options);
    }
}

/// #1240: id-backed terms hold the basis in a table id and a coefficient per term, which on a
/// 32-bit field is 8 bytes against the full terms' monomial, coefficient and hash.
#[test]
fn test_id_terms_shrink_the_basis_terms() {
    let system = dense_quadratics::<8, crate::fields::Zp31>(3);
    let (full, ids) = id_terms_agree(&system, GREVLEX, &SigF4Options::default());
    let (result, s) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    result.unwrap();
    let terms = s.signature_basis_terms;
    assert!(terms > 0);
    let per_term = size_of::<Monomial<8>>() + size_of::<crate::fields::Zp31>() + 8;
    assert!(
        full >= terms * per_term,
        "full {full} < {terms} × {per_term}"
    );
    assert!(ids >= terms * 8, "ids {ids} < {terms} × 8");
    assert!(ids < full / 4, "ids {ids} against full {full}");
}

/// #1415: the run whose reducer rows read their elements' coefficients against the same run with
/// a copy in every row, under `options`: the same pairs, batches (rows and outcomes, term for
/// term), counters and reduced basis.
fn shared_coefficients_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
) {
    let run = |shared_coefficients| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                shared_coefficients,
                check_signatures: true,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (expected, before) = run(false);
    let (actual, after) = run(true);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.signature_basis_term_bytes,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
}

/// #1415: reducer rows that read their elements' coefficients keep every batch, work counter and
/// basis at a 31-bit and a 64-bit prime, at one worker and four, in the lane and out of it, with
/// the column scan and without, and under full terms, where the switch has nothing to share.
#[test]
fn test_shared_coefficients_keep_the_batches_counters_and_basis() {
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    let serial = SigF4Options::default();
    let design2 = SigF4Options {
        workers: 4,
        ..serial.clone()
    };
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..serial.clone()
    };
    for options in [&serial, &design2, &cascade] {
        shared_coefficients_agree(&katsura::<7, Mersenne31>(), options);
        shared_coefficients_agree(&eco::<8, Mersenne31>(), options);
        shared_coefficients_agree(&katsura::<7, Prime64>(), options);
        shared_coefficients_agree(&eco::<8, Prime64>(), options);
        shared_coefficients_agree(&noon::<5, Goldilocks>(), options);
        let every_batch_in_the_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        shared_coefficients_agree(&katsura::<7, Mersenne31>(), &every_batch_in_the_lane);
        let no_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        shared_coefficients_agree(&katsura::<7, Mersenne31>(), &no_lane);
        let touched = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                column_scan: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        shared_coefficients_agree(&katsura::<7, Prime64>(), &touched);
        let full_terms = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                id_terms: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        shared_coefficients_agree(&katsura::<6, Prime64>(), &full_terms);
    }
}

/// #1542: the run whose shared reducer rows hold two-byte columns against the same run with four,
/// under `options`: the same pairs, batches, counters and reduced basis. Returns the two runs'
/// per-batch counts of what they hold.
fn narrow_columns_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
) -> (Vec<super::HeldBytes>, Vec<super::HeldBytes>) {
    layout_switch_agrees(system, options, |tuning, on| tuning.narrow_columns = on)
}

/// #1595: the run whose sparse 31-bit lane reducers read their element's coefficients against
/// the same run with lane-owned values, as [`narrow_columns_agree`].
fn shared_lane_reducers_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
) -> (Vec<super::HeldBytes>, Vec<super::HeldBytes>) {
    layout_switch_agrees(system, options, |tuning, on| {
        tuning.shared_lane_reducers = on
    })
}

/// A storage switch off and on under `options`: the same pairs, batches, counters and reduced
/// basis. Returns the two runs' per-batch counts of what they hold.
fn layout_switch_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
    set: fn(&mut crate::grobner::sigf4::SignatureTuning, bool),
) -> (Vec<super::HeldBytes>, Vec<super::HeldBytes>) {
    let run = |on| {
        let mut options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                check_signatures: true,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        set(&mut options.tuning, on);
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (expected, before) = run(false);
    let (actual, after) = run(true);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.signature_basis_term_bytes,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
    (before.held, after.held)
}

/// #1542: two-byte reducer columns keep every batch, work counter and basis at a 31-bit and a
/// 64-bit prime, at one worker and four, in the lane and out of it, with the column scan and
/// without, and without shared coefficients or id-backed terms, where there is nothing to narrow.
#[test]
fn test_narrow_columns_keep_the_batches_counters_and_basis() {
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    let serial = SigF4Options::default();
    let design2 = SigF4Options {
        workers: 4,
        ..serial.clone()
    };
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..serial.clone()
    };
    for options in [&serial, &design2, &cascade] {
        narrow_columns_agree(&katsura::<7, Mersenne31>(), options);
        narrow_columns_agree(&eco::<8, Mersenne31>(), options);
        narrow_columns_agree(&katsura::<7, Prime64>(), options);
        narrow_columns_agree(&eco::<8, Prime64>(), options);
        narrow_columns_agree(&noon::<5, Goldilocks>(), options);
        let every_batch_in_the_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        narrow_columns_agree(&katsura::<7, Mersenne31>(), &every_batch_in_the_lane);
        let no_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        narrow_columns_agree(&katsura::<7, Mersenne31>(), &no_lane);
        let touched = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                column_scan: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        narrow_columns_agree(&katsura::<7, Prime64>(), &touched);
        let copied = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                shared_coefficients: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        narrow_columns_agree(&katsura::<6, Prime64>(), &copied);
        let full_terms = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                id_terms: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        narrow_columns_agree(&katsura::<6, Prime64>(), &full_terms);
    }
}

/// #1542: with the switch, a field batch's shared reducer rows hold half the index bytes and
/// nothing else changes; without shared coefficients nothing is narrowed.
#[test]
fn test_narrow_columns_halve_the_shared_rows_indices() {
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    let (wide, narrow) = narrow_columns_agree(&eco::<8, Prime64>(), &SigF4Options::default());
    assert_eq!(wide.len(), narrow.len());
    assert!(wide.iter().any(|h| h.reducer_indices > 0));
    for (w, n) in wide.iter().zip(&narrow) {
        assert!(!w.lane);
        assert_eq!(n.reducer_indices * 2, w.reducer_indices, "{w:?}");
        assert_eq!(w.reducers - n.reducers, n.reducer_indices, "{w:?}");
        let rest = |h: &super::HeldBytes| super::HeldBytes {
            reducers: 0,
            reducer_indices: 0,
            ..*h
        };
        assert_eq!(rest(n), rest(w));
    }
    let copied = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            shared_coefficients: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (wide, narrow) = narrow_columns_agree(&eco::<8, Prime64>(), &copied);
    assert_eq!(wide, narrow);
    assert!(wide.iter().all(|h| h.reducer_indices == 0));
}

/// #1595: shared sparse lane reducers keep every batch, work counter and basis at 31-bit primes in
/// both element widths, at one worker and four and in the parallel cascade, with every batch in
/// the lane and with two-byte columns, and off the lane or at a 64-bit prime, where there is
/// nothing to share.
#[test]
fn test_shared_lane_reducers_keep_the_batches_counters_and_basis() {
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    let serial = SigF4Options::default();
    let design2 = SigF4Options {
        workers: 4,
        ..serial.clone()
    };
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..serial.clone()
    };
    for options in [&serial, &design2, &cascade] {
        let every_batch_in_the_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        let narrow = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                narrow_columns: true,
                ..(every_batch_in_the_lane.clone()).tuning
            },
            ..options.clone()
        };
        let no_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        for lane in [options, &every_batch_in_the_lane, &narrow] {
            shared_lane_reducers_agree(&katsura::<7, Mersenne31>(), lane);
            shared_lane_reducers_agree(&eco::<8, Zp2147483647>(), lane);
            shared_lane_reducers_agree(&katsura::<6, BabyBear>(), lane);
        }
        shared_lane_reducers_agree(&katsura::<7, Zp2147483647>(), &no_lane);
        shared_lane_reducers_agree(&katsura::<6, Prime64>(), options);
    }
}

/// #1595: with the switch, a lane batch's sparse reducers hold columns only, at two bytes when
/// the batch has at most 2^16 columns, so its reducer bytes fall and nothing else held changes.
#[test]
fn test_shared_lane_reducers_hold_columns_only() {
    let every_batch_in_the_lane = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (owned, shared) =
        shared_lane_reducers_agree(&eco::<8, Zp2147483647>(), &every_batch_in_the_lane);
    assert_eq!(owned.len(), shared.len());
    assert!(owned.iter().any(|h| h.lane && h.reducer_indices > 0));
    for (o, s) in owned.iter().zip(&shared) {
        let rest = |h: &super::HeldBytes| super::HeldBytes {
            reducers: 0,
            reducer_indices: 0,
            ..*h
        };
        assert_eq!(rest(s), rest(o), "{o:?}");
        if o.lane {
            // An owned sparse row holds a `u32` value per `u32` column; dense rows are unchanged.
            assert_eq!(
                s.reducers - s.reducer_indices,
                o.reducers - 2 * o.reducer_indices,
                "{o:?} {s:?}"
            );
        } else {
            assert_eq!(s, o);
        }
    }
    // Every batch fits two-byte columns: two bytes a column with the lead, against four without.
    assert!(owned.iter().all(|h| h.columns <= 1 << 16));
    let indices = |h: &[super::HeldBytes]| -> usize { h.iter().map(|h| h.reducer_indices).sum() };
    assert!(indices(&shared) < indices(&owned));
}

/// #1569: the run with packed monomial keys against the same run hashed, under `options` and
/// with `bits` a variable in place of `128 / N` where given: the same pairs, batches (rows and
/// outcomes, term for term), work counters and reduced basis. Returns whether the table was still
/// packed at the end.
fn packed_keys_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
    bits: Option<u32>,
) -> bool {
    let run = |packed_keys| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                packed_keys,
                check_signatures: true,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        super::table::PACKED_BITS.with(|b| b.set(bits));
        let out = sig_f4_reported(system, GREVLEX, &options);
        super::table::PACKED_BITS.with(|b| b.set(None));
        out
    };
    let (expected, before) = run(false);
    let (actual, after) = run(true);
    assert!(!before.table_packed, "the switch was off");
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.signature_basis_term_bytes,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
    after.table_packed
}

/// #1569: packed monomial keys keep every batch, work counter and basis on the kernel rows' small
/// siblings (Eco, Katsura, dense MQ) and on Noon, at a 31-bit and a 64-bit prime, serially and on
/// a team, in the lane and out of it, under full terms, and where the table falls back to hashing
/// part way through the run.
#[test]
fn test_packed_keys_keep_the_batches_counters_and_basis() {
    use crate::fields::BabyBear;
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    assert!(!SigF4Options::default().packed_keys);
    let serial = SigF4Options::default();
    let design2 = SigF4Options {
        workers: 4,
        ..serial.clone()
    };
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..serial.clone()
    };
    for options in [&serial, &design2, &cascade] {
        assert!(packed_keys_agree(&eco::<8, Mersenne31>(), options, None));
        assert!(packed_keys_agree(
            &katsura::<7, Mersenne31>(),
            options,
            None
        ));
        assert!(packed_keys_agree(&eco::<8, Prime64>(), options, None));
        assert!(packed_keys_agree(&noon::<5, Goldilocks>(), options, None));
    }
    for seed in 0..3 {
        assert!(packed_keys_agree(
            &dense_quadratics::<6, Mersenne31>(seed),
            &serial,
            None
        ));
        assert!(packed_keys_agree(
            &dense_quadratics::<6, BabyBear>(seed),
            &serial,
            None
        ));
    }
    let no_lane = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: false,
            ..(serial.clone()).tuning
        },
        ..serial.clone()
    };
    assert!(packed_keys_agree(
        &katsura::<7, Mersenne31>(),
        &no_lane,
        None
    ));
    let full_terms = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            id_terms: false,
            ..(serial.clone()).tuning
        },
        ..serial.clone()
    };
    assert!(packed_keys_agree(
        &katsura::<6, Prime64>(),
        &full_terms,
        None
    ));
    // Three bits a variable pack exponents up to 3: these runs fall back part way.
    for options in [&serial, &cascade, &full_terms] {
        assert!(!packed_keys_agree(
            &katsura::<7, Mersenne31>(),
            options,
            Some(3)
        ));
        assert!(!packed_keys_agree(
            &eco::<8, Mersenne31>(),
            options,
            Some(3)
        ));
    }
    assert!(!packed_keys_agree(
        &dense_quadratics::<6, Mersenne31>(1),
        &serial,
        Some(3)
    ));
}

/// #1607: the run with the band against the same run without, under `options`: the same pairs,
/// batches (rows and outcomes, term for term), work counters and reduced basis. Returns the rows
/// the band swept.
fn band_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
) -> usize {
    let run = |band| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                band,
                check_signatures: true,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (expected, before) = run(false);
    let (actual, after) = run(true);
    assert_eq!(before.band_rows, 0, "the switch was off");
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
    after.band_rows
}

/// #1610: the band is on by default, and a default one-worker solve over BabyBear sweeps rows and
/// returns the basis the run with the band off returns.
#[test]
fn test_the_band_is_on_by_default() {
    use crate::fields::BabyBear;
    assert!(SigF4Options::default().band);
    assert!(checked_any_graded().band);
    let system = katsura::<7, BabyBear>();
    let off = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            band: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (basis, statistics) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    let (alone, alone_statistics) = sig_f4_reported(&system, GREVLEX, &off);
    assert!(statistics.band_rows > 0);
    assert_eq!(alone_statistics.band_rows, 0);
    assert_eq!(basis.unwrap(), alone.unwrap());
}

/// #1607: the band keeps every batch, work counter and basis on the
/// kernel rows' small siblings (Eco, Katsura, Cyclic, dense MQ) and on Noon, at three 31-bit
/// primes, serially and on a team of four, with every batch forced into the lane and every lane
/// batch forced into a band, and on the step written without intrinsics.
#[test]
fn test_the_band_keeps_the_batches_counters_and_basis() {
    use crate::fields::{BabyBear, KoalaBear};
    let serial = SigF4Options::default();
    let design2 = SigF4Options {
        workers: 4,
        ..serial.clone()
    };
    // Every batch in the lane, and every lane batch swept however dense its reducers.
    let forced = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            ..(serial.clone()).tuning
        },
        lane_min_entries: 0,
        ..serial.clone()
    };
    let forced_team = SigF4Options {
        workers: 4,
        ..forced.clone()
    };
    for portable in [false, true] {
        crate::linalg::lane::FORCE_PORTABLE_BAND.with(|f| f.set(portable));
        for options in [&serial, &design2, &forced, &forced_team] {
            let swept = band_agrees(&eco::<8, Mersenne31>(), options)
                + band_agrees(&katsura::<7, Mersenne31>(), options)
                + band_agrees(&katsura::<7, BabyBear>(), options)
                + band_agrees(&eco::<8, KoalaBear>(), options)
                + band_agrees(&cyclic::<6, Mersenne31>(), options)
                + band_agrees(&noon::<5, BabyBear>(), options);
            assert!(swept > 0, "no row was swept: {options:?}");
            for seed in 0..3 {
                band_agrees(&dense_quadratics::<6, Mersenne31>(seed), options);
                band_agrees(&dense_quadratics::<6, BabyBear>(seed), options);
            }
        }
        // Forced, the dense family is swept too.
        assert!(band_agrees(&dense_quadratics::<6, Mersenne31>(0), &forced) > 0);
    }
    crate::linalg::lane::FORCE_PORTABLE_BAND.with(|f| f.set(false));
}

/// #1607: the band leaves alone what it does not cover, and the run is the run without it: a
/// 64-bit prime, a small prime, the 31-bit lane switched off, the parallel cascade with
/// `band_cascade` (#1641) off, and a batch whose zero rows the sketch settles.
#[test]
fn test_the_band_stays_out_of_what_it_does_not_cover() {
    use crate::fields::Zp31;
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    let forced = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            prime64_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            ..(SigF4Options::default()).tuning
        },
        lane_min_entries: 0,
        ..SigF4Options::default()
    };
    for workers in [1, 4] {
        let options = SigF4Options {
            workers,
            ..forced.clone()
        };
        assert_eq!(band_agrees(&eco::<8, Prime64>(), &options), 0);
        assert_eq!(band_agrees(&katsura::<7, Goldilocks>(), &options), 0);
        assert_eq!(band_agrees(&noon::<5, Goldilocks>(), &options), 0);
        let small = SigF4Options {
            small_prime_lane: true,
            ..options.clone()
        };
        assert_eq!(band_agrees(&katsura::<6, Zp31>(), &small), 0);
        let no_lane = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane: false,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        assert_eq!(band_agrees(&katsura::<7, Mersenne31>(), &no_lane), 0);
    }
    let cascade = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            band_cascade: false,
            ..(forced.clone()).tuning
        },
        workers: 4,
        parallel_cascade: true,
        ..forced.clone()
    };
    assert_eq!(band_agrees(&eco::<8, Mersenne31>(), &cascade), 0);
    assert_eq!(band_agrees(&katsura::<7, Mersenne31>(), &cascade), 0);
}

/// Chandrasekhar's H-equation collocated at `N` nodes with albedo 51/50, the panel's
/// `gen-chandrasekhar-h` family (`tools/m34_public_corpus.py`):
/// `2N H_i - c H_i sum_j i/(i+j) H_j - 2N`.
pub(super) fn chandrasekhar_h<const N: usize, F: FiniteField>() -> Vec<MultivariatePolynomial<N, F>>
{
    let albedo = F::new(51) * F::new(50).inverse();
    let nodes = F::new(2 * N as u64);
    (0..N)
        .map(|i| {
            let mut e = [0; N];
            e[i] = 1;
            let mut terms = vec![(Monomial::new(&e), nodes), (Monomial::new(&[0; N]), -nodes)];
            for j in 0..N {
                let mut product = e;
                product[j] += 1;
                let weight = F::new(i as u64 + 1) * F::new((i + j) as u64 + 2).inverse();
                terms.push((Monomial::new(&product), -(albedo * weight)));
            }
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// #1641: the parallel cascade with the band against the same cascade without and against the
/// serial pass, under `options` at `workers`. Against the cascade without: the same pairs,
/// batches (rows and outcomes, term for term), work counters, abandoned batches and reduced
/// basis. Against the serial pass: the same pairs, batches, outcome counters and reduced basis.
/// Returns the rows the cascade's band swept and the batches it abandoned at a promotion.
fn cascade_band_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
    workers: usize,
) -> (usize, usize) {
    let run = |workers, band_cascade| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                band_cascade,
                check_signatures: true,
                // #1140's stop is timed, so it may end the serial pass and the cascade apart.
                lead_ideal_stop: false,
                ..(options.clone()).tuning
            },
            workers,
            parallel_cascade: workers > 1,
            ..options.clone()
        };
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (serial_basis, serial) = run(1, false);
    let (expected, before) = run(workers, false);
    let (actual, after) = run(workers, true);
    assert_eq!(before.band_rows, 0, "the switch was off");
    let expected = expected.unwrap();
    assert_eq!(actual.unwrap(), expected, "bases differ");
    assert_eq!(
        expected,
        serial_basis.unwrap(),
        "the cascade left the serial basis"
    );
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    assert_eq!(
        after.pair_trace, serial.pair_trace,
        "queued pairs left the serial pass's"
    );
    assert_eq!(
        after.batch_trace, serial.batch_trace,
        "batches left the serial pass's"
    );
    let outcomes = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.zero_rows,
            s.singular_rows,
            s.syzygy_signatures,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    let work = |s: &super::SigF4Statistics| {
        [
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.lane_batches,
            s.scan_batches,
            s.claim_promotion_fallbacks,
            s.claim_peak_live_bytes,
        ]
    };
    assert_eq!(
        outcomes(&after),
        outcomes(&before),
        "outcome counters differ"
    );
    assert_eq!(work(&after), work(&before), "work counters differ");
    assert_eq!(
        outcomes(&after),
        outcomes(&serial),
        "outcome counters left the serial pass's"
    );
    (after.band_rows, after.claim_promotion_fallbacks)
}

/// #1641: the band in the parallel cascade keeps every batch, work counter and basis of the
/// cascade without it, and the serial pass's batches and basis, on the kernel rows' small
/// siblings (Eco, Katsura, Chandrasekhar-H, dense MQ, Noon) at 2, 4 and 8 workers: at 2^31 - 1,
/// BabyBear and KoalaBear with every batch forced into the lane and the band, at 2^31 - 1 under
/// the default thresholds, and at 2^64 - 59, where no band runs.
#[test]
fn test_the_cascade_band_keeps_the_batches_counters_and_basis() {
    use crate::fields::{BabyBear, KoalaBear};
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    fn family<F: FiniteField>(options: &SigF4Options) -> (usize, usize) {
        let (mut swept, mut abandoned) = (0, 0);
        for workers in [2, 4, 8] {
            for (rows, fallbacks) in [
                cascade_band_agrees(&eco::<8, F>(), options, workers),
                cascade_band_agrees(&katsura::<7, F>(), options, workers),
                cascade_band_agrees(&chandrasekhar_h::<6, F>(), options, workers),
                cascade_band_agrees(&dense_quadratics::<6, F>(1), options, workers),
                cascade_band_agrees(&noon::<5, F>(), options, workers),
            ] {
                // Forced into the lane and the band, every system has a batch the cascade sweeps.
                let forced = options.band && options.prime31_lane_min_reuse == 0;
                assert!(
                    rows > 0
                        || !forced
                        || crate::linalg::dispatch::LaneOptions::PRIME31
                            .select::<F>()
                            .is_none()
                );
                swept += rows;
                abandoned += fallbacks;
            }
        }
        (swept, abandoned)
    }
    // Every batch in the lane, and every lane batch swept however dense its reducers.
    let forced = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            prime64_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            ..(SigF4Options::default()).tuning
        },
        lane_min_entries: 0,
        ..SigF4Options::default()
    };
    let (swept, abandoned) = family::<Mersenne31>(&forced);
    assert!(
        swept > 0 && abandoned > 0,
        "{swept} rows, {abandoned} abandoned"
    );
    assert!(family::<BabyBear>(&forced).0 > 0);
    assert!(family::<KoalaBear>(&forced).0 > 0);
    family::<Mersenne31>(&SigF4Options::default());
    assert_eq!(family::<Prime64>(&forced).0, 0);
    // The switch needs the band it carries.
    let no_band = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            band: false,
            ..(forced.clone()).tuning
        },
        ..forced.clone()
    };
    assert_eq!(family::<Mersenne31>(&no_band).0, 0);
    // The step written without intrinsics, including claims taken by spawned workers.
    crate::linalg::lane::FORCE_PORTABLE_BAND.with(|f| f.set(true));
    assert!(cascade_band_agrees(&katsura::<7, Mersenne31>(), &forced, 2).0 > 0);
    crate::linalg::lane::FORCE_PORTABLE_BAND.with(|f| f.set(false));
}

/// #1641: the cascade's band is on by default, and a default run of the parallel cascade
/// sweeps its lane batches.
#[test]
fn test_the_cascade_band_is_on_by_default() {
    assert!(SigF4Options::default().band_cascade);
    assert!(SigF4Options::checked().band_cascade);
    let cascade = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            ..(SigF4Options::default()).tuning
        },
        workers: 4,
        parallel_cascade: true,
        lane_min_entries: 0,
        ..SigF4Options::default()
    };
    let (_, statistics) = sig_f4_reported(&katsura::<7, Mersenne31>(), GREVLEX, &cascade);
    assert!(statistics.band_rows > 0);
}

/// #1649: the parallel cascade with `keep_cascade` against the same cascade without it and
/// against the serial pass, under `options` at `workers`. Against the cascade without, whose
/// abandoned batches the serial pass makes: the same pairs, batches (rows and outcomes, term for
/// term), outcome counters, work counters and reduced basis, and every batch it abandoned either
/// kept or abandoned. Against the one-worker serial pass: the same pairs, batches, outcome
/// counters and reduced basis. Returns the batches kept and the batches still abandoned.
fn kept_cascade_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
    workers: usize,
) -> (usize, usize) {
    let run = |workers, keep_cascade| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                keep_cascade,
                check_signatures: true,
                // #1140's stop is timed, so it may end the serial pass and the cascade apart.
                lead_ideal_stop: false,
                ..(options.clone()).tuning
            },
            workers,
            parallel_cascade: workers > 1,
            ..options.clone()
        };
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (serial_basis, serial) = run(1, false);
    let (expected, before) = run(workers, false);
    let (actual, after) = run(workers, true);
    assert_eq!(before.claim_promotion_kept, 0, "the switch was off");
    let expected = expected.unwrap();
    assert_eq!(actual.unwrap(), expected, "bases differ");
    assert_eq!(
        expected,
        serial_basis.unwrap(),
        "the cascade left the serial basis"
    );
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    assert_eq!(
        after.pair_trace, serial.pair_trace,
        "queued pairs left the serial pass's"
    );
    assert_eq!(
        after.batch_trace, serial.batch_trace,
        "batches left the serial pass's"
    );
    let outcomes = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.zero_rows,
            s.singular_rows,
            s.rows_adding_no_rank,
            s.syzygy_signatures,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.interreduction_columns,
            s.interreduction_nonzeros,
        ]
    };
    let work = |s: &super::SigF4Statistics| {
        [
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.products_on_singular_rows as usize,
            s.lane_batches,
            s.scan_batches,
            s.band_rows,
            s.claim_peak_live_bytes,
        ]
    };
    assert_eq!(
        outcomes(&after),
        outcomes(&before),
        "outcome counters differ"
    );
    assert_eq!(work(&after), work(&before), "work counters differ");
    assert_eq!(
        outcomes(&after),
        outcomes(&serial),
        "outcome counters left the serial pass's"
    );
    assert_eq!(
        after.claim_promotion_kept + after.claim_promotion_fallbacks,
        before.claim_promotion_fallbacks,
        "a batch the cascade promotes in is kept or abandoned"
    );
    if after.claim_promotion_kept > 0 {
        assert!(
            after.claim_discarded_products < before.claim_discarded_products,
            "a kept batch's products are not discarded"
        );
    }
    (after.claim_promotion_kept, after.claim_promotion_fallbacks)
}

/// #1649: keeping the cascade's rows where no promoted row ends as an element keeps every
/// batch, work counter and basis, on the kernel rows' small siblings (Eco, Katsura,
/// Chandrasekhar-H, dense MQ, Noon) at 2, 4 and 8 workers: at 2^31 - 1, BabyBear, KoalaBear and
/// 2^64 - 59, alone and with the cascade's band, forced into the lane and under the default
/// thresholds. Some batch is kept and some batch still falls back.
#[test]
fn test_the_kept_cascade_keeps_the_batches_counters_and_basis() {
    use crate::fields::{BabyBear, KoalaBear};
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    fn family<F: FiniteField>(options: &SigF4Options) -> (usize, usize) {
        let (mut kept, mut abandoned) = (0, 0);
        for workers in [2, 4, 8] {
            for (k, a) in [
                kept_cascade_agrees(&eco::<8, F>(), options, workers),
                kept_cascade_agrees(&katsura::<7, F>(), options, workers),
                kept_cascade_agrees(&chandrasekhar_h::<6, F>(), options, workers),
                kept_cascade_agrees(&dense_quadratics::<6, F>(1), options, workers),
                kept_cascade_agrees(&noon::<5, F>(), options, workers),
            ] {
                kept += k;
                abandoned += a;
            }
        }
        (kept, abandoned)
    }
    let forced = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane_min_reuse: 0,
            prime64_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            ..(SigF4Options::default()).tuning
        },
        lane_min_entries: 0,
        ..SigF4Options::default()
    };
    for band_cascade in [false, true] {
        let forced = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                band_cascade,
                ..(forced.clone()).tuning
            },
            ..forced.clone()
        };
        let (kept, abandoned) = family::<Mersenne31>(&forced);
        assert!(
            kept > 0 && abandoned > 0,
            "{kept} kept, {abandoned} abandoned"
        );
        assert!(family::<BabyBear>(&forced).0 > 0);
        assert!(family::<KoalaBear>(&forced).0 > 0);
        assert!(family::<Prime64>(&forced).0 > 0);
        let default = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                band_cascade,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        assert!(family::<Mersenne31>(&default).0 > 0);
    }
    // Field rows: no lane at all.
    let field = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: false,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    assert!(family::<Mersenne31>(&field).0 > 0);
}

/// #1649: a kept batch discards none of the cascade's products, so with the switch on the
/// discarded products are those of the batches still abandoned and of their promoted rows, and
/// with it off every abandoned batch's.
#[test]
fn test_the_kept_cascade_discards_only_what_it_abandons() {
    let run = |keep_cascade| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                keep_cascade,
                ..(SigF4Options::default()).tuning
            },
            workers: 4,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        sig_f4_reported(&eco::<8, Mersenne31>(), GREVLEX, &options).1
    };
    let (off, on) = (run(false), run(true));
    assert!(off.claim_promotion_fallbacks > 0 && off.claim_discarded_products > 0);
    assert!(on.claim_promotion_kept > 0);
    if on.claim_promotion_fallbacks == 0 {
        assert_eq!(on.claim_discarded_products, 0);
    }
    let serial = SigF4Options::default();
    let (_, serial) = sig_f4_reported(&eco::<8, Mersenne31>(), GREVLEX, &serial);
    assert_eq!(
        (serial.claim_promotion_kept, serial.claim_discarded_products),
        (0, 0),
        "one worker runs no cascade"
    );
}

/// #1649: the switch is on by default, and a default run of the parallel cascade keeps batches.
#[test]
fn test_the_kept_cascade_is_on_by_default() {
    assert!(SigF4Options::default().keep_cascade);
    assert!(SigF4Options::checked().keep_cascade);
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..SigF4Options::default()
    };
    let (_, statistics) = sig_f4_reported(&eco::<8, Mersenne31>(), GREVLEX, &cascade);
    assert!(statistics.claim_promotion_kept > 0);
}

/// #1410: the run with `prefetch` against the same run without: the same pairs, batches, work
/// counters and reduced basis, and the prefetching arm issued hints.
fn table_prefetch_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    options: &SigF4Options,
    prefetch: super::TablePrefetch,
) {
    let run = |table_prefetch| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                table_prefetch,
                check_signatures: true,
                ..(options.clone()).tuning
            },
            ..options.clone()
        };
        sig_f4_reported(system, GREVLEX, &options)
    };
    let (expected, before) = run(super::TablePrefetch::Off);
    let (actual, after) = run(prefetch);
    assert_eq!(before.table_prefetches, 0, "the switch was off");
    // The symbolic-split instrument's row build issues no hint.
    assert!(after.table_prefetches > 0, "{prefetch:?} issued no hint");
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.signature_basis_term_bytes,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            s.signature_metadata_bytes,
        ]
    };
    assert_eq!(counts(&after), counts(&before), "counters differ");
}

/// #1410: prefetching the monomial table's lookups, rolling at several distances or batched,
/// keeps every batch, work counter and basis, under id-backed and full terms, serially and on a
/// team.
#[test]
fn test_table_prefetch_keeps_the_batches_counters_and_basis() {
    use super::TablePrefetch;
    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    assert_eq!(SigF4Options::default().table_prefetch, TablePrefetch::Off);
    let serial = SigF4Options::default();
    let cascade = SigF4Options {
        workers: 4,
        parallel_cascade: true,
        ..serial.clone()
    };
    let full_terms = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            id_terms: false,
            ..(serial.clone()).tuning
        },
        ..serial.clone()
    };
    let arms = [
        TablePrefetch::Rolling(1),
        TablePrefetch::Rolling(8),
        TablePrefetch::Rolling(64),
        TablePrefetch::Batched,
    ];
    for prefetch in arms {
        for options in [&serial, &cascade, &full_terms] {
            table_prefetch_agrees(&katsura::<7, Mersenne31>(), options, prefetch);
            table_prefetch_agrees(&eco::<8, Mersenne31>(), options, prefetch);
        }
        table_prefetch_agrees(&dense_quadratics::<6, Mersenne31>(0), &serial, prefetch);
        table_prefetch_agrees(&noon::<5, Goldilocks>(), &serial, prefetch);
        table_prefetch_agrees(&katsura::<6, Prime64>(), &serial, prefetch);
    }
}

/// #1415: shared reducer coefficients are on by default, on the forced engine and through the
/// dispatcher at every preset.
#[test]
fn test_shared_coefficients_are_on_by_default() {
    assert!(SigF4Options::default().shared_coefficients);
    for options in [
        crate::grobner::F4Options::conventional(),
        crate::grobner::F4Options::conventional(),
        crate::grobner::F4Options::baseline(),
    ] {
        assert!(options.signature.shared_coefficients);
        assert!(super::dispatch::signature_options::<Zp32003>(&options, 1).shared_coefficients);
    }
}

/// #1240: id-backed terms are the default, on the forced engine and through the dispatcher.
#[test]
fn test_id_terms_are_on_by_default() {
    assert!(SigF4Options::default().id_terms);
    assert!(checked_any_graded().id_terms);
    for options in [
        crate::grobner::F4Options::conventional(),
        crate::grobner::F4Options::conventional(),
        crate::grobner::F4Options::baseline(),
    ] {
        assert!(options.signature.id_terms);
        assert!(super::dispatch::signature_options::<Zp32003>(&options, 1).id_terms);
    }
}

/// #961: a reducer multiple of the batch's degree whose lead an element of smaller signature has
/// just taken is reduced in that batch, so on these inputs, which have no degree falls, every
/// signature degree is one batch. Before, the pair naming it waited for another batch of the same
/// degree: 14 batches over Katsura-7's 7 degrees, and 94 over Cyclic-6's 16.
#[test]
fn test_each_signature_degree_is_one_batch_without_degree_falls() {
    fn check<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>], name: &str) {
        let claim = SigF4Options {
            workers: 3,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        for options in [SigF4Options::default(), claim] {
            let (result, s) = sig_f4_reported(system, GREVLEX, &options);
            assert_eq!(result.unwrap(), f4(system, GREVLEX).unwrap(), "{name}");
            let degrees = &s.batch_degrees;
            assert!(
                degrees.windows(2).all(|w| w[0] < w[1]),
                "{name} at {} workers: batch degrees {degrees:?}",
                options.workers
            );
            assert!(
                s.promoted_reducers > 0,
                "{name}: no reducer row was promoted"
            );
        }
    }
    check(&katsura::<7, Goldilocks>(), "katsura-7");
    check(&cyclic::<6, Goldilocks>(), "cyclic-6");
}

/// #1140: under graded-lex the run hands off to conventional F4 once a signature degree adds no
/// new lead, the basis is still the shipping F4's, and the leads it handed over were complete.
#[test]
fn test_graded_lex_hands_off_once_the_leads_stop_changing() {
    fn check<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        name: &str,
        full_run: bool,
    ) {
        let grlex = MonomialOrder::GradedLexicographic;
        let stop = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                allow_graded_lex: true,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        let full = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                lead_ideal_stop: false,
                ..(stop.clone()).tuning
            },
            ..stop.clone()
        };
        let expected = f4(system, grlex).unwrap();
        let (stopped, s) = sig_f4_reported(system, grlex, &stop);
        assert_eq!(stopped.unwrap(), expected, "{name}: stopped basis");
        assert!(s.lead_ideal_stop, "{name}: the stop never fired");
        assert!(s.lead_ideal_complete, "{name}: F4 found a new lead");
        if !full_run {
            return;
        }
        let (ran, f) = sig_f4_reported(system, grlex, &full);
        assert_eq!(ran.unwrap(), expected, "{name}: full basis");
        assert!(!f.lead_ideal_stop, "{name}");
        assert!(
            s.batches < f.batches && s.elements_added < f.elements_added,
            "{name}: {} batches and {} elements with the stop, {} and {} without",
            s.batches,
            s.elements_added,
            f.batches,
            f.elements_added
        );
    }
    check(&katsura::<6, Zp32003>(), "katsura-6", true);
    check(&katsura::<5, Goldilocks>(), "katsura-5", true);
    check(&cyclic::<6, Zp32003>(), "cyclic-6", true);
    // Katsura-7's full graded-lex run takes seconds even optimized (#961).
    check(&katsura::<7, Zp32003>(), "katsura-7", false);
}

/// #1140: with fewer entries pending than minimal leads (eco-9's last quiet degree: 13 against
/// 119), the signature run finishes itself, and the basis is unchanged.
#[test]
fn test_graded_lex_finishes_itself_when_little_is_pending() {
    let system = eco::<9, Zp32003>();
    let grlex = MonomialOrder::GradedLexicographic;
    let options = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let (result, s) = sig_f4_reported(&system, grlex, &options);
    assert_eq!(result.unwrap(), f4(&system, grlex).unwrap());
    assert!(!s.lead_ideal_stop);
}

/// #1140: the handoff is graded-lex only, so a grevlex run never takes it.
#[test]
fn test_grevlex_never_hands_off() {
    let system = katsura::<6, Zp32003>();
    let (result, s) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    assert_eq!(result.unwrap(), f4(&system, GREVLEX).unwrap());
    assert!(!s.lead_ideal_stop);
}

/// #1140: a run that hands off still passes `certify` and the signature checks up to the handoff.
#[test]
fn test_lead_ideal_handoff_under_checked_options() {
    let system = katsura::<6, Zp32003>();
    let grlex = MonomialOrder::GradedLexicographic;
    let (result, s) = sig_f4_reported(&system, grlex, &checked_any_graded());
    assert_eq!(result.unwrap(), f4(&system, grlex).unwrap());
    assert!(s.lead_ideal_stop && s.lead_ideal_complete);
}

/// #1185: the pair bookkeeping against its pre-#1185 form (`SignatureResearch::reference_pairs`). The
/// same pending entries are queued in the same order, every criterion rejects the same count, the
/// batches and bases are identical, and the syzygy store keeps and drops the same entries; only
/// the Koszul inserts that were no-ops are gone.
fn assert_pairs_match_reference<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) {
    let reference = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            reference_pairs: true,
            ..(options.clone()).research
        },
        ..options.clone()
    };
    let (expected, before) = sig_f4_reported(system, order, &reference);
    let (actual, after) = sig_f4_reported(system, order, options);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.signature_basis_elements,
            s.syzygy_signatures,
            s.peak_pending,
        ]
    };
    assert_eq!(counts(&after), counts(&before));
    let (w, r) = (&after.pair_work, &before.pair_work);
    // A query that misses scans its whole bucket, which may hold one Koszul entry fewer now.
    let answered = |s: &super::signature::ScanWork| (s.calls, s.hits);
    assert_eq!(answered(&w.creation_queries), answered(&r.creation_queries));
    assert_eq!(w.selection_queries, r.selection_queries);
    assert_eq!(w.zero_row, r.zero_row);
    assert_eq!(
        (w.visited, w.pushed, w.rewriter_calls, w.rewriter_scanned),
        (r.visited, r.pushed, r.rewriter_calls, r.rewriter_scanned)
    );
    assert_eq!(
        (w.koszul.kept, w.koszul.dropped),
        (r.koszul.kept, r.koszul.dropped)
    );
    assert_eq!(w.koszul.calls + w.koszul_skipped, r.koszul.calls);
    assert_eq!(r.koszul_skipped, 0);
}

#[test]
fn test_pair_bookkeeping_matches_the_reference_across_families() {
    let checked = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let lex = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            lead_ideal_stop: false,
            ..(checked.clone()).tuning
        },
        ..checked.clone()
    };
    let grlex = MonomialOrder::GradedLexicographic;
    assert_pairs_match_reference(&eco::<7, Goldilocks>(), GREVLEX, &checked);
    assert_pairs_match_reference(&eco::<8, Wide>(), GREVLEX, &checked);
    assert_pairs_match_reference(&katsura::<7, Goldilocks>(), GREVLEX, &checked);
    assert_pairs_match_reference(&katsura::<5, Zp32003>(), grlex, &lex);
    assert_pairs_match_reference(&cyclic::<5, Zp32003>(), GREVLEX, &checked);
    assert_pairs_match_reference(&cyclic::<5, Wide>(), grlex, &lex);
    assert_pairs_match_reference(&noon::<5, Wide>(), GREVLEX, &checked);
    assert_pairs_match_reference(&reimer::<4, Zp32003>(), GREVLEX, &checked);
    assert_pairs_match_reference(&dense_quadratics::<6, Zp32003>(7), GREVLEX, &checked);
}

/// The parallel cascade settles zero rows in its own order; the pairs still match.
#[test]
fn test_pair_bookkeeping_matches_the_reference_under_the_parallel_cascade() {
    let cascade = SigF4Options {
        workers: 3,
        parallel_cascade: true,
        ..SigF4Options::default()
    };
    assert_pairs_match_reference(&katsura::<6, Goldilocks>(), GREVLEX, &cascade);
}

/// #1806: under `pairs_team` the same pending entries are queued in the same order, the batches
/// and bases are identical, the syzygy store keeps and drops the same entries, and every count
/// that is not a scan's length is the serial pair loop's, the split of creation-time rejections
/// between Koszul and zero-row entries included (#1874).
fn assert_pairs_team_matches_serial<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) {
    // Both arms name the switch, so the comparison does not move with its default.
    let with = |pairs_team| SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            pairs_team,
            ..(options.clone()).tuning
        },
        ..options.clone()
    };
    let (expected, before) = sig_f4_reported(system, order, &with(false));
    let (actual, after) = sig_f4_reported(system, order, &with(true));
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(before.pairs_team_blocks, 0);
    assert!(after.pairs_team_blocks > 0, "no block ran on the team");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.signature_basis_elements,
            s.syzygy_signatures,
            s.peak_pending,
        ]
    };
    assert_eq!(counts(&after), counts(&before));
    let (w, r) = (&after.pair_work, &before.pair_work);
    let answered = |s: &super::signature::ScanWork| (s.calls, s.hits);
    assert_eq!(answered(&w.creation_queries), answered(&r.creation_queries));
    assert_eq!(answered(&w.koszul.covering), answered(&r.koszul.covering));
    assert_eq!(answered(&w.koszul.sweep), answered(&r.koszul.sweep));
    assert_eq!(w.selection_queries, r.selection_queries);
    assert_eq!(w.zero_row, r.zero_row);
    assert_eq!(
        (w.visited, w.pushed, w.koszul_skipped, w.rewriter_calls),
        (r.visited, r.pushed, r.koszul_skipped, r.rewriter_calls)
    );
    assert_eq!(
        (w.koszul.calls, w.koszul.kept, w.koszul.dropped),
        (r.koszul.calls, r.koszul.kept, r.koszul.dropped)
    );
}

/// #1806: the team pair loop matches the serial one across families, orders, fields and worker
/// counts, with the signature checks on.
#[test]
fn test_pairs_team_matches_the_serial_pair_loop_across_families() {
    let at = |workers| SigF4Options {
        workers,
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let lex = |workers| SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            lead_ideal_stop: false,
            ..at(workers).tuning
        },
        ..at(workers)
    };
    let grlex = MonomialOrder::GradedLexicographic;
    assert_pairs_team_matches_serial(&eco::<7, Goldilocks>(), GREVLEX, &at(2));
    assert_pairs_team_matches_serial(&eco::<8, Wide>(), GREVLEX, &at(5));
    assert_pairs_team_matches_serial(&katsura::<7, Goldilocks>(), GREVLEX, &at(3));
    assert_pairs_team_matches_serial(&katsura::<5, Zp32003>(), grlex, &lex(4));
    assert_pairs_team_matches_serial(&cyclic::<5, Zp32003>(), GREVLEX, &at(3));
    assert_pairs_team_matches_serial(&noon::<5, Wide>(), GREVLEX, &at(8));
    assert_pairs_team_matches_serial(&reimer::<4, Zp32003>(), GREVLEX, &at(2));
    assert_pairs_team_matches_serial(&dense_quadratics::<6, Zp32003>(7), GREVLEX, &at(4));
}

/// #1874: with the team on, the pair bookkeeping matches its pre-#1185 oracle, whose rejection
/// counts are split by the earliest covering entry; and with the level index the team still
/// matches the serial loop.
#[test]
fn test_pairs_team_matches_the_reference_and_the_level_index() {
    let at = |workers, syzygy_levels| SigF4Options {
        workers,
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            pairs_team: true,
            syzygy_levels,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    assert_pairs_match_reference(&eco::<8, Wide>(), GREVLEX, &at(5, false));
    assert_pairs_match_reference(&cyclic::<5, Zp32003>(), GREVLEX, &at(3, false));
    assert_pairs_match_reference(&dense_quadratics::<6, Zp32003>(7), GREVLEX, &at(4, false));
    let levels = |workers| SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            pairs_team: false,
            ..at(workers, true).tuning
        },
        ..at(workers, true)
    };
    assert_pairs_team_matches_serial(&eco::<8, Wide>(), GREVLEX, &levels(5));
    assert_pairs_team_matches_serial(&katsura::<7, Goldilocks>(), GREVLEX, &levels(3));
    assert_pairs_team_matches_serial(&dense_quadratics::<6, Zp32003>(7), GREVLEX, &levels(4));
}

/// #1806, #1874: the switch is on by default and does nothing at one worker.
#[test]
fn test_pairs_team_is_on_by_default_and_ignored_at_one_worker() {
    let on = SigF4Options::default();
    assert!(on.pairs_team);
    assert_eq!(on.workers, 1);
    let (result, s) = sig_f4_reported(&katsura::<6, Zp32003>(), GREVLEX, &on);
    result.unwrap();
    assert_eq!(s.pairs_team_blocks, 0);
}

/// #1185's counters add up: every created pair is rejected by the product criterion or queried,
/// every query that misses is queued, and every Koszul signature is offered or skipped.
#[test]
fn test_pair_work_counts_add_up() {
    let (result, s) = sig_f4_reported(&katsura::<7, Zp32003>(), GREVLEX, &SigF4Options::default());
    result.unwrap();
    let w = &s.pair_work;
    let n = s.signature_basis_elements as u64;
    assert_eq!(w.visited, n * (n - 1) / 2);
    assert_eq!(w.visited, (s.pairs_created + s.pairs_singular) as u64);
    assert_eq!(
        s.pairs_created as u64,
        s.rejected_product as u64 + w.creation_queries.calls
    );
    assert_eq!(w.pushed, w.creation_queries.calls - w.creation_queries.hits);
    assert_eq!(w.koszul.calls + w.koszul_skipped, s.pairs_created as u64);
    assert_eq!(w.koszul_skipped, w.creation_queries.hits);
    assert_eq!(
        (s.rejected_koszul + s.rejected_zero_row) as u64,
        w.creation_queries.hits + w.selection_queries.hits
    );
    assert_eq!(w.zero_row.calls, s.zero_rows as u64);
    assert!(w.creation_queries.masks >= w.creation_queries.divisibility);
    assert!(w.creation_queries.divisibility >= w.creation_queries.hits);
    assert!(s.bookkeeping_select <= s.bookkeeping);
}

/// #1609: elimination's serial ends are clocked at every worker count, design 2's parallel pass
/// wherever a batch takes it, and with the cascade's two passes they stay inside the elimination
/// clock.
#[test]
fn test_elimination_setup_and_settle_clocks_lie_inside_elimination() {
    for (workers, parallel_cascade) in [(1, false), (3, true), (3, false)] {
        let options = SigF4Options {
            workers,
            parallel_cascade,
            ..SigF4Options::default()
        };
        let (result, s) = sig_f4_reported(&eco::<7, Zp32003>(), GREVLEX, &options);
        result.unwrap();
        let case = format!("{workers} workers, cascade {parallel_cascade}");
        assert!(!s.elimination_setup.is_zero(), "{case}");
        assert!(!s.elimination_settle.is_zero(), "{case}");
        let clocked = s.elimination_setup
            + s.elimination_settle
            + s.claim_phase_a
            + s.claim_cascade
            + s.elimination_prereduce;
        assert!(clocked <= s.elimination, "{case}");
        assert_eq!(s.claim_cascade.is_zero(), !parallel_cascade, "{case}");
        // Design 2's pass runs on every batch without the cascade, and with it only on a batch
        // redone after a promotion.
        let prereduces = if parallel_cascade {
            s.claim_promotion_fallbacks > 0
        } else {
            workers > 1
        };
        assert_eq!(!s.elimination_prereduce.is_zero(), prereduces, "{case}");
    }
}

/// #1185: the store against a naive model on random inserts and queries: an insert is kept iff no
/// stored entry divides it (whatever order the store scans in), it drops exactly its multiples,
/// and a query reports the earliest dividing entry's source.
#[test]
fn test_syzygy_store_matches_a_naive_model() {
    use rand::{rngs::StdRng, Rng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(1185);
    for _ in 0..20 {
        let mut store = SyzygyStore::<3>::new(2);
        let mut model: Vec<(Signature<3>, SyzygySource)> = Vec::new();
        for _ in 0..300 {
            let s = Signature::new(
                monomial([
                    rng.gen_range(0..6),
                    rng.gen_range(0..6),
                    rng.gen_range(0..6),
                ]),
                rng.gen_range(0..2),
            );
            let source = if rng.gen_bool(0.5) {
                SyzygySource::Koszul
            } else {
                SyzygySource::ZeroRow
            };
            let expected = model
                .iter()
                .find(|(e, _)| e.divides(&s))
                .map(|&(_, src)| src);
            assert_eq!(store.covering(&s), expected);
            if rng.gen_bool(0.5) {
                let kept = expected.is_none();
                assert_eq!(store.insert(s, source), kept);
                if kept {
                    model.retain(|(e, _)| !s.divides(e));
                    model.push((s, source));
                }
            }
            assert_eq!(store.len(), model.len());
        }
    }
}

/// #1570: the exponent-level index answers every query and insert as the mask scan does, through
/// enough drops to rebuild it, and counts the same calls, hits, kept and dropped entries.
#[test]
fn test_syzygy_level_index_matches_the_mask_scan() {
    use rand::{rngs::StdRng, Rng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(1570);
    const STEPS: u32 = 3000;
    for round in 0..12 {
        let top = if round % 2 == 0 { 6 } else { 16 };
        let mut plain = SyzygyStore::<4>::new(3);
        let mut levels = SyzygyStore::<4>::with_levels(3);
        let (mut pw, mut lw) = (Default::default(), Default::default());
        let (mut pq, mut lq) = (Default::default(), Default::default());
        for step in 0..STEPS {
            // The exponents' range shrinks over the run, so later entries divide earlier ones.
            let high = 1 + top * (STEPS - step) / STEPS;
            let mut e = [0u32; 4];
            for x in &mut e {
                *x = rng.gen_range(0..=high);
            }
            let s = Signature::new(Monomial::new(&e), rng.gen_range(0..3));
            let source = if rng.gen_bool(0.5) {
                SyzygySource::Koszul
            } else {
                SyzygySource::ZeroRow
            };
            assert_eq!(
                levels.covering_counted(&s, &mut lq),
                plain.covering_counted(&s, &mut pq)
            );
            if rng.gen_bool(0.4) {
                assert_eq!(
                    levels.insert_counted(s, source, &mut lw),
                    plain.insert_counted(s, source, &mut pw)
                );
            }
            assert_eq!(levels.len(), plain.len());
        }
        let answered = |w: &super::signature::ScanWork| (w.calls, w.hits);
        let inserted = |w: &super::signature::InsertWork| {
            (w.calls, answered(&w.covering), w.sweep, w.kept, w.dropped)
        };
        assert_eq!(answered(&lq), answered(&pq));
        assert_eq!(inserted(&lw), inserted(&pw));
    }
}

/// #1570: a drop of more than a word's worth of entries rebuilds the level index, and the rebuilt
/// index answers as the mask scan does, sources and order included.
#[test]
fn test_syzygy_level_index_answers_after_a_rebuild() {
    let mut plain = SyzygyStore::<3>::new(1);
    let mut levels = SyzygyStore::<3>::with_levels(1);
    let sig = |a, b, c| Signature::new(monomial([a, b, c]), 0);
    for a in 0..200 {
        let source = if a % 3 == 0 {
            SyzygySource::ZeroRow
        } else {
            SyzygySource::Koszul
        };
        assert!(plain.insert(sig(a, 199 - a, 1), source));
        assert!(levels.insert(sig(a, 199 - a, 1), source));
    }
    // y^100 divides the entries with a < 100.
    assert!(plain.insert(sig(0, 100, 0), SyzygySource::Koszul));
    assert!(levels.insert(sig(0, 100, 0), SyzygySource::Koszul));
    assert_eq!(levels.len(), 101);
    assert_eq!(levels.dead_levels(), 0, "the index was not rebuilt");
    for a in (0..220).step_by(3) {
        for b in (0..220).step_by(7) {
            for c in 0..3 {
                let t = sig(a, b, c);
                assert_eq!(levels.covering(&t), plain.covering(&t), "{t:?}");
            }
        }
    }
}

/// #1570: with [`super::SignatureTuning::syzygy_levels`] every run is the plain store's: the bases, the
/// queued pairs in order, the batches, every count by criterion and the store's answers, kept and
/// dropped entries. Only the masks and divisibility tests of the covering scans differ.
fn assert_syzygy_levels_change_nothing<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
) {
    let indexed = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            syzygy_levels: true,
            ..(options.clone()).tuning
        },
        ..options.clone()
    };
    let (expected, before) = sig_f4_reported(system, order, options);
    let (actual, after) = sig_f4_reported(system, order, &indexed);
    assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
    assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
    assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
    let counts = |s: &super::SigF4Statistics| {
        [
            s.batches,
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.promoted_reducers,
            s.reducer_rows,
            s.reductions_to_zero,
            s.singular_rows,
            s.coefficient_products as usize,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.elements_added,
            s.signature_basis_elements,
            s.reduced_basis_elements,
            s.syzygy_signatures,
            s.peak_pending,
            s.interreduction_products as usize,
        ]
    };
    assert_eq!(counts(&after), counts(&before));
    let (w, r) = (&after.pair_work, &before.pair_work);
    let answered = |s: &super::signature::ScanWork| (s.calls, s.hits);
    let inserted = |s: &super::signature::InsertWork| {
        (s.calls, answered(&s.covering), s.sweep, s.kept, s.dropped)
    };
    assert_eq!(answered(&w.creation_queries), answered(&r.creation_queries));
    assert_eq!(
        answered(&w.selection_queries),
        answered(&r.selection_queries)
    );
    assert_eq!(inserted(&w.koszul), inserted(&r.koszul));
    assert_eq!(inserted(&w.zero_row), inserted(&r.zero_row));
    assert_eq!(
        (
            w.visited,
            w.koszul_skipped,
            w.pushed,
            w.rewriter_calls,
            w.rewriter_scanned,
            w.rewriter_divisibility
        ),
        (
            r.visited,
            r.koszul_skipped,
            r.pushed,
            r.rewriter_calls,
            r.rewriter_scanned,
            r.rewriter_divisibility
        )
    );
}

#[test]
fn test_syzygy_levels_change_nothing_across_families() {
    let checked = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            check_signatures: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let lex = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            allow_graded_lex: true,
            lead_ideal_stop: false,
            ..(checked.clone()).tuning
        },
        ..checked.clone()
    };
    let grlex = MonomialOrder::GradedLexicographic;
    let plain = SigF4Options::default();
    assert_syzygy_levels_change_nothing(&eco::<7, Goldilocks>(), GREVLEX, &plain);
    assert_syzygy_levels_change_nothing(&katsura::<7, Goldilocks>(), GREVLEX, &plain);
    assert_syzygy_levels_change_nothing(&eco::<8, Wide>(), GREVLEX, &checked);
    assert_syzygy_levels_change_nothing(&katsura::<7, Zp2147483647>(), GREVLEX, &checked);
    assert_syzygy_levels_change_nothing(&katsura::<5, Zp32003>(), grlex, &lex);
    assert_syzygy_levels_change_nothing(&cyclic::<5, Zp32003>(), GREVLEX, &checked);
    assert_syzygy_levels_change_nothing(&cyclic::<5, Wide>(), grlex, &lex);
    assert_syzygy_levels_change_nothing(&noon::<5, Wide>(), GREVLEX, &checked);
    assert_syzygy_levels_change_nothing(&reimer::<4, Zp32003>(), GREVLEX, &checked);
    assert_syzygy_levels_change_nothing(&dense_quadratics::<6, Zp2147483647>(7), GREVLEX, &checked);
    let cascade = SigF4Options {
        workers: 3,
        parallel_cascade: true,
        ..SigF4Options::default()
    };
    assert_syzygy_levels_change_nothing(&katsura::<6, Goldilocks>(), GREVLEX, &cascade);
}

/// The pinned Eco-7 and Katsura-7 counts hold with the index on.
#[test]
fn test_rejection_counts_by_mechanism_are_pinned_with_syzygy_levels() {
    let options = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            syzygy_levels: true,
            ..(SigF4Options::default()).tuning
        },
        ..SigF4Options::default()
    };
    let counts = |s: &super::SigF4Statistics| {
        [
            s.pairs_created,
            s.pairs_singular,
            s.rejected_product,
            s.rejected_koszul,
            s.rejected_zero_row,
            s.rejected_rewrite,
            s.rejected_duplicate,
            s.targets,
            s.reducer_rows,
            s.reductions_to_zero,
            s.coefficient_products as usize,
            s.signature_basis_elements,
            s.syzygy_signatures,
        ]
    };
    let eco = sig_f4_reported(&eco::<7, Goldilocks>(), GREVLEX, &options).1;
    let katsura = sig_f4_reported(&katsura::<7, Goldilocks>(), GREVLEX, &options).1;
    assert_eq!(counts(&eco), ECO_7);
    assert_eq!(counts(&katsura), KATSURA_7);
}

/// #1076: a run carried into conventional F4 at a fixed degree, by restart or continue, returns
/// shipping F4's basis and reports the handoff it made.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_carried_runs_return_the_shipping_basis() {
    use super::carry::{Boundary, Carry, CarryMode};
    fn check<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>], degree: u64) {
        let expected = f4(system, GREVLEX).expect("shipping F4 finishes");
        for mode in [CarryMode::Restart, CarryMode::Continue] {
            let options = SigF4Options {
                research: crate::grobner::sigf4::SignatureResearch {
                    carry: Some(Carry {
                        boundary: Boundary::Degree(degree),
                        mode,
                    }),
                    ..(SigF4Options::default()).research
                },
                ..SigF4Options::default()
            };
            let (result, statistics) = sig_f4_reported(system, GREVLEX, &options);
            assert_eq!(result.expect("carried run finishes"), expected, "{mode:?}");
            let report = statistics
                .carry
                .expect("the boundary is reached with work left");
            assert!(report.degree >= degree, "{mode:?}: {report:?}");
            let inputs = system.len();
            match mode {
                CarryMode::Restart => assert_eq!(report.seed, inputs),
                CarryMode::Continue => assert!(report.seed > inputs, "{report:?}"),
            }
        }
    }
    check(&cyclic::<6, Zp32003>(), 4);
    check(&katsura::<6, Zp32003>(), 3);
}

/// #2258: a prefix's seed holds elements beyond the inputs and conventional F4 over it returns
/// the shipping basis, and a boundary past the run's last degree yields no seed.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_prefix_seed_generates_the_input_ideal() {
    use super::carry::{prefix_seed, Boundary};
    let system = katsura::<6, Zp32003>();
    let options = SigF4Options::default();
    let (seed, statistics) =
        prefix_seed(&system, GREVLEX, Boundary::Degree(3), &options).expect("the prefix runs");
    let (degree, seed) = seed.expect("the boundary is reached with work left");
    assert!(degree >= 3);
    assert!(seed.len() > system.len());
    assert_eq!(statistics.carry.map(|report| report.degree), Some(degree));
    let expected = f4(&system, GREVLEX).expect("shipping F4 finishes");
    assert_eq!(f4(&seed, GREVLEX).expect("the leg finishes"), expected);
    let (seed, statistics) =
        prefix_seed(&system, GREVLEX, Boundary::Degree(1_000), &options).expect("the run ends");
    assert!(seed.is_none() && statistics.carry.is_none());
}

/// #1324: a signature prefix handed to Monte Carlo F4 returns shipping F4's basis at three seeds,
/// under the handover route and the conventional leg's stated bound.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_handover_returns_the_shipping_basis_and_states_its_bound() {
    use super::{
        carry::Boundary,
        handover::{f4_handover, HandoverOptions},
    };
    use crate::grobner::{f4::MonteCarloZeros, probabilistic::ProbabilisticRoute};
    fn check<const N: usize, F: crate::fields::KnownOrder>(
        system: &[MultivariatePolynomial<N, F>],
        degree: u64,
    ) {
        let expected = f4(system, GREVLEX).expect("shipping F4 finishes");
        for seed in 1..=3 {
            let options = HandoverOptions {
                boundary: Boundary::Degree(degree),
                monte_carlo: MonteCarloZeros::new(seed),
                ..HandoverOptions::default()
            };
            let run = f4_handover(system, GREVLEX, &options).expect("the handover finishes");
            assert_eq!(run.basis, expected, "seed {seed}");
            assert_eq!(run.guarantee.route, ProbabilisticRoute::Handover);
            assert_eq!(run.guarantee.seed, seed);
            assert!(run.guarantee.wrong_output_bound() <= 2f64.powi(-32));
            assert!(run.statistics.degree.is_some_and(|d| d >= degree));
            let leg = run.statistics.conventional.expect("the leg ran");
            assert!(leg.monte_carlo.blocks + leg.monte_carlo.promoted_rows > 0);
            assert!(run.statistics.seed > system.len());
        }
    }
    check(&cyclic::<6, Zp32003>(), 4);
    check(&katsura::<6, Zp32003>(), 3);
}

/// #1324: a boundary the signature run never reaches leaves an exact basis with a zero bound and
/// no conventional leg.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_handover_past_the_run_is_exact() {
    use super::{
        carry::Boundary,
        handover::{f4_handover, HandoverOptions},
    };
    let system = katsura::<4, Zp32003>();
    let options = HandoverOptions {
        boundary: Boundary::Degree(1_000),
        ..HandoverOptions::default()
    };
    let run = f4_handover(&system, GREVLEX, &options).unwrap();
    assert_eq!(run.basis, f4(&system, GREVLEX).unwrap());
    assert_eq!(run.guarantee.wrong_output_bound(), 0.0);
    assert!(run.statistics.degree.is_none() && run.statistics.conventional.is_none());
}

/// #1076: a boundary past the run's last degree never hands off.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_carry_boundary_past_the_run_is_inert() {
    use super::carry::{Boundary, Carry, CarryMode};
    let system = katsura::<4, Zp32003>();
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            carry: Some(Carry {
                boundary: Boundary::Degree(1_000),
                mode: CarryMode::Continue,
            }),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    let (result, statistics) = sig_f4_reported(&system, GREVLEX, &options);
    assert_eq!(result.unwrap(), f4(&system, GREVLEX).unwrap());
    assert!(statistics.carry.is_none());
}

/// #1076: the lead-fall boundary hands Cyclic-7 to F4 at the degree its minimal leads first fall
/// (12, as on #1076's m31 row), returns shipping F4's basis, and never fires on Katsura-6.
#[cfg(feature = "research-sigf4")]
#[test]
fn test_lead_fall_boundary_fires_on_cyclic_and_not_on_katsura() {
    use super::carry::{Boundary, Carry, CarryMode};
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            carry: Some(Carry {
                boundary: Boundary::LeadFall,
                mode: CarryMode::Continue,
            }),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    let cyclic = cyclic::<7, Zp32003>();
    let (result, statistics) = sig_f4_reported(&cyclic, GREVLEX, &options);
    assert_eq!(result.unwrap(), f4(&cyclic, GREVLEX).unwrap());
    assert_eq!(statistics.carry.expect("Cyclic-7's leads fall").degree, 12);
    let katsura = katsura::<6, Zp32003>();
    let (result, statistics) = sig_f4_reported(&katsura, GREVLEX, &options);
    assert_eq!(result.unwrap(), f4(&katsura, GREVLEX).unwrap());
    assert!(statistics.carry.is_none(), "{:?}", statistics.carry);
}

/// #1123: with the reuse rule off, the lane runs only on batches with at least `lane_min_entries`
/// entries, and every threshold returns the same basis.
#[test]
fn test_lane_threshold_selects_batches_and_keeps_the_basis() {
    let system = katsura::<6, Zp32003>();
    let expected = f4(&system, GREVLEX).unwrap();
    let run = |lane_min_entries| {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                small_prime_lane_min_reuse: 0,
                ..(SigF4Options::default()).tuning
            },
            small_prime_lane: true,
            lane_min_entries,
            ..SigF4Options::default()
        };
        let (result, statistics) = sig_f4_reported(&system, GREVLEX, &options);
        assert_eq!(result.unwrap(), expected, "threshold {lane_min_entries}");
        statistics
    };
    let always = run(0);
    assert!(always.batches > 0);
    assert_eq!(always.lane_batches, always.batches);
    assert_eq!(run(usize::MAX).lane_batches, 0);
    let some = run(300).lane_batches;
    assert!(
        0 < some && some < always.batches,
        "{some} of {}",
        always.batches
    );
}

/// #1843: the small lane's reuse rule keeps it off every Noon-6 batch, whose reducers are used
/// about once, and on some of Katsura-7's; the default threshold is 4, and every setting returns
/// the field route's basis at one and at two workers.
#[test]
fn test_small_prime_lane_reuse_rule_keeps_the_basis() {
    assert_eq!(SigF4Options::default().small_prime_lane_min_reuse, 4);
    fn lane_batches<const N: usize>(
        system: &[MultivariatePolynomial<N, Zp32003>],
        min_reuse: u32,
        workers: usize,
    ) -> (usize, usize) {
        let options = |small_prime_lane| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                small_prime_lane_min_reuse: min_reuse,
                ..(SigF4Options::default()).tuning
            },
            small_prime_lane,
            workers,
            parallel_cascade: workers > 1,
            ..SigF4Options::default()
        };
        let (field, _) = sig_f4_reported(system, GREVLEX, &options(false));
        let (lane, statistics) = sig_f4_reported(system, GREVLEX, &options(true));
        assert_eq!(lane.unwrap(), field.unwrap(), "min_reuse {min_reuse}");
        (statistics.lane_batches, statistics.batches)
    }
    for workers in [1, 2] {
        let (all, batches) = lane_batches(&katsura::<7, Zp32003>(), 0, workers);
        assert_eq!(all, batches);
        let (some, _) = lane_batches(&katsura::<7, Zp32003>(), 4, workers);
        assert!(0 < some && some < batches, "{some} of {batches} batches");
        assert_eq!(lane_batches(&noon::<6, Zp32003>(), 4, workers).0, 0);
        assert_eq!(
            lane_batches(&katsura::<7, Zp32003>(), u32::MAX, workers).0,
            0
        );
    }
}

/// #1843: one constant decides the small lane's default on both option surfaces, and it is on
/// under the rule.
#[test]
fn test_small_prime_lane_default_follows_one_switch() {
    use crate::grobner::{f4::F4Lanes, sigf4::SignatureTuning, F4Options};
    assert_eq!(
        SignatureTuning::small_prime_lane_defaults(false),
        (false, 0)
    );
    assert_eq!(
        SignatureTuning::small_prime_lane_defaults(true),
        (true, SignatureTuning::SMALL_PRIME_LANE_MIN_REUSE)
    );
    assert_eq!(SignatureTuning::SMALL_PRIME_LANE_MIN_REUSE, 4);
    let expected =
        SignatureTuning::small_prime_lane_defaults(SignatureTuning::SMALL_PRIME_LANE_BY_DEFAULT);
    assert_eq!(expected, (true, 4));
    let sig = SigF4Options::default();
    assert_eq!(
        (sig.small_prime_lane, sig.small_prime_lane_min_reuse),
        expected
    );
    for options in [
        F4Options::default(),
        F4Options::baseline(),
        F4Options::recommended(),
    ] {
        assert_eq!(
            (
                options.lanes.small_prime_lane,
                options.signature.small_prime_lane_min_reuse
            ),
            expected
        );
    }
    assert_eq!(F4Lanes::default().small_prime_lane, expected.0);
}

/// #1843, #1840: the reuse rule with the interreduction lane on returns the default's basis on
/// dense quadratics at GF(31) and GF(32003), where it takes lane batches, and on Noon-5 to
/// Noon-7 at both fields, at one and at two workers.
#[test]
fn test_small_prime_lane_rule_with_the_interreduction_lane_keeps_the_basis() {
    use crate::{fields::Zp31, grobner::sigf4::SignatureTuning};
    fn lane_batches<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        workers: usize,
    ) -> usize {
        let default = SigF4Options {
            workers,
            parallel_cascade: workers > 1,
            ..SigF4Options::default()
        };
        let rule = SigF4Options {
            tuning: SignatureTuning {
                small_prime_lane_min_reuse: SignatureTuning::SMALL_PRIME_LANE_MIN_REUSE,
                interreduction_lane: true,
                ..default.tuning
            },
            small_prime_lane: true,
            ..default.clone()
        };
        let (expected, _) = sig_f4_reported(system, GREVLEX, &default);
        let (basis, statistics) = sig_f4_reported(system, GREVLEX, &rule);
        assert_eq!(basis.unwrap(), expected.unwrap(), "{workers} workers");
        statistics.lane_batches
    }
    for workers in [1, 2] {
        assert!(lane_batches(&dense_quadratics::<8, Zp31>(3), workers) > 0);
        assert!(lane_batches(&dense_quadratics::<8, Zp32003>(3), workers) > 0);
        lane_batches(&noon::<5, Zp31>(), workers);
        lane_batches(&noon::<6, Zp31>(), workers);
        assert_eq!(lane_batches(&noon::<5, Zp32003>(), workers), 0);
        assert_eq!(lane_batches(&noon::<6, Zp32003>(), workers), 0);
    }
    lane_batches(&noon::<7, Zp31>(), 1);
    assert_eq!(lane_batches(&noon::<7, Zp32003>(), 1), 0);
}

/// #1123: the threshold binds the 31-bit lane too, so a batch below it stays on the field route.
#[test]
fn test_lane_threshold_binds_the_31_bit_lane() {
    use crate::fields::Mersenne31;
    let system = katsura::<5, Mersenne31>();
    let options = SigF4Options {
        tuning: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: true,
            ..(SigF4Options::default()).tuning
        },
        lane_min_entries: usize::MAX,
        ..SigF4Options::default()
    };
    let (result, statistics) = sig_f4_reported(&system, GREVLEX, &options);
    assert_eq!(result.unwrap(), f4(&system, GREVLEX).unwrap());
    assert_eq!(statistics.lane_batches, 0);
}

/// #1309: a false zero past the run's last nonzero row changes nothing, and the count of nonzero
/// rows is the same with and without the option.
#[test]
fn test_a_false_zero_past_the_last_row_is_the_exact_run() {
    let system = katsura::<5, Zp32003>();
    let expected = f4(&system, GREVLEX).unwrap();
    let (exact, plain) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    assert_eq!(exact.unwrap(), expected);
    assert!(plain.nonzero_rows > 0);
    assert_eq!(plain.false_zero, None);
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            false_zero: Some(plain.nonzero_rows),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    let (result, statistics) = sig_f4_reported(&system, GREVLEX, &options);
    assert_eq!(result.unwrap(), expected);
    assert_eq!(statistics.nonzero_rows, plain.nonzero_rows);
    assert_eq!(statistics.false_zero, None);
}

/// #1309: every injected false zero leaves the output inside the ideal, and at least one of them
/// leaves it short of a Gröbner basis, which the exact certificate then reports.
#[test]
fn test_a_false_zero_stays_in_the_ideal_and_can_lose_the_basis() {
    let system = katsura::<4, Zp32003>();
    let expected = f4(&system, GREVLEX).unwrap();
    let rows = sig_f4_reported(&system, GREVLEX, &SigF4Options::default())
        .1
        .nonzero_rows;
    let mut wrong = 0;
    for k in 0..rows {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                false_zero: Some(k),
                ..(SigF4Options::default()).research
            },
            ..SigF4Options::default()
        };
        let (result, statistics) = sig_f4_reported(&system, GREVLEX, &options);
        let output = result.expect("a false zero only prunes work");
        assert!(statistics.false_zero.is_some(), "row {k} was reached");
        for g in &output {
            assert!(g.normal_form(&expected, GREVLEX).is_zero(), "row {k}");
        }
        if output != expected {
            wrong += 1;
            assert!(!certify_f4_output(&system, &output, GREVLEX).checks_passed());
        }
    }
    assert!(wrong > 0, "no false zero of {rows} changed the output");
}

/// #1309: the injection is refused where the parallel cascade would settle the batch.
#[test]
fn test_a_false_zero_is_refused_under_the_parallel_cascade() {
    let options = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            false_zero: Some(0),
            ..(SigF4Options::default()).research
        },
        parallel_cascade: true,
        ..SigF4Options::default()
    };
    let (result, _) = sig_f4_reported(&katsura::<4, Zp32003>(), GREVLEX, &options);
    assert!(matches!(result, Err(SigF4Error::Unsupported { .. })));
}

/// The column entry point's basis as polynomials, checked to be descending rows with monic leads;
/// `in_columns` is whether interreduction stayed in the engine's columns.
fn columns_agree<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    in_columns: bool,
) {
    let expected = sig_f4_reported(system, order, options).0.unwrap();
    let (columns, s) = super::sig_f4_columns_reported(system, order, options);
    let columns = columns.unwrap();
    assert_eq!(s.interreduction_in_columns, in_columns);
    assert_eq!(s.reduced_basis_elements, expected.len());
    assert_eq!(columns.order(), order);
    assert!(columns
        .columns()
        .windows(2)
        .all(|w| order.cmp(&w[0], &w[1]).is_gt()));
    for (i, p) in expected.iter().enumerate() {
        let (lead, c) = columns.terms(i).next().unwrap();
        assert_eq!((*lead, *c), (p.leading_monomial(order), F::one()));
        assert!(columns.row(i).windows(2).all(|w| w[0].0 < w[1].0));
        assert_eq!(&columns.polynomial(i), p, "element {i}");
    }
    assert_eq!(columns.into_polynomials(), expected, "bases differ");
}

/// #1342: the column basis is the polynomial entry point's basis, element for element in the same
/// order, at a 31-bit and a 64-bit prime on 1 and 4 workers, with and without id-backed terms.
#[test]
fn test_column_basis_is_the_polynomial_basis() {
    for workers in [1, 4] {
        for id_terms in [false, true] {
            let options = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    id_terms,
                    ..(SigF4Options::default()).tuning
                },
                workers,
                parallel_cascade: workers > 1,
                ..SigF4Options::default()
            };
            columns_agree(&katsura::<7, Zp2147483647>(), GREVLEX, &options, true);
            columns_agree(&eco::<8, Zp2147483647>(), GREVLEX, &options, true);
            columns_agree(&katsura::<7, Wide>(), GREVLEX, &options, true);
            columns_agree(&eco::<8, Wide>(), GREVLEX, &options, true);
            columns_agree(&noon::<5, Goldilocks>(), GREVLEX, &options, true);
        }
    }
}

/// #1342: the routes that build polynomials (a refused sweep, an inconsistent input) and
/// certification give the column entry point the same basis.
#[test]
fn test_column_basis_survives_the_polynomial_routes() {
    let refused = SigF4Options {
        research: crate::grobner::sigf4::SignatureResearch {
            interreduction_live_entries: Some(10),
            ..(SigF4Options::default()).research
        },
        ..SigF4Options::default()
    };
    columns_agree(&katsura::<6, Goldilocks>(), GREVLEX, &refused, false);
    let certify = SigF4Options {
        certify: true,
        ..SigF4Options::default()
    };
    columns_agree(&katsura::<6, Zp2147483647>(), GREVLEX, &certify, true);
    let x = MultivariatePolynomial::<2, Zp13>::parse("x", ["x", "y"]).unwrap();
    let inconsistent = [x.clone(), x + MultivariatePolynomial::one()];
    columns_agree(&inconsistent, GREVLEX, &SigF4Options::default(), false);
}

/// #1342: the sweep frees each matrix row once no later seed can read it, and reports the
/// counters it reported while it held every row, whichever form the basis is returned in.
#[test]
fn test_column_basis_keeps_the_interreduction_counters() {
    let system = eco::<8, Wide>();
    let (_, polynomials) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
    let (_, columns) = super::sig_f4_columns_reported(&system, GREVLEX, &SigF4Options::default());
    let counters = |s: &super::SigF4Statistics| {
        (
            s.interreduction_rows,
            s.interreduction_products,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            s.interreduction_peak_nonzeros,
        )
    };
    assert!(polynomials.interreduction_products > 0);
    assert_eq!(counters(&columns), counters(&polynomials));
}
