//! #2156: the ranked cascade must reproduce the serial pass row for row in every batch, with
//! the promoted rows the serial pass reduces, under adverse schedules and at any team.

use std::collections::HashSet;

use super::{
    claim::{Adversary, Behind, Claim, Kind, Promote},
    engine::{ReducerBlock, Workspace, NONE},
    sig_f4_reported,
    signature::Signature,
    tests::{chandrasekhar_h, dense_quadratics},
    SigF4Options, SigF4Statistics, SignatureResearch, SignatureTuning,
};
use crate::{
    fields::{BabyBear, ConcurrentJob, KoalaBear, Mersenne31, PrimeFieldElement64, Zp32003},
    grobner::benchmark_systems::{bilinear, eco, katsura, noon, BilinearSpec},
    linalg::lane::LaneRow,
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn with(options: &SigF4Options, workers: usize, ranked: bool) -> SigF4Options {
    SigF4Options {
        tuning: SignatureTuning {
            ranked_cascade: ranked,
            check_signatures: true,
            allow_graded_lex: true,
            // #1140's stop is timed, so it may end the serial pass and the cascade apart.
            lead_ideal_stop: false,
            ..options.tuning
        },
        workers,
        parallel_cascade: workers > 1 || ranked,
        ..options.clone()
    }
}

fn outcomes(s: &SigF4Statistics) -> [usize; 14] {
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
        s.interreduction_columns,
    ]
}

/// The ranked cascade against the serial pass and the cascade that falls back: the same basis,
/// pairs, batches and outcome counters, and no batch given up. Returns the batches it ranked.
fn ranked_agrees<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    workers: usize,
) -> usize {
    let run = |workers, ranked| {
        let (basis, statistics) = sig_f4_reported(system, order, &with(options, workers, ranked));
        (basis.expect("the engine finishes"), statistics)
    };
    let (serial_basis, serial) = run(1, false);
    let (fallback_basis, fallback) = run(workers, false);
    let (basis, ranked) = run(workers, true);
    let label = format!("{order:?} w={workers}");
    assert_eq!(basis, serial_basis, "{label}: basis");
    assert_eq!(fallback_basis, serial_basis, "{label}: fallback basis");
    assert_eq!(ranked.pair_trace, serial.pair_trace, "{label}: pairs");
    assert_eq!(ranked.batch_trace, serial.batch_trace, "{label}: batches");
    assert_eq!(outcomes(&ranked), outcomes(&serial), "{label}: outcomes");
    let promoted = |s: &SigF4Statistics| {
        s.claim_promotion_fallbacks + s.claim_promotion_kept + s.claim_promotion_ranked
    };
    if workers > 1 {
        assert_eq!(
            promoted(&ranked),
            promoted(&fallback),
            "{label}: promoting batches"
        );
    }
    assert_eq!(
        fallback.claim_promotion_ranked, 0,
        "{label}: the switch was off"
    );
    assert_eq!(
        ranked.claim_promotion_fallbacks, 0,
        "{label}: no batch is given up"
    );
    ranked.claim_promotion_ranked
}

fn forced(band_cascade: bool, small: bool) -> SigF4Options {
    SigF4Options {
        tuning: SignatureTuning {
            prime31_lane_min_reuse: 0,
            prime64_lane_min_reuse: 0,
            small_prime_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            band_cascade,
            ..SignatureTuning::default()
        },
        lane_min_entries: 0,
        small_prime_lane: small,
        ..SigF4Options::default()
    }
}

fn bilinear_3x3<F: FiniteField>() -> Vec<MultivariatePolynomial<6, F>> {
    bilinear::<6, F>(&BilinearSpec {
        x_variables: 3,
        equations: 6,
        affine: true,
        support_per_mille: 1000,
        perturbation: 0,
        planted: true,
        seed: 2156,
    })
    .generators
}

fn family<F: FiniteField>(options: &SigF4Options, workers: &[usize]) -> usize {
    let mut ranked = 0;
    for &w in workers {
        ranked += ranked_agrees(&eco::<8, F>(), GREVLEX, options, w);
        ranked += ranked_agrees(&katsura::<7, F>(), GREVLEX, options, w);
        ranked += ranked_agrees(&chandrasekhar_h::<6, F>(), GREVLEX, options, w);
        ranked += ranked_agrees(&dense_quadratics::<6, F>(1), GREVLEX, options, w);
        ranked += ranked_agrees(&noon::<5, F>(), GREVLEX, options, w);
        ranked += ranked_agrees(&bilinear_3x3::<F>(), GREVLEX, options, w);
    }
    ranked
}

/// In the 31-bit lane, alone and with the cascade's band, and at three 31-bit primes, the ranked
/// cascade keeps the serial pass's batches, counters and basis at 1, 8 and 32 workers, and takes
/// every batch in which the serial pass promotes.
#[test]
fn test_ranked_cascade_matches_the_serial_pass_in_the_31_bit_lane() {
    for band_cascade in [false, true] {
        let options = forced(band_cascade, false);
        assert!(family::<Mersenne31>(&options, &[1, 8, 32]) > 0);
        assert!(family::<BabyBear>(&options, &[8]) > 0);
        assert!(family::<KoalaBear>(&options, &[8]) > 0);
    }
}

/// #2250: with eight targets to a band claim, the ranked cascade and the cascade that falls back
/// keep the serial pass's batches, counters and basis at 8 and 32 workers, and bands are swept.
#[test]
fn test_eight_row_band_claims_match_the_serial_pass() {
    let mut options = forced(true, false);
    options.tuning.band_width = 8;
    assert!(family::<Mersenne31>(&options, &[8, 32]) > 0);
    assert!(family::<BabyBear>(&options, &[8]) > 0);
    let (_, statistics) = sig_f4_reported(&eco::<8, BabyBear>(), GREVLEX, &with(&options, 8, true));
    assert!(statistics.band_rows > 0, "the claims were banded");
}

/// In the small-prime lane, in field rows at the 64-bit Goldilocks prime, and under the default
/// thresholds, the ranked cascade keeps the serial pass's batches, counters and basis.
#[test]
fn test_ranked_cascade_matches_the_serial_pass_in_small_and_wide_fields() {
    assert!(family::<Zp32003>(&forced(false, true), &[1, 8, 32]) > 0);
    assert!(family::<Goldilocks>(&SigF4Options::default(), &[8, 32]) > 0);
    assert!(family::<Mersenne31>(&SigF4Options::default(), &[8]) > 0);
}

/// Under graded lex, where the serial pass promotes most (#961), the ranked cascade keeps the
/// serial pass's batches, counters and basis.
#[test]
fn test_ranked_cascade_matches_the_serial_pass_under_graded_lex() {
    let lex = MonomialOrder::GradedLexicographic;
    let mut ranked = 0;
    for workers in [2, 8, 32] {
        ranked += ranked_agrees(
            &katsura::<6, Zp32003>(),
            lex,
            &SigF4Options::default(),
            workers,
        );
        ranked += ranked_agrees(&eco::<7, Mersenne31>(), lex, &forced(true, false), workers);
    }
    assert!(ranked > 0);
}

/// #2242: a batch with two candidate reducer rows of one signature still bands phase A, which
/// no promotion reaches; only its cascade pass takes one row to a claim. Under graded lex, where
/// such batches occur, every target of every lane batch is therefore counted as banded.
#[test]
fn test_ranked_cascade_bands_phase_a_where_candidate_signatures_repeat() {
    let lex = MonomialOrder::GradedLexicographic;
    let options = with(&forced(true, false), 8, true);
    let (basis, s) = sig_f4_reported(&eco::<8, Mersenne31>(), lex, &options);
    basis.expect("the engine finishes");
    assert!(s.claim_promotion_ranked > 0);
    assert_eq!(s.band_rows, s.targets - s.promoted_reducers);
}

/// Repeated ranked runs at 32 workers give the same basis, batches and outcome counters.
#[test]
fn test_ranked_cascade_is_deterministic_across_runs() {
    let options = with(&forced(true, false), 32, true);
    let system = eco::<8, BabyBear>();
    let (first, statistics) = sig_f4_reported(&system, GREVLEX, &options);
    assert!(statistics.claim_promotion_ranked > 0);
    for _ in 0..4 {
        let (again, s) = sig_f4_reported(&system, GREVLEX, &options);
        assert_eq!(again.as_ref().ok(), first.as_ref().ok());
        assert_eq!(s.batch_trace, statistics.batch_trace);
        assert_eq!(outcomes(&s), outcomes(&statistics));
    }
}

/// Seeded yields, reversed holds and slow announcements and publications at 1–8, 16 and 32
/// workers, one row and banded: rows stay the serial pass's, and both waits are taken.
#[test]
fn test_ranked_cascade_survives_adverse_schedules() {
    let system = eco::<8, Mersenne31>();
    let serial = sig_f4_reported(&system, GREVLEX, &with(&forced(false, false), 1, false)).1;
    let (mut announcement_waits, mut final_waits, mut ranked) = (0, 0, 0);
    let mut head_pivots = 0;
    for band_cascade in [false, true] {
        for workers in [1, 2, 3, 4, 5, 6, 7, 8, 16, 32] {
            let adversaries = [
                Adversary {
                    seed: workers as u64,
                    yield_permille: 50,
                    ..Adversary::default()
                },
                Adversary {
                    reverse: true,
                    ..Adversary::default()
                },
                Adversary {
                    slow_publication: 40,
                    ..Adversary::default()
                },
                Adversary {
                    seed: 7 * workers as u64,
                    yield_permille: 20,
                    slow_announcement: 20,
                    reverse: true,
                    ..Adversary::default()
                },
            ];
            for adversary in adversaries {
                let base = with(&forced(band_cascade, false), workers, true);
                let options = SigF4Options {
                    research: SignatureResearch {
                        adversary: Some(adversary),
                        ..base.research
                    },
                    ..base
                };
                let (_, run) = sig_f4_reported(&system, GREVLEX, &options);
                let label = format!("band={band_cascade} w={workers} {adversary:?}");
                assert_eq!(run.batch_trace, serial.batch_trace, "{label}");
                assert_eq!(outcomes(&run), outcomes(&serial), "{label}");
                assert_eq!(run.claim_promotion_fallbacks, 0, "{label}");
                announcement_waits += run.claim_announcement_waits;
                final_waits += run.claim_final_waits;
                head_pivots += run.claim_head_pivots;
                ranked += run.claim_promotion_ranked;
            }
        }
    }
    assert!(ranked > 0, "no batch promoted");
    assert!(announcement_waits > 0, "no announcement wait was exercised");
    assert!(final_waits > 0, "no final-row wait was exercised");
    assert!(
        head_pivots > 0,
        "no row was reduced by an announced row's head"
    );
}

/// A synthetic batch whose reducer rows have distinct signatures, some between the targets', so
/// that an element's lead promotes the reducer row there when its signature is larger.
struct Synthetic<F> {
    ncols: usize,
    reducer_rows: Vec<Vec<(u32, F)>>,
    reducer_sigs: Vec<Signature<1>>,
    reducer_at: Vec<u32>,
    targets: Vec<(Signature<1>, Vec<(u32, F)>)>,
}

/// One row's outcome: its signature, how it ended and its exact row.
type Rows<F> = Vec<(Signature<1>, Kind, Vec<(u32, F)>)>;

fn synthetic<F: FiniteField>(seed: u64, ncols: usize, m: usize) -> Synthetic<F> {
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut next = move |bound: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state % bound
    };
    // Target `k` has index `2k`; a reducer takes a distinct index, odd ones lying between
    // targets and even ones equal to a target's (singular, and never promoted).
    let sig = |i: u64| Signature::new(Monomial::one(), i as u32);
    let row = |lead: usize, density: u64, next: &mut dyn FnMut(u64) -> u64| {
        let mut entries = vec![(lead as u32, F::new(1 + next(1_000)))];
        for c in lead + 1..ncols {
            if next(100) < density {
                entries.push((c as u32, F::new(1 + next(1_000))));
            }
        }
        entries
    };
    let mut free: Vec<u64> = (0..2 * m as u64 + 8).collect();
    let mut reducer_rows = Vec::new();
    let mut reducer_sigs = Vec::new();
    let mut reducer_at = vec![NONE; ncols];
    for c in 0..ncols {
        if next(100) < 50 && !free.is_empty() {
            let mut r = row(c, 15, &mut next);
            r[0].1 = F::one();
            reducer_at[c] = reducer_rows.len() as u32;
            reducer_rows.push(r);
            let pick = free.swap_remove(next(free.len() as u64) as usize);
            reducer_sigs.push(sig(pick));
        }
    }
    let targets = (0..m)
        .map(|k| {
            let lead = next(ncols as u64 / 2) as usize;
            (sig(2 * k as u64), row(lead, 30, &mut next))
        })
        .collect();
    Synthetic {
        ncols,
        reducer_rows,
        reducer_sigs,
        reducer_at,
        targets,
    }
}

impl<F: FiniteField> Synthetic<F> {
    fn block(&self) -> ReducerBlock<'_, 1, F> {
        ReducerBlock {
            order: GREVLEX,
            rows: &self.reducer_rows,
            shared: &[],
            sigs: &self.reducer_sigs,
            at: &self.reducer_at,
            ncols: self.ncols,
            scan: false,
            lane: None,
            field_copies: true,
            charged_cell: 0,
            wide: None,
        }
    }

    fn promotes(&self, t: &Signature<1>, lead: u32) -> Option<(Signature<1>, u32)> {
        let r = self.reducer_at[lead as usize];
        if r == NONE {
            return None;
        }
        let s = self.reducer_sigs[r as usize];
        let taken = self.targets.iter().any(|(target, _)| *target == s);
        (s.cmp_in(t, GREVLEX).is_gt() && !taken).then_some((s, r))
    }

    /// The serial pass with #961's promotions, written out independently of the engine: targets
    /// and promoted rows in signature order, each against the admissible reducers and the
    /// elements before it. Targets first, then promoted rows in signature order.
    fn serial(&self) -> (Rows<F>, Rows<F>) {
        let block = self.block();
        let mut workspace = Workspace::new(self.ncols);
        let mut owner: Vec<Option<usize>> = vec![None; self.ncols];
        let mut done: Rows<F> = Vec::new();
        let mut promoted: Vec<(Signature<1>, u32)> = Vec::new();
        let mut taken: HashSet<Signature<1>> = HashSet::new();
        let mut is_target = Vec::new();
        let mut next = 0;
        loop {
            let least = promoted
                .iter()
                .enumerate()
                .min_by(|a, b| a.1 .0.cmp_in(&b.1 .0, GREVLEX))
                .map(|(i, p)| (i, *p));
            let from_targets = match (self.targets.get(next), least) {
                (None, None) => break,
                (Some((t, _)), Some((_, (p, _)))) => t.cmp_in(&p, GREVLEX).is_lt(),
                (target, _) => target.is_some(),
            };
            let (t, entries) = if from_targets {
                next += 1;
                self.targets[next - 1].clone()
            } else {
                let (i, (s, r)) = least.expect("matched above");
                promoted.swap_remove(i);
                (s, self.reducer_rows[r as usize].clone())
            };
            let (mut row, _) = workspace.reduce(&entries, |c| {
                block
                    .admissible(c, &t)
                    .or_else(|| owner[c].map(|j| done[j].2.as_slice()))
            });
            let kind = block.classify(&t, &row);
            if kind == Kind::Element {
                let inverse = row[0].1.inverse();
                row.iter_mut().for_each(|(_, v)| *v *= inverse);
                owner[row[0].0 as usize] = Some(done.len());
                if let Some((s, r)) = self.promotes(&t, row[0].0) {
                    assert!(taken.insert(s), "distinct reducer signatures");
                    promoted.push((s, r));
                }
            }
            is_target.push(from_targets);
            done.push((t, kind, row));
        }
        let (targets, promoted): (Vec<_>, Vec<_>) = done
            .into_iter()
            .zip(is_target)
            .partition(|(_, target)| *target);
        (
            targets.into_iter().map(|(row, _)| row).collect(),
            promoted.into_iter().map(|(row, _)| row).collect(),
        )
    }

    /// The ranked claim over this batch: in field rows, or in the 31-bit lane one row to a claim
    /// with, under `lane == Some(true)`, phase A banded.
    fn ranked(
        &self,
        workers: usize,
        adversary: Option<Adversary>,
        lane: Option<bool>,
    ) -> (Rows<F>, Rows<F>)
    where
        F: Send + Sync,
    {
        self.ranked_with_heads(workers, adversary, lane).0
    }

    /// [`Self::ranked`], with the number of reductions by an announced row's head.
    fn ranked_with_heads(
        &self,
        workers: usize,
        adversary: Option<Adversary>,
        lane: Option<bool>,
    ) -> ((Rows<F>, Rows<F>), u64)
    where
        F: Send + Sync,
    {
        let lane_rows: Vec<LaneRow<F>>;
        let mut block = self.block();
        if lane.is_some() {
            let kernel = crate::linalg::dispatch::LaneOptions::PRIME31
                .select::<F>()
                .expect("a 31-bit lane prime");
            lane_rows = self
                .reducer_rows
                .iter()
                .map(|row| LaneRow::from_monic(&kernel, kernel.kernel(), row))
                .collect();
            block.lane = Some((kernel, lane_rows.as_slice()));
        }
        let promote = |t: &Signature<1>, lead: u32| self.promotes(t, lead);
        let job = Claim {
            block: &block,
            targets: &self.targets,
            workers,
            check: true,
            deadline: None,
            live_limit: None,
            watch: None,
            fixed_bytes: 0,
            band: lane == Some(true),
            band_rows: crate::linalg::lane::BAND_ROWS,
            promote: Some(&promote as &Promote<'_, 1>),
            promote_capacity: self.reducer_rows.len(),
            record_applied: false,
            adversary,
        };
        let report = ConcurrentJob::run(job).expect("no budget is set");
        let head_pivots = report.head_pivots;
        let targets = self
            .targets
            .iter()
            .zip(report.outcomes)
            .map(|((t, _), o)| (*t, o.kind, block.field_row(o.row, o.lane)))
            .collect();
        let promoted = report
            .promoted
            .into_iter()
            .map(|(r, o)| {
                (
                    self.reducer_sigs[r as usize],
                    o.kind,
                    block.field_row(o.row, o.lane),
                )
            })
            .collect();
        ((targets, promoted), head_pivots)
    }
}

/// On synthetic batches with promotions, chains of promoted rows, singular and zero rows, the
/// ranked claim returns the serial pass's outcome and exact row for every target and promoted
/// row, in field rows and in the 31-bit lane with phase A one row or four to a claim,
/// at 1–16 and 32 workers,
/// with and without seeded adverse schedules.
#[test]
fn test_synthetic_ranked_claims_match_the_serial_pass_with_promotions() {
    fn check<F: FiniteField + Send + Sync>() {
        let (mut promoted, mut elements, mut singular, mut zero) = (0, 0, 0, 0);
        for seed in 1..=12u64 {
            for m in [1, 3, 5, 9, 40] {
                let batch = synthetic::<F>(seed, 48, m);
                let expected = batch.serial();
                promoted += expected.1.len();
                elements += expected
                    .1
                    .iter()
                    .filter(|(_, kind, _)| *kind == Kind::Element)
                    .count();
                for (_, kind, _) in expected.0.iter().chain(&expected.1) {
                    singular += usize::from(*kind == Kind::Singular);
                    zero += usize::from(*kind == Kind::Zero);
                }
                for workers in (1..=16).chain([32]) {
                    let adversary = Adversary {
                        seed: seed * 41 + workers as u64,
                        yield_permille: 30,
                        reverse: seed % 2 == 0,
                        slow_announcement: seed % 3,
                        slow_publication: 4 * (seed % 4),
                        cancel_after: None,
                        slow_tail: seed % 5,
                    };
                    for lane in [None, Some(false), Some(true)] {
                        for adversary in [None, Some(adversary)] {
                            let got = batch.ranked(workers, adversary, lane);
                            assert!(
                                got == expected,
                                "seed {seed}, {m} targets, w={workers} lane={lane:?} {adversary:?}"
                            );
                        }
                    }
                }
            }
        }
        assert!(
            promoted > 0 && elements > 0 && singular > 0 && zero > 0,
            "promoted {promoted}, elements {elements}, singular {singular}, zero {zero}"
        );
    }
    check::<Mersenne31>();
    check::<BabyBear>();
}

/// A head's bound is the least reducer signature, not below the head's row's, at a column after
/// the head's lead that an earlier row leads; a reducer at any other column does not bound it.
#[test]
fn test_head_bound_reads_only_reducers_at_columns_earlier_rows_lead_after_the_head() {
    let sig = |i: u32| Signature::<1>::new(Monomial::one(), i);
    let mut behind = Behind::default();
    assert_eq!(behind.bound(&sig(4), 10, GREVLEX), None);
    behind.insert(sig(7), 20, GREVLEX);
    behind.insert(sig(3), 30, GREVLEX);
    behind.insert(sig(5), 5, GREVLEX);
    behind.insert(sig(9), 40, GREVLEX);
    assert_eq!(behind.bound(&sig(4), 10, GREVLEX), Some(sig(7)));
    assert_eq!(behind.bound(&sig(4), 4, GREVLEX), Some(sig(5)));
    assert_eq!(behind.bound(&sig(4), 25, GREVLEX), Some(sig(9)));
    assert_eq!(behind.bound(&sig(4), 40, GREVLEX), None);
    assert_eq!(behind.bound(&sig(7), 10, GREVLEX), Some(sig(7)));
    assert_eq!(behind.bound(&sig(8), 10, GREVLEX), Some(sig(9)));
}

/// Targets leading at columns 0..m, each reducing by every earlier target's row, with a reducer
/// row of signature between each two targets' at tail columns no target leads: the rows
/// are the serial pass's, and a later row reduces by an earlier row's head, which a guard on
/// every reducer signature between the two would refuse.
#[test]
fn test_heads_serve_past_reducer_signatures_at_columns_no_batch_row_leads() {
    let (m, ncols) = (8usize, 64usize);
    let mut state = 0x2758u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        1 + state % 1_000
    };
    let sig = |i: u32| Signature::<1>::new(Monomial::one(), i);
    let mut reducer_rows = Vec::new();
    let mut reducer_sigs = Vec::new();
    let mut reducer_at = vec![NONE; ncols];
    for (k, c) in (m + 4..ncols).step_by(6).take(m).enumerate() {
        let mut row = vec![(c as u32, BabyBear::new(1))];
        row.extend(
            (c + 1..ncols)
                .step_by(3)
                .map(|d| (d as u32, BabyBear::new(next()))),
        );
        reducer_at[c] = reducer_rows.len() as u32;
        reducer_rows.push(row);
        reducer_sigs.push(sig(2 * k as u32 + 1));
    }
    let targets = (0..m)
        .map(|k| {
            let mut row: Vec<_> = (0..=k).map(|c| (c as u32, BabyBear::new(next()))).collect();
            row.extend((m..ncols).map(|c| (c as u32, BabyBear::new(next()))));
            (sig(2 * k as u32), row)
        })
        .collect();
    let batch = Synthetic {
        ncols,
        reducer_rows,
        reducer_sigs,
        reducer_at,
        targets,
    };
    let expected = batch.serial();
    let mut heads = 0;
    for seed in 0..16 {
        let adversary = Adversary {
            seed,
            slow_tail: 400,
            ..Adversary::default()
        };
        let (got, served) = batch.ranked_with_heads(2, Some(adversary), None);
        assert!(got == expected, "seed {seed}");
        heads += served;
    }
    assert!(heads > 0, "no row was reduced by an announced row's head");
}
