//! #1817: a batch's working row in the 9-limb lane ([`crate::linalg::lane::wide`]), behind
//! [`SignatureTuning::wide_lane`](super::super::SignatureTuning::wide_lane), off by default.
//!
//! A 4-limb field stores the Montgomery limbs the lane multiplies, so the lane applies a field
//! row where it lies. A wide batch therefore keeps the field route's reducer block, shared
//! coefficients included, and its elements' field rows: only the
//! [`Workspace`] differs, 72-byte cells that take unreduced products and are reduced once when
//! read. Everything that reads the block (the promotion test and its redo, the claim cascades,
//! the zero test's rows, a capture, the research recorders) reads what it reads without the lane,
//! and every row, product count and outcome is the field route's.
//!
//! What stays in the field: the final interreduction, which has its own working rows and little
//! depth to gain (`docs/research/1817-signature-cell-depth.md` §3), and any batch the lane is not
//! [`allowed`] or the reuse rule keeps out. No field has both this lane and a word lane, so the
//! band sweep, which is the 31-bit lane's, never meets it.

use super::{PivotRow, Reduced, Workspace};
use crate::{
    grobner::sigf4::SigF4Options,
    linalg::lane::wide::{FieldPivot, WideLane, WideWorkspace, MAX_COLUMNS},
    FiniteField,
};

/// The lane the options and the field allow a batch of `entries` matrix entries over `ncols`
/// columns, before the reuse rule: the switch is on, the batch has
/// [`lane_min_entries`](SigF4Options::lane_min_entries), and the field is offered the lane
/// ([`WideLane::offered`]: four Montgomery limbs, a top limb under the lane's bound and a modulus
/// from 2^192). The live budget charges a workspace at this lane's cells whether or not the
/// batch takes it, as it does for the word lanes (#1384).
pub(super) fn allowed<F: FiniteField>(
    options: &SigF4Options,
    entries: usize,
    ncols: usize,
) -> Option<WideLane<F>> {
    (options.wide_lane && entries >= options.lane_min_entries && ncols < MAX_COLUMNS)
        .then(WideLane::offered)
        .flatten()
}

impl<F: FiniteField> Workspace<F> {
    /// A workspace that reduces in `lane`'s cells against field pivots.
    pub(super) fn wide(lane: WideLane<F>, ncols: usize) -> Self {
        Self {
            acc: Vec::new(),
            touched: Vec::new(),
            scan: false,
            lane: None,
            wide: Some(WideWorkspace::new(lane, ncols)),
        }
    }
}

/// [`Workspace::reduce_pivots`] in a wide workspace.
///
/// # Panics
/// On a word-lane pivot: a wide batch holds none.
pub(super) fn reduce<'p, F: FiniteField + 'p>(
    workspace: &mut WideWorkspace<F>,
    entries: &[(u32, F)],
    mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
) -> Reduced<F> {
    workspace.reduce_field(entries, |c| {
        pivot(c).map(|p| match p {
            PivotRow::Field(row) => FieldPivot::Entries(row),
            PivotRow::Shared(columns, values) => FieldPivot::Columns(columns, values),
            PivotRow::Lane(_) => unreachable!("a word-lane pivot in a wide workspace"),
        })
    })
}

#[cfg(test)]
mod tests {
    use super::allowed;
    use crate::{
        fields::{
            BabyBear, Bls12_381Fq, Bls12_381Fr, Bn254Fr, Curve25519Fq, Proth68Fr, Secp256k1Fq,
            Zp18446744069414584321 as Goldilocks,
        },
        grobner::{
            benchmark_systems::{bilinear, eco, katsura, noon, BilinearSpec},
            f4::F4Error,
            sigf4::{
                sig_f4_columns_reported, sig_f4_reported, tests::dense_quadratics, SigF4Error,
                SigF4Options, SigF4Statistics, SignatureTuning,
            },
        },
        linalg::lane::wide::WideLane,
        FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    type System<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

    /// `N` quadratics holding every monomial of degree at most two, with seeded coefficients
    /// across the field's range: the corpus's dense MQ row, small.
    fn mq_dense<const N: usize, F: FiniteField>() -> System<N, F> {
        use rand::{rngs::StdRng, SeedableRng};
        let mut rng = StdRng::seed_from_u64(1817);
        let mut monomials = vec![[0u32; N]];
        for i in 0..N {
            let mut e = [0; N];
            e[i] = 1;
            monomials.push(e);
            for j in i..N {
                let mut e = [0; N];
                e[i] += 1;
                e[j] += 1;
                monomials.push(e);
            }
        }
        (0..N)
            .map(|_| {
                let terms: Vec<_> = monomials
                    .iter()
                    .map(|e| (Monomial::new(e), F::random(&mut rng) + F::ONE))
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    /// A planted affine bilinear system in 3 + 3 variables: its batches promote reducer rows.
    fn bilinear_3x3<F: FiniteField>() -> System<6, F> {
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

    /// The lane forced on every batch, or off, under the signature checks.
    fn options(wide_lane: bool, workers: usize, parallel_cascade: bool) -> SigF4Options {
        SigF4Options {
            tuning: SignatureTuning {
                wide_lane,
                wide_lane_min_reuse: 0,
                check_signatures: true,
                ..SignatureTuning::default()
            },
            workers,
            parallel_cascade,
            ..SigF4Options::default()
        }
    }

    /// Every counter that says what a run did and not which working row it did it in: all but
    /// `lane_batches`, `scan_batches`, the clocks and the byte peaks.
    ///
    /// `scheduled` leaves out the products of the rows, which in a ranked pass of several
    /// workers depend on the schedule (#2457): a row reduced by another's head does the part of
    /// that row's tail reduction that had not happened yet.
    fn work(s: &SigF4Statistics, scheduled: bool) -> Vec<u64> {
        let counts = [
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
            s.claim_promotion_fallbacks,
            s.claim_promotion_kept,
            s.claim_promotion_ranked,
            s.reducer_rows,
            s.reductions_to_zero,
            s.zero_rows,
            s.singular_rows,
            s.rows_adding_no_rank,
            s.elements_added,
            s.signature_basis_elements,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.band_rows,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            s.interreduction_rows,
            s.syzygy_signatures,
        ];
        let rows = [
            s.coefficient_products,
            s.products_on_zero_rows,
            s.products_on_singular_rows,
        ];
        let products = rows
            .into_iter()
            .filter(|_| !scheduled)
            .chain([s.interreduction_products, s.matrix_entries]);
        counts
            .iter()
            .map(|&c| c as u64)
            .chain(products)
            .chain(s.batch_degrees.iter().copied())
            .collect()
    }

    /// The run with the lane forced against the run without it: the same basis, the same rows
    /// batch for batch, and the same work. Returns the lane run's statistics.
    fn agrees<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        configure: impl Fn(&mut SigF4Options),
        what: &str,
    ) -> SigF4Statistics {
        let run = |wide_lane| {
            let mut options = options(wide_lane, 1, false);
            configure(&mut options);
            options.wide_lane = wide_lane;
            let (basis, statistics) = sig_f4_reported(system, GREVLEX, &options);
            (basis.expect("within the default limits"), statistics)
        };
        let (field, field_stats) = run(false);
        let (lane, lane_stats) = run(true);
        assert_eq!(lane, field, "{what}: the basis");
        assert_eq!(
            lane_stats.batch_trace, field_stats.batch_trace,
            "{what}: the rows"
        );
        let mut probe = options(false, 1, false);
        configure(&mut probe);
        let scheduled = probe.ranked_cascade && probe.workers > 1;
        assert_eq!(
            work(&lane_stats, scheduled),
            work(&field_stats, scheduled),
            "{what}: the work"
        );
        assert_eq!(field_stats.lane_batches, 0, "{what}");
        lane_stats
    }

    /// [`agrees`] on design 1, design 2 and the parallel cascade, at one, two and four workers,
    /// with the lane taking every batch. Returns the reducer rows the serial pass promoted.
    fn agrees_on_every_schedule<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        name: &str,
    ) -> usize {
        let mut promoted = 0;
        for parallel_cascade in [false, true] {
            for workers in [1, 2, 4] {
                let what = format!("{name}, {workers} workers, cascade {parallel_cascade}");
                let stats = agrees(
                    system,
                    |o| {
                        o.workers = workers;
                        o.parallel_cascade = parallel_cascade;
                    },
                    &what,
                );
                assert_eq!(stats.lane_batches, stats.batches, "{what}: every batch");
                assert_eq!(stats.scan_batches, 0, "{what}: a lane batch does not scan");
                promoted += stats.promoted_reducers;
            }
        }
        promoted
    }

    /// The equality corpus's shapes at small sizes: Katsura, Eco, dense MQ, square and
    /// overdetermined, and a bilinear row.
    fn corpus<F: FiniteField>() {
        agrees_on_every_schedule(&katsura::<5, F>(), "katsura-4");
        agrees_on_every_schedule(&eco::<6, F>(), "eco-6");
        agrees_on_every_schedule(&mq_dense::<4, F>(), "mq-dense-4");
        agrees_on_every_schedule(&dense_quadratics::<5, F>(1), "dense quadratics");
        let promoted = agrees_on_every_schedule(&bilinear_3x3::<F>(), "bilinear 3x3");
        assert!(promoted > 0, "the bilinear row promotes reducer rows");
    }

    // The lane keeps every row, counter and basis over BN254's scalar field, on both cascades at
    // one, two and four workers, promotions included.
    #[test]
    fn test_wide_lane_keeps_every_row_at_bn254() {
        corpus::<Bn254Fr>();
    }

    // The same over BLS12-381's scalar field.
    #[test]
    fn test_wide_lane_keeps_every_row_at_bls12_381() {
        corpus::<Bls12_381Fr>();
    }

    // The lane changes only the working row, so it meets every form the field route holds a
    // pivot in and every way a cascade handles a promotion: full terms, copied and shared
    // reducer rows, the ranked cascade, the cascade that gives a promotion up, and the
    // touched-word field route as the control.
    #[test]
    fn test_wide_lane_keeps_every_row_in_every_pivot_form_and_cascade() {
        type Configure = fn(&mut SigF4Options);
        let arms: [(&str, Configure); 6] = [
            ("full terms", |o| o.id_terms = false),
            ("copied reducers", |o| o.shared_coefficients = false),
            ("no column scan", |o| o.column_scan = false),
            ("ranked cascade", |o| {
                o.parallel_cascade = true;
                o.workers = 4;
                o.ranked_cascade = true;
            }),
            ("abandoning cascade", |o| {
                o.parallel_cascade = true;
                o.workers = 4;
                o.keep_cascade = false;
            }),
            ("no pairs team", |o| {
                o.workers = 4;
                o.pairs_team = false;
                o.parallel_symbolic = false;
            }),
        ];
        let mut promoted = 0;
        for (name, configure) in arms {
            agrees(&katsura::<5, Bn254Fr>(), configure, name);
            let stats = agrees(&bilinear_3x3::<Bls12_381Fr>(), configure, name);
            assert_eq!(stats.lane_batches, stats.batches, "{name}");
            promoted += stats.promoted_reducers
                + stats.claim_promotion_fallbacks
                + stats.claim_promotion_ranked;
        }
        assert!(promoted > 0, "the arms meet promotions");
    }

    // The final interreduction stays in the field: with the lane on, its column-space sweep
    // spends the products and holds the matrix it does without it, and returns the same basis.
    #[test]
    fn test_wide_lane_leaves_the_interreduction_in_the_field() {
        let system = katsura::<6, Bn254Fr>();
        for workers in [1, 4] {
            let run = |wide_lane| {
                let (basis, statistics) =
                    sig_f4_columns_reported(&system, GREVLEX, &options(wide_lane, workers, false));
                (basis.expect("a basis").into_polynomials(), statistics)
            };
            let (field, field_stats) = run(false);
            let (lane, lane_stats) = run(true);
            assert_eq!(lane, field);
            assert!(field_stats.interreduction_products > 0);
            let sweep = |s: &SigF4Statistics| {
                (
                    s.interreduction_products,
                    s.interreduction_rows,
                    s.interreduction_columns,
                    s.interreduction_nonzeros,
                    s.interreduction_peak_nonzeros,
                )
            };
            assert_eq!(sweep(&lane_stats), sweep(&field_stats), "{workers} workers");
            assert!(lane_stats.lane_batches > 0);
        }
    }

    /// The batches a default run over `system` reduced in the lane under `min_reuse`, and all
    /// its batches, after checking the run against the one without the lane.
    fn lane_batches<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        min_reuse: u32,
        workers: usize,
    ) -> (usize, usize) {
        let stats = agrees(
            system,
            |o| {
                o.wide_lane_min_reuse = min_reuse;
                o.workers = workers;
            },
            "the reuse rule",
        );
        (stats.lane_batches, stats.batches)
    }

    // The lane answers to the word lanes' reuse rule at its own threshold: at four products per
    // entry it stays off every Noon-5 batch and off a run's first batch, takes some Katsura-6
    // batches, fewer on a team; zero forces it and an unreachable threshold keeps it off.
    #[test]
    fn test_wide_lane_rule_follows_reducer_reuse() {
        assert_eq!(SignatureTuning::default().wide_lane_min_reuse, 4);
        assert_eq!(lane_batches(&noon::<5, Bn254Fr>(), 4, 1).0, 0);
        let system = katsura::<6, Bn254Fr>();
        let (ruled, batches) = lane_batches(&system, 4, 1);
        assert!(0 < ruled && ruled < batches, "{ruled} of {batches} batches");
        let (forced, _) = lane_batches(&system, 0, 1);
        assert_eq!(forced, batches);
        assert_eq!(lane_batches(&system, u32::MAX, 1).0, 0);
        let (team, _) = lane_batches(&system, 4, 16);
        assert!(team < ruled, "{team} on sixteen workers, {ruled} on one");
    }

    // A batch under `lane_min_entries` stays in the field, as it does for the word lanes.
    #[test]
    fn test_wide_lane_answers_to_the_entry_gate() {
        let system = katsura::<5, Bn254Fr>();
        let run = |minimum| agrees(&system, |o| o.lane_min_entries = minimum, "entry gate");
        let always = run(0);
        assert_eq!(always.lane_batches, always.batches);
        assert_eq!(run(usize::MAX).lane_batches, 0);
        let some = run(300).lane_batches;
        assert!(0 < some && some < always.batches, "{some}");
    }

    /// With the switch on and forced, a run over `F` is the run with it off in every counter,
    /// `lane_batches`, `scan_batches` and the live peak included: the field is not offered the
    /// lane.
    fn ignored<F: FiniteField>() {
        assert!(WideLane::<F>::offered().is_none());
        assert!(allowed::<F>(&options(true, 1, false), usize::MAX, 10).is_none());
        let system = katsura::<5, F>();
        for (workers, parallel_cascade) in [(1, false), (4, true)] {
            let run = |wide_lane| {
                let options = SigF4Options {
                    tuning: SignatureTuning {
                        wide_lane,
                        wide_lane_min_reuse: 0,
                        ..SignatureTuning::default()
                    },
                    workers,
                    parallel_cascade,
                    ..SigF4Options::default()
                };
                let (basis, statistics) = sig_f4_reported(&system, GREVLEX, &options);
                (basis.expect("a basis"), statistics)
            };
            let (off, off_stats) = run(false);
            let (on, on_stats) = run(true);
            assert_eq!(on, off);
            assert_eq!(on_stats.batch_trace, off_stats.batch_trace);
            assert_eq!(work(&on_stats, workers > 1), work(&off_stats, workers > 1));
            let route = |s: &SigF4Statistics| {
                (
                    s.lane_batches,
                    s.scan_batches,
                    s.band_rows,
                    s.claim_peak_live_bytes,
                )
            };
            assert_eq!(route(&on_stats), route(&off_stats), "{workers} workers");
        }
    }

    // The switch does nothing over a field with no wide lane: a 31-bit and a 64-bit prime, a
    // six-limb field, a full 256-bit modulus and 2^255 - 19.
    #[test]
    fn test_wide_lane_is_ignored_over_a_field_without_one() {
        ignored::<BabyBear>();
        ignored::<Goldilocks>();
        ignored::<Bls12_381Fq>();
        ignored::<Secp256k1Fq>();
        ignored::<Curve25519Fq>();
    }

    // Proth68's scalar field has a wide lane, exact, and a modulus under 2^192: the engine is not
    // offered it.
    #[test]
    fn test_wide_lane_is_ignored_under_the_minimum_modulus() {
        assert!(WideLane::<Proth68Fr>::for_field().is_some());
        ignored::<Proth68Fr>();
    }

    // The lane is allowed by the switch, the entry gate, the field and the column bound.
    #[test]
    fn test_the_lane_is_allowed_by_switch_field_and_size() {
        let on = options(true, 1, false);
        let lane = allowed::<Bn254Fr>(&on, 0, 10).expect("offered and on");
        assert_eq!(lane.cell_bytes(), 72);
        assert!(allowed::<Bls12_381Fr>(&on, 0, 10).is_some());
        assert!(allowed::<Bn254Fr>(&options(false, 1, false), 0, 10).is_none());
        assert!(allowed::<Bn254Fr>(&SigF4Options::default(), 0, 10).is_none());
        let gated = SigF4Options {
            lane_min_entries: 100,
            ..on.clone()
        };
        assert!(allowed::<Bn254Fr>(&gated, 99, 10).is_none());
        assert!(allowed::<Bn254Fr>(&gated, 100, 10).is_some());
        let bound = crate::linalg::lane::wide::MAX_COLUMNS;
        assert!(allowed::<Bn254Fr>(&on, 0, bound - 1).is_some());
        assert!(allowed::<Bn254Fr>(&on, 0, bound).is_none());
        assert!(!SigF4Options::default().wide_lane);
        assert!(!SigF4Options::checked().wide_lane);
    }

    // The live budget charges a wide batch's workspace at 72 bytes a column, so the peak is
    // above the field route's 32, a limit the field route fits refuses the lane's run with a
    // typed error, and the charge is the same on one worker and on sixteen, where the per-worker
    // rule admits fewer batches (#1384).
    #[test]
    fn test_live_charge_is_at_the_wide_cell() {
        let system = katsura::<6, Bn254Fr>();
        let run = |wide_lane, workers, max_live_bytes| {
            let options = SigF4Options {
                tuning: SignatureTuning {
                    wide_lane,
                    ..SignatureTuning::default()
                },
                workers,
                max_live_bytes,
                ..SigF4Options::default()
            };
            sig_f4_reported(&system, GREVLEX, &options)
        };
        let default = SigF4Options::default().max_live_bytes;
        let (_, field) = run(false, 1, default);
        let (_, one) = run(true, 1, default);
        let (_, sixteen) = run(true, 16, default);
        assert!(one.lane_batches > sixteen.lane_batches, "the teams differ");
        assert_eq!(one.claim_peak_live_bytes, sixteen.claim_peak_live_bytes);
        // The charge grows by 40 bytes a column of some batch, and by no more than that of the
        // widest.
        let grown = one.claim_peak_live_bytes - field.claim_peak_live_bytes;
        assert!(0 < grown && grown <= 40 * one.max_matrix_columns, "{grown}");
        let limit = Some(field.claim_peak_live_bytes);
        assert!(run(false, 1, limit).0.is_ok());
        for workers in [1, 16] {
            let (refused, _) = run(true, workers, limit);
            assert!(
                matches!(
                    refused,
                    Err(SigF4Error::Budget(F4Error::TooManyLiveBytes { .. }))
                ),
                "{workers} workers: {refused:?}"
            );
        }
    }
}
