//! #2727: deterministic work counters as a regression check that does not depend on timing.
//!
//! A small set of systems over BabyBear, the guard set's narrow ring, in the guard set's families
//! at sizes a debug build runs in seconds, runs at one worker through conventional F4 and the
//! signature engine,
//! and the counters that measure work (batches, matrix rows and entries, coefficient products,
//! pairs formed and pruned, divisor scans) are compared exactly with `work-counts.txt` beside this
//! file. At one worker every one of them is a function of the input, so a change is a change in
//! work, not noise. A change that moves a count updates the file in the same pull request, with
//! the reason on its first line:
//!
//! ```text
//! ZEEBRA_UPDATE_WORK_COUNTS=1 cargo nextest run --lib -E 'test(work_counts)'
//! ```
//!
//! writes the new counts and clears the reason, so the test fails until a sentence says why.

use std::fmt::Write as _;

use crate::{
    fields::BabyBear,
    grobner::{
        benchmark_systems::{bilinear, cyclic, dense_random, eco, katsura, noon, BilinearSpec},
        f4_with_options,
        sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics},
        F4Options, F4Statistics, ParallelForward, ParallelSymbolic,
    },
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

const FIXTURE: &str = "src/grobner/work_counts.txt";
const REASON: &str = "# reason:";
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// A counter as a `u64`, whatever width the statistics keep it in.
fn n<T: TryInto<u64>>(value: T) -> u64 {
    value.try_into().ok().expect("a count fits in 64 bits")
}

/// Conventional F4's work counters at one worker.
fn f4_counts(s: &F4Statistics) -> Vec<(&'static str, u64)> {
    let c = &s.common;
    vec![
        ("batches", n(c.batches)),
        ("elements_added", n(c.elements_added)),
        ("max_matrix_rows", n(c.max_matrix_rows)),
        ("max_matrix_columns", n(c.max_matrix_columns)),
        ("pairs_considered", n(s.pairs_considered)),
        ("pairs_reduced", n(s.pairs_reduced)),
        ("pairs_inserted", n(s.pair_update.pairs_inserted)),
        ("pair_candidates", n(s.pair_update.candidates)),
        ("gebauer_moller", n(s.criteria.gebauer_moller)),
        ("reducer_rows", n(s.reducer_rows)),
        ("zero_rows", n(s.zero_rows)),
        ("row_operations", n(s.row_operations)),
        (
            "coefficient_products",
            n(s.candidate_reduction.coefficient_products),
        ),
        ("initial_nonzeros", n(s.total_initial_nonzeros)),
        ("final_nonzeros", n(s.total_final_nonzeros)),
        ("monomials_enqueued", n(s.monomials_enqueued)),
        ("divisor_scan_steps", n(s.divisor_scan_steps)),
        ("inserted_terms", n(s.inserted_terms)),
    ]
}

/// The signature engine's work counters at one worker.
fn sig_counts(s: &SigF4Statistics) -> Vec<(&'static str, u64)> {
    vec![
        ("batches", n(s.batches)),
        ("targets", n(s.targets)),
        ("pairs_created", n(s.pairs_created)),
        ("rejected_koszul", n(s.rejected_koszul)),
        ("rejected_rewrite", n(s.rejected_rewrite)),
        ("rejected_zero_row", n(s.rejected_zero_row)),
        ("rejected_duplicate", n(s.rejected_duplicate)),
        ("matrix_entries", n(s.matrix_entries)),
        ("reducer_rows", n(s.reducer_rows)),
        ("zero_rows", n(s.zero_rows)),
        ("coefficient_products", n(s.coefficient_products)),
        ("products_on_zero_rows", n(s.products_on_zero_rows)),
        ("signature_basis_elements", n(s.signature_basis_elements)),
        ("reduced_basis_elements", n(s.reduced_basis_elements)),
        ("interreduction_products", n(s.interreduction_products)),
    ]
}

fn f4_one_worker() -> F4Options {
    let mut options = F4Options::conventional();
    options.parallel.forward = ParallelForward::Serial;
    options.parallel.symbolic = ParallelSymbolic::Serial;
    options
}

fn sig_one_worker() -> SigF4Options {
    SigF4Options {
        workers: 1,
        parallel_cascade: false,
        ..SigF4Options::default()
    }
}

/// Both engines' counts on `system`, one line a counter.
fn count<const N: usize, F: FiniteField>(
    out: &mut String,
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
) {
    let (_, f4) = f4_with_options(system, GREVLEX, &f4_one_worker()).expect("within limits");
    for (counter, value) in f4_counts(&f4) {
        writeln!(out, "{name} f4 {counter} {value}").unwrap();
    }
    let (basis, sig) = sig_f4_reported(system, GREVLEX, &sig_one_worker());
    basis.expect("the signature engine finishes");
    for (counter, value) in sig_counts(&sig) {
        writeln!(out, "{name} sig {counter} {value}").unwrap();
    }
}

/// The counts of the whole set, in the fixture's order.
fn counts() -> String {
    let mut out = String::new();
    count(&mut out, "katsura-7", &katsura::<7, BabyBear>());
    count(&mut out, "cyclic-6", &cyclic::<6, BabyBear>());
    count(&mut out, "eco-8", &eco::<8, BabyBear>());
    count(&mut out, "noon-6", &noon::<6, BabyBear>());
    count(
        &mut out,
        "dense-quadratic-7",
        &dense_random::<7, BabyBear>(2, 2727),
    );
    let spec = BilinearSpec {
        x_variables: 3,
        equations: 6,
        affine: true,
        support_per_mille: 1000,
        perturbation: 0,
        planted: true,
        seed: 2727,
    };
    count(
        &mut out,
        "bilinear-3x3",
        &bilinear::<6, BabyBear>(&spec).generators,
    );
    out
}

/// The set's counts equal the committed ones, and the committed ones say why they last moved.
#[test]
fn test_work_counts_match_the_committed_counts() {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE);
    let measured = counts();
    if std::env::var_os("ZEEBRA_UPDATE_WORK_COUNTS").is_some() {
        std::fs::write(&path, format!("{REASON}\n{measured}")).expect("write the counts");
        panic!("wrote {FIXTURE}: say why the counts moved on its first line");
    }
    let committed = std::fs::read_to_string(&path).expect("the committed counts");
    let (reason, body) = committed.split_once('\n').unwrap_or((&committed, ""));
    let why = reason.strip_prefix(REASON).map(str::trim).unwrap_or("");
    assert!(
        !why.is_empty(),
        "{FIXTURE}: the first line is `{REASON} <why the counts last moved>`"
    );
    if body != measured {
        let old: std::collections::BTreeMap<&str, &str> =
            body.lines().filter_map(|l| l.rsplit_once(' ')).collect();
        let mut moved = String::new();
        for line in measured.lines() {
            let (key, value) = line.rsplit_once(' ').expect("key and value");
            match old.get(key) {
                Some(&was) if was == value => {}
                Some(&was) => writeln!(moved, "  {key}: {was} -> {value}").unwrap(),
                None => writeln!(moved, "  {key}: new, {value}").unwrap(),
            }
        }
        panic!(
            "the work counts moved:\n{moved}update them with \
             `ZEEBRA_UPDATE_WORK_COUNTS=1 cargo nextest run --lib -E 'test(work_counts)'` and say \
             why on the file's first line"
        );
    }
}

/// At one worker the counts are a function of the input: two runs agree.
#[test]
fn test_work_counts_repeat() {
    let first = counts();
    assert_eq!(first, counts());
}
