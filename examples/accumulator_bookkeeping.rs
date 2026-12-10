//! #1818's attribution: which of the accumulator kernel's four per-product costs carries #1801's
//! shape ratio, at a 4-limb, a 64-bit and a 31-bit prime.
//!
//! ```text
//! cargo run --release --example accumulator_bookkeeping -- <system> <field> [--reps 3]
//!     system: katsura-4 | katsura-9 | mq-dense-4 | mq-dense-12
//!     field:  bn254 | bls12-381 | goldilocks | m31
//! ```
//!
//! Runs conventional F4 at one worker and, on every batch matrix it is handed before elimination,
//! puts the reducer block first as the engine does and replays the forward pass:
//!
//! - **library**: `reduce_rows_against_pivots_with(Backend::Adaptive, ..)`, the shipped kernel;
//! - **arms** of one parametric kernel, [`forward`], each held to the library's rows entry for
//!   entry. Four switches each drop one item of bookkeeping the shipped kernel carries:
//!   - `count`: the working row's nonzero count, kept with two zero tests per product, which the
//!     peak statistic and the budget read after every pivot application;
//!   - `split`: pivots read as a column array and a value array, not `(usize, F)` entries;
//!   - `lead`: the product on a pivot's lead, whose result is known to be zero, skipped;
//!   - `norm`: a new pivot scaled on its nonzeros, in the gather, not over its whole span first.
//!
//!   Mask 0 is the shipped kernel's replica and mask 15 is #1801's control (`shape_forward` in
//!   `examples/wide_reduction_count.rs`). The arms are the two ends, each item alone on the
//!   replica, and each item alone restored on the control. An arm that keeps the count also
//!   reproduces the library's `peak_nonzeros` and `row_operations`; one that drops it cannot.
//!
//! Every timed arm, the library included, rotates its place in the order every repetition, and
//! each arm's best repetition is summed over the batches. Public API only.

use std::time::{Duration, Instant};

use zeebra::{
    fields::{Bls12_381Fr, Bn254Fr, Mersenne31, PreparedFactor, Zp18446744069414584321},
    grobner::{
        benchmark_systems::katsura,
        f4::{f4_observed, BatchObserver, MacaulayMatrix, MonicBasis},
        CriticalPair, F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    linalg::{
        reduce_rows_against_pivots_with,
        sparse::{SparseMatrix, SparseRow},
        Backend,
    },
    util::Json,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

const COUNT: u8 = 1;
const SPLIT: u8 = 2;
const LEAD: u8 = 4;
const NORM: u8 = 8;
const NAMES: [(u8, &str); 4] = [
    (COUNT, "count"),
    (SPLIT, "split"),
    (LEAD, "lead"),
    (NORM, "norm"),
];

/// The arms timed, as masks of the items dropped: the replica, each item alone, the control, and
/// the control with each item restored.
const ARMS: [u8; 10] = [
    0,
    COUNT,
    SPLIT,
    LEAD,
    NORM,
    15,
    15 & !COUNT,
    15 & !SPLIT,
    15 & !LEAD,
    15 & !NORM,
];

/// The library's slot in the rotation.
const LIBRARY: usize = ARMS.len();

fn arm_name(mask: u8) -> String {
    if mask == 0 {
        return "replica".into();
    }
    let dropped: Vec<&str> = NAMES
        .iter()
        .filter(|(bit, _)| mask & bit != 0)
        .map(|(_, name)| *name)
        .collect();
    format!("lean-{}", dropped.join("+"))
}

/// SplitMix64.
struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A nonzero element whose residue fills the field's width.
    fn element<F: FiniteField>(&mut self) -> F {
        loop {
            let mut x = F::new(self.next());
            for _ in 0..4 {
                x = x * F::new(self.next()) + F::new(self.next());
            }
            if !x.is_zero() {
                return x;
            }
        }
    }
}

/// `2N` dense quadratics in `N` variables with a planted root: #1801's `mq-dense` rows.
fn dense_mq<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let mut mix = Mix(seed);
    let point: Vec<F> = (0..N).map(|_| mix.element()).collect();
    let mut monomials: Vec<([u32; N], F)> = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut exponents = [0; N];
            exponents[i] += 1;
            exponents[j] += 1;
            monomials.push((exponents, point[i] * point[j]));
        }
    }
    for i in 0..N {
        let mut exponents = [0; N];
        exponents[i] = 1;
        monomials.push((exponents, point[i]));
    }
    (0..2 * N)
        .map(|_| {
            let mut sum = F::zero();
            let mut terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|(exponents, value)| {
                    let coefficient: F = mix.element();
                    sum += coefficient * *value;
                    (Monomial::new(exponents), coefficient)
                })
                .collect();
            terms.push((Monomial::one(), F::zero() - sum));
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// Untimed counts of what the items act on.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    applications: u64,
    /// Products of the shipped kernel, which include each pivot's lead.
    products: u64,
    /// Cells the shipped `normalize` scales: each new pivot's whole span.
    normalized_span: u64,
    /// Cells a sparse normalize scales: each new pivot's nonzeros.
    normalized_nonzeros: u64,
    /// Applications, and their products, that the library's gate proves cannot move the peak and
    /// so runs uncounted.
    uncounted_applications: u64,
    uncounted_products: u64,
    /// The gate's recounts, and the cells they scan.
    recounts: u64,
    recount_cells: u64,
}

/// Replays the library's gate (`eliminate_from` in `src/linalg/dense/accumulator.rs`) on the
/// shipped loop with an exact count, tallying what it runs uncounted and what it rescans.
/// Returns the peak, which must be the library's.
fn gate_tally<F: FiniteField>(matrix: &SparseMatrix<F>, split: usize, tally: &mut Tally) -> usize {
    let width = matrix.num_columns();
    let mut pivot_of = vec![usize::MAX; width];
    for (index, row) in matrix.rows()[..split].iter().enumerate() {
        pivot_of[row.leading_column().expect("a nonzero reducer")] = index;
    }
    let mut lower: Vec<SparseRow<F>> = Vec::new();
    let mut cells = vec![F::zero(); width];
    let mut resident = matrix.nonzeros();
    let mut peak = resident;
    for index in split..matrix.num_rows() {
        let row = matrix.row(index);
        resident -= row.nonzeros();
        for (column, value) in row.entries() {
            cells[*column] = *value;
        }
        let mut nonzeros = row.nonzeros();
        let mut column = row.leading_column().unwrap_or(0);
        let mut tail = row.trailing_column().map_or(0, |c| c + 1);
        let (mut bound, mut counted) = (nonzeros, true);
        let mut lead = None;
        while nonzeros > 0 {
            while cells[column].is_zero() {
                column += 1;
            }
            let Some(slot) = Some(pivot_of[column]).filter(|s| *s != usize::MAX) else {
                lead = Some(cells[column]);
                break;
            };
            let pivot = if slot < split {
                matrix.row(slot)
            } else {
                &lower[slot - split]
            };
            let factor = cells[column].prepare_factor();
            for (target, coefficient) in pivot.entries() {
                let before = cells[*target];
                let after = before - coefficient.mul_prepared(&factor);
                cells[*target] = after;
                nonzeros += usize::from(before.is_zero());
                nonzeros -= usize::from(after.is_zero());
            }
            tail = tail.max(pivot.trailing_column().expect("a nonzero pivot") + 1);
            bound = (bound + pivot.nonzeros() - 2).min(tail - column - 1);
            if resident + bound <= peak {
                assert!(resident + nonzeros <= peak, "the gate's bound failed");
                tally.uncounted_applications += 1;
                tally.uncounted_products += pivot.nonzeros() as u64 - 1;
                counted = false;
                continue;
            }
            if !counted {
                tally.recounts += 1;
                tally.recount_cells += (tail - column) as u64;
                counted = true;
            }
            bound = nonzeros;
            peak = peak.max(resident + nonzeros);
        }
        if !counted {
            tally.recounts += 1;
            tally.recount_cells += tail.saturating_sub(column) as u64;
        }
        let scale = lead.map(|value: F| value.inverse());
        let mut entries = Vec::new();
        for (at, cell) in cells.iter_mut().enumerate().take(tail).skip(column) {
            let cell = std::mem::replace(cell, F::zero());
            if !cell.is_zero() {
                entries.push((at, scale.map_or(cell, |scale| cell * scale)));
            }
        }
        if lead.is_some() {
            pivot_of[column] = index;
        }
        resident += entries.len();
        peak = peak.max(resident);
        lower.push(SparseRow::from_sorted(entries).expect("columns ascend, no zero"));
    }
    peak
}

/// What one arm left: the rewritten rows, the statistics it can keep, and its time.
struct Pass<F: FiniteField> {
    rows: Vec<SparseRow<F>>,
    /// `peak_nonzeros` and `row_operations` as the library reports them, when the arm counts.
    peak: Option<usize>,
    operations: usize,
    time: Duration,
}

/// `cells[target] -= coefficient * factor`, keeping the nonzero count unless `LEAN_COUNT`.
#[inline(always)]
fn step<F: FiniteField, const LEAN_COUNT: bool>(
    cells: &mut [F],
    nonzeros: &mut usize,
    target: usize,
    coefficient: &F,
    factor: &PreparedFactor<F>,
) {
    if !LEAN_COUNT {
        let before = cells[target];
        let after = before - coefficient.mul_prepared(factor);
        cells[target] = after;
        *nonzeros += usize::from(before.is_zero());
        *nonzeros -= usize::from(after.is_zero());
    } else {
        cells[target] -= coefficient.mul_prepared(factor);
    }
}

/// The forward pass over rows `[split..]` with the items each `LEAN_*` switch names dropped.
///
/// With every switch off this is the shipped accumulator kernel's loop (`DenseAccumulator`'s
/// `load`, `leading_column`, `subtract_scaled`, `normalize` and `take`); with every switch on it
/// is #1801's control.
#[allow(clippy::too_many_lines)]
fn forward<
    F: FiniteField,
    const LEAN_COUNT: bool,
    const LEAN_SPLIT: bool,
    const LEAN_LEAD: bool,
    const LEAN_NORM: bool,
>(
    matrix: &SparseMatrix<F>,
    split: usize,
    mut tally: Option<&mut Tally>,
) -> Pass<F> {
    const NONE: u32 = u32::MAX;
    let width = matrix.num_columns();
    let started = Instant::now();
    let mut pivot_at = vec![NONE; width];
    // Split pivots, lead included; slot `s` is `columns[s]`, `values[s]`.
    let mut columns: Vec<Vec<u32>> = Vec::new();
    let mut values: Vec<Vec<F>> = Vec::new();
    for (slot, row) in matrix.rows()[..split].iter().enumerate() {
        pivot_at[row.leading_column().expect("a nonzero reducer")] = slot as u32;
        if LEAN_SPLIT {
            columns.push(row.entries().iter().map(|(c, _)| *c as u32).collect());
            values.push(row.entries().iter().map(|(_, v)| *v).collect());
        }
    }
    // Rows below the split, in the entry layout; with `LEAN_SPLIT`, built at the end.
    let mut lower: Vec<SparseRow<F>> = Vec::with_capacity(matrix.num_rows() - split);
    // With `LEAN_SPLIT`: each lower row's pivot slot, or `NONE` for a zero row.
    let mut finished: Vec<u32> = Vec::new();
    let mut cells = vec![F::zero(); width];
    let mut resident = matrix.nonzeros();
    let mut peak = resident;
    let mut operations = 0;
    let skip = usize::from(LEAN_LEAD);

    for index in split..matrix.num_rows() {
        let row = matrix.row(index);
        resident -= row.nonzeros();
        let (Some(first), Some(last)) = (row.leading_column(), row.trailing_column()) else {
            if LEAN_SPLIT {
                finished.push(NONE);
            } else {
                lower.push(SparseRow::default());
            }
            continue;
        };
        for (column, value) in row.entries() {
            cells[*column] = *value;
        }
        let mut nonzeros = row.nonzeros();
        let (mut column, mut tail) = (first, last + 1);
        let mut lead = None;
        loop {
            if LEAN_COUNT {
                while column < tail && cells[column].is_zero() {
                    column += 1;
                }
                if column == tail {
                    break;
                }
            } else {
                if nonzeros == 0 {
                    break;
                }
                // A nonzero exists at or right of `column`, so this stays in the buffer.
                while cells[column].is_zero() {
                    column += 1;
                }
            }
            let value = cells[column];
            let slot = pivot_at[column];
            if slot == NONE {
                lead = Some(value);
                break;
            }
            let factor = value.prepare_factor();
            if LEAN_LEAD {
                cells[column] = F::zero();
                if !LEAN_COUNT {
                    nonzeros -= 1;
                }
            }
            let slot = slot as usize;
            let pivot_tail = if LEAN_SPLIT {
                let (targets, coefficients) = (&columns[slot], &values[slot]);
                for (target, coefficient) in targets[skip..].iter().zip(&coefficients[skip..]) {
                    step::<F, LEAN_COUNT>(
                        &mut cells,
                        &mut nonzeros,
                        *target as usize,
                        coefficient,
                        &factor,
                    );
                }
                *targets.last().expect("a nonzero pivot") as usize + 1
            } else {
                let pivot = if slot < split {
                    matrix.row(slot)
                } else {
                    &lower[slot - split]
                };
                for (target, coefficient) in &pivot.entries()[skip..] {
                    step::<F, LEAN_COUNT>(&mut cells, &mut nonzeros, *target, coefficient, &factor);
                }
                pivot.trailing_column().expect("a nonzero pivot") + 1
            };
            if let Some(tally) = tally.as_deref_mut() {
                tally.applications += 1;
                tally.products += (if LEAN_SPLIT {
                    columns[slot].len()
                } else if slot < split {
                    matrix.row(slot).nonzeros()
                } else {
                    lower[slot - split].nonzeros()
                }) as u64;
            }
            tail = tail.max(pivot_tail);
            operations += 1;
            if !LEAN_COUNT {
                peak = peak.max(resident + nonzeros);
            }
        }

        // Gather `[column, tail)`, scaling so the lead is one.
        let scale = lead.and_then(|value| (value != F::ONE).then(|| value.inverse()));
        if !LEAN_NORM {
            if let Some(scale) = scale {
                for cell in &mut cells[column..tail] {
                    *cell *= scale;
                }
            }
        }
        let mut entries: Vec<(usize, F)> = if LEAN_COUNT {
            Vec::new()
        } else {
            Vec::with_capacity(nonzeros)
        };
        for (at, cell) in cells.iter_mut().enumerate().take(tail).skip(column) {
            let cell = std::mem::replace(cell, F::zero());
            if !cell.is_zero() {
                let cell = match scale {
                    Some(scale) if LEAN_NORM => cell * scale,
                    _ => cell,
                };
                entries.push((at, cell));
            }
        }
        if let (Some(tally), Some(_)) = (tally.as_deref_mut(), lead) {
            if scale.is_some() {
                tally.normalized_span += (tail - column) as u64;
                tally.normalized_nonzeros += entries.len() as u64;
            }
        }
        resident += entries.len();
        peak = peak.max(resident);
        if LEAN_SPLIT {
            if lead.is_some() {
                pivot_at[column] = columns.len() as u32;
                finished.push(columns.len() as u32);
                columns.push(entries.iter().map(|(c, _)| *c as u32).collect());
                values.push(entries.into_iter().map(|(_, v)| v).collect());
            } else {
                finished.push(NONE);
            }
        } else {
            if lead.is_some() {
                pivot_at[column] = index as u32;
            }
            lower.push(SparseRow::from_sorted(entries).expect("columns ascend, no zero"));
        }
    }
    if LEAN_SPLIT {
        lower = finished
            .into_iter()
            .map(|slot| {
                if slot == NONE {
                    return SparseRow::default();
                }
                let slot = slot as usize;
                let entries = columns[slot]
                    .iter()
                    .zip(&values[slot])
                    .map(|(c, v)| (*c as usize, *v))
                    .collect();
                SparseRow::from_sorted(entries).expect("columns ascend, no zero")
            })
            .collect();
    }
    Pass {
        rows: lower,
        peak: (!LEAN_COUNT).then_some(peak),
        operations,
        time: started.elapsed(),
    }
}

/// [`forward`] for the arm a mask names.
fn arm<F: FiniteField>(
    mask: u8,
    matrix: &SparseMatrix<F>,
    split: usize,
    tally: Option<&mut Tally>,
) -> Pass<F> {
    macro_rules! dispatch {
        ($($m:literal),*) => {
            match mask {
                $($m => forward::<
                    F,
                    { $m & COUNT != 0 },
                    { $m & SPLIT != 0 },
                    { $m & LEAD != 0 },
                    { $m & NORM != 0 },
                >(matrix, split, tally),)*
                _ => unreachable!("a mask has four bits"),
            }
        };
    }
    dispatch!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)
}

/// Times every arm on every batch it is handed.
struct Census {
    reps: usize,
    batches: u64,
    tally: Tally,
    library: Duration,
    arms: [Duration; ARMS.len()],
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let mut matrix = matrix.clone();
        let split = matrix.partition_reducers_first();
        let matrix = matrix.matrix();
        self.batches += 1;
        let mut reference = matrix.clone();
        let statistics =
            reduce_rows_against_pivots_with(Backend::Adaptive, &mut reference, split, usize::MAX)
                .expect("no budget");
        let expected = &reference.rows()[split..];
        let tallied = arm(15, matrix, split, Some(&mut self.tally));
        assert!(tallied.rows[..] == expected[..], "the tally left the rows");
        let peak = gate_tally(matrix, split, &mut self.tally);
        assert_eq!(
            peak, statistics.peak_nonzeros,
            "the gate's replay left the peak"
        );

        let mut library = Duration::MAX;
        let mut best = [Duration::MAX; ARMS.len()];
        let slots = ARMS.len() + 1;
        for rep in 0..self.reps {
            for turn in 0..slots {
                let slot = (rep + turn) % slots;
                if slot == LIBRARY {
                    let mut shipped = matrix.clone();
                    let started = Instant::now();
                    reduce_rows_against_pivots_with(
                        Backend::Adaptive,
                        &mut shipped,
                        split,
                        usize::MAX,
                    )
                    .expect("no budget");
                    library = library.min(started.elapsed());
                    continue;
                }
                let mask = ARMS[slot];
                let pass = arm(mask, matrix, split, None);
                assert!(
                    pass.rows[..] == expected[..],
                    "{} left the library's rows",
                    arm_name(mask)
                );
                assert_eq!(pass.operations, statistics.row_operations);
                if let Some(peak) = pass.peak {
                    assert_eq!(peak, statistics.peak_nonzeros, "{}", arm_name(mask));
                }
                best[slot] = best[slot].min(pass.time);
            }
        }
        self.library += library;
        for (total, best) in self.arms.iter_mut().zip(best) {
            *total += best;
        }
    }
}

fn options() -> F4Options {
    F4Options::conventional().configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    })
}

/// The crate's `Json` has no float.
fn fl(x: f64) -> Json {
    Json::string(format!("{x:.4}"))
}

fn run<const N: usize, F: FiniteField>(
    name: &str,
    field: &str,
    system: Vec<MultivariatePolynomial<N, F>>,
    reps: usize,
) -> Json {
    let mut census = Census {
        reps,
        batches: 0,
        tally: Tally::default(),
        library: Duration::ZERO,
        arms: [Duration::ZERO; ARMS.len()],
    };
    f4_observed(&system, ORDER, &options(), &mut census).expect("F4 completes");
    let replica = census.arms[0].as_secs_f64();
    let control = census.arms[5].as_secs_f64();
    let tally = census.tally;
    let arms = ARMS.iter().zip(census.arms).map(|(mask, time)| {
        Json::object([
            ("arm", Json::string(arm_name(*mask))),
            ("mask", Json::int(u64::from(*mask))),
            ("ns", Json::nanos(time)),
            ("replica_over_arm", fl(replica / time.as_secs_f64())),
            ("arm_over_control", fl(time.as_secs_f64() / control)),
        ])
    });
    Json::object([
        ("system", Json::string(name)),
        ("field", Json::string(field)),
        ("reps", Json::size(reps)),
        ("batches", Json::int(census.batches)),
        ("applications", Json::int(tally.applications)),
        ("products_with_lead", Json::int(tally.products)),
        ("normalized_span", Json::int(tally.normalized_span)),
        ("normalized_nonzeros", Json::int(tally.normalized_nonzeros)),
        (
            "uncounted_applications",
            Json::int(tally.uncounted_applications),
        ),
        ("uncounted_products", Json::int(tally.uncounted_products)),
        ("recounts", Json::int(tally.recounts)),
        ("recount_cells", Json::int(tally.recount_cells)),
        ("library_ns", Json::nanos(census.library)),
        (
            "library_over_replica",
            fl(census.library.as_secs_f64() / replica),
        ),
        (
            "library_over_control",
            fl(census.library.as_secs_f64() / control),
        ),
        ("arms", Json::Array(arms.collect())),
    ])
}

fn dispatch<F: FiniteField>(system: &str, field: &str, reps: usize) -> Option<Json> {
    Some(match system {
        "katsura-4" => run(system, field, katsura::<5, F>(), reps),
        "katsura-9" => run(system, field, katsura::<10, F>(), reps),
        "mq-dense-4" => run(system, field, dense_mq::<4, F>(4), reps),
        "mq-dense-12" => run(system, field, dense_mq::<12, F>(12), reps),
        _ => return None,
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let reps = match args.get(2..4) {
        Some([flag, n]) if flag == "--reps" => n.parse().expect("--reps takes an integer"),
        _ => 3,
    };
    let report = match (
        args.first().map(String::as_str),
        args.get(1).map(String::as_str),
    ) {
        (Some(system), Some(field @ "bn254")) => dispatch::<Bn254Fr>(system, field, reps),
        (Some(system), Some(field @ "bls12-381")) => dispatch::<Bls12_381Fr>(system, field, reps),
        (Some(system), Some(field @ "goldilocks")) => {
            dispatch::<Zp18446744069414584321>(system, field, reps)
        }
        (Some(system), Some(field @ "m31")) => dispatch::<Mersenne31>(system, field, reps),
        _ => None,
    };
    let Some(report) = report else {
        eprintln!(
            "usage: accumulator_bookkeeping <katsura-4|katsura-9|mq-dense-4|mq-dense-12> \
             <bn254|bls12-381|goldilocks|m31> [--reps 3]"
        );
        std::process::exit(64);
    };
    println!("{}", report.to_json().replace('\n', ""));
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every arm, all sixteen masks, reproduces the library's rows on every batch of a small run
    /// over each field, and every arm that keeps the count reproduces its statistics.
    fn every_arm_matches<F: FiniteField>() {
        struct Check;
        impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Check {
            fn batch(&mut self, _: &MonicBasis<N, F>, _: &[CriticalPair<N>]) {}
            fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
                let mut matrix = matrix.clone();
                let split = matrix.partition_reducers_first();
                let matrix = matrix.matrix();
                let mut reference = matrix.clone();
                let statistics = reduce_rows_against_pivots_with(
                    Backend::Adaptive,
                    &mut reference,
                    split,
                    usize::MAX,
                )
                .expect("no budget");
                let peak = gate_tally(matrix, split, &mut Tally::default());
                assert_eq!(peak, statistics.peak_nonzeros, "the gate's replay");
                for mask in 0..16 {
                    let pass = arm(mask, matrix, split, None);
                    assert!(pass.rows[..] == reference.rows()[split..], "mask {mask}");
                    assert_eq!(pass.operations, statistics.row_operations, "mask {mask}");
                    assert_eq!(
                        pass.peak.is_some(),
                        mask & COUNT == 0,
                        "only the counting arms report a peak"
                    );
                    if let Some(peak) = pass.peak {
                        assert_eq!(peak, statistics.peak_nonzeros, "mask {mask}");
                    }
                }
            }
        }
        f4_observed(&katsura::<5, F>(), ORDER, &options(), &mut Check).expect("F4 completes");
        f4_observed(&dense_mq::<4, F>(4), ORDER, &options(), &mut Check).expect("F4 completes");
    }

    #[test]
    fn test_every_arm_matches_the_library() {
        every_arm_matches::<Mersenne31>();
        every_arm_matches::<Zp18446744069414584321>();
        every_arm_matches::<Bn254Fr>();
    }

    #[test]
    fn test_arm_names() {
        assert_eq!(arm_name(0), "replica");
        assert_eq!(arm_name(15), "lean-count+split+lead+norm");
        assert_eq!(arm_name(LEAD | NORM), "lean-lead+norm");
    }
}
