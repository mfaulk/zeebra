//! Batch memory forecasts against a tracking allocator (#2153). One test per binary: the counter
//! is process-wide, so a second test's allocations would be charged to the first
//! (`multivariate_add_memory.rs` gives the history).

use zeebra::{
    fields::Zp2147483647,
    grobner::{
        benchmark_systems::katsura,
        f4_observed_reported,
        memory_forecast::{BatchShape, Component, LiveHeap, Phase, PhaseRecorder},
        F4Options, F4Parallel,
    },
    linalg::{
        dense::DenseRows, row_echelon_with, sparse::SparseMatrix, sparse::SparseRow, Backend,
    },
    FiniteField, MonomialOrder,
};

type F = Zp2147483647;

#[path = "../examples/support/tracking_allocator.rs"]
mod tracking_allocator;

#[global_allocator]
static ALLOCATOR: tracking_allocator::TrackingAllocator =
    tracking_allocator::TrackingAllocator::heap();

struct Heap;

impl LiveHeap for Heap {
    fn live_bytes(&self) -> usize {
        ALLOCATOR.live()
    }

    fn take_peak(&self) -> usize {
        ALLOCATOR.take_peak()
    }
}

/// A deterministic sparse matrix with about `per_mille` entries per thousand cells.
fn fixture(rows: usize, columns: usize, per_mille: u64) -> Vec<Vec<(usize, F)>> {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    (0..rows)
        .map(|_| {
            (0..columns)
                .filter_map(|column| {
                    let draw = next();
                    (draw % 1000 < per_mille).then(|| (column, F::new(draw / 1000 % 1_000_000 + 1)))
                })
                .collect()
        })
        .collect()
}

fn ratio(forecast: usize, measured: usize) -> f64 {
    forecast as f64 / measured.max(1) as f64
}

fn check(label: &str, forecast: usize, measured: usize, low: f64, high: f64) {
    let r = ratio(forecast, measured);
    eprintln!("{label}: forecast {forecast} B, measured {measured} B, ratio {r:.3}");
    assert!(
        (low..=high).contains(&r),
        "{label}: forecast/measured {r:.3} outside [{low}, {high}]"
    );
}

/// Sparse and dense construction and elimination, and conventional F4 on Katsura-6, stay within
/// stated forecast/measured bands.
#[test]
fn test_forecasts_bracket_measured_fixtures() {
    let mut recorder = PhaseRecorder::new(&Heap);
    let (rows, columns) = (300, 600);
    let entries = fixture(rows, columns, 60);
    let nonzeros: usize = entries.iter().map(Vec::len).sum();
    let shape = BatchShape::sparse(rows, columns, nonzeros)
        .with_widths(size_of::<F>(), size_of::<usize>())
        .with_monomial_bytes(0);

    let mut matrix = recorder.span(Phase::Construction, Some(shape), || {
        let rows: Vec<_> = entries.iter().map(|row| SparseRow::new(row)).collect();
        SparseMatrix::new(columns, rows)
    });
    let statistics = recorder.span(Phase::Elimination, Some(shape), || {
        row_echelon_with(Backend::Sparse, &mut matrix, usize::MAX).unwrap()
    });
    drop(matrix);

    // Sparse elimination grows rows by pushing, so its fill is priced with doubling slack.
    let filled = shape
        .with_fill(statistics.peak_nonzeros)
        .with_doubling_slack();

    let dense_shape = BatchShape::dense(rows, columns)
        .with_widths(size_of::<F>(), size_of::<usize>())
        .with_monomial_bytes(0);
    let built: Vec<_> = entries.iter().map(|row| SparseRow::new(row)).collect();
    let mut matrix = SparseMatrix::new(columns, built);
    let dense = recorder.span(Phase::Construction, Some(dense_shape), || {
        DenseRows::from_sparse(&matrix)
    });
    drop(dense);
    let dense_statistics = recorder.span(Phase::Elimination, Some(dense_shape), || {
        row_echelon_with(Backend::Dense, &mut matrix, usize::MAX).unwrap()
    });
    drop(matrix);

    let mut options = F4Options::conventional();
    options.parallel = F4Parallel::baseline();
    let mut f4 = PhaseRecorder::new(&Heap);
    let (basis, _) = f4_observed_reported(
        &katsura::<6, F>(),
        MonomialOrder::GradedReverseLexicographic,
        &options,
        &mut f4,
    );
    assert!(basis.is_ok());
    let windows = f4.finish();
    let records = recorder.finish();

    let built = &records[0];
    let forecast = shape.forecast().unwrap();
    check(
        "sparse construction",
        forecast.phase_bytes(Phase::Construction),
        built.net_growth() as usize,
        1.0,
        1.25,
    );
    let eliminated = &records[1];
    let forecast = filled.forecast().unwrap();
    check(
        "sparse elimination growth",
        forecast.bytes(Component::FillEntries) + forecast.bytes(Component::WorkerScratch),
        eliminated.peak_growth(),
        1.0,
        1.5,
    );
    let dense = dense_shape.forecast().unwrap();
    check(
        "dense construction",
        dense.phase_bytes(Phase::Construction),
        records[2].peak_growth(),
        0.95,
        1.1,
    );
    // The dense backend is a sparse batch with one dense working copy as its scratch, live
    // beside the exact-length sparse rows it writes back.
    let working = shape
        .with_fill(dense_statistics.peak_nonzeros)
        .with_workers(1, rows * columns * size_of::<F>())
        .forecast()
        .unwrap();
    check(
        "dense-backend elimination growth",
        working.bytes(Component::FillEntries) + working.bytes(Component::WorkerScratch),
        records[3].peak_growth(),
        0.85,
        1.15,
    );

    // Every Katsura-6 construction window over 16 KiB: built entries, row origins and column
    // monomials against what construction left live.
    let mut compared = 0;
    for record in windows
        .iter()
        .filter(|record| record.phase == Phase::Construction)
    {
        let measured = usize::try_from(record.net_growth()).unwrap_or(0);
        if measured < 16 << 10 {
            continue;
        }
        let forecast = record.shape.unwrap().forecast().unwrap();
        let label = format!("katsura-6 batch {} construction", record.batch);
        check(
            &label,
            forecast.phase_bytes(Phase::Construction),
            measured,
            0.8,
            1.5,
        );
        compared += 1;
    }
    assert!(
        compared >= 3,
        "only {compared} construction windows over 16 KiB"
    );
}
