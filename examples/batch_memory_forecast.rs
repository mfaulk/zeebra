//! Calibrates `memory_forecast` against live heap by phase on conventional F4 (#2153).
//!
//! Prints one row per batch window: the forecast from the built matrix's shape, the tracking
//! allocator's measurement, and the resident size, which are three different quantities. Fill-in
//! comes from the run's per-degree peak where a degree had one batch, and is otherwise left out.
//!
//! `cargo run --release --example batch_memory_forecast -- katsura-7 [workers]`

use zeebra::{
    fields::Zp2147483647,
    grobner::{
        benchmark_systems::{cyclic, eco, katsura},
        f4_observed_reported,
        memory_forecast::{BatchShape, Component, LiveHeap, Phase, PhaseRecord, PhaseRecorder},
        F4Options, F4Parallel, ParallelForward,
    },
    util::peak_resident_bytes,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

#[path = "support/tracking_allocator.rs"]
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

fn kib(bytes: usize) -> String {
    format!("{:.0}", bytes as f64 / 1024.0)
}

fn ratio(forecast: usize, measured: usize) -> String {
    if measured == 0 {
        "-".into()
    } else {
        format!("{:.2}", forecast as f64 / measured as f64)
    }
}

fn run<const N: usize, F: FiniteField>(
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
    workers: usize,
) {
    let mut options = F4Options::conventional();
    options.parallel = F4Parallel::baseline();
    if workers > 1 {
        options.parallel.forward = ParallelForward::Auto {
            max_workers: workers,
        };
    }
    let mut recorder = PhaseRecorder::new(&Heap);
    let (basis, statistics) = f4_observed_reported(
        system,
        MonomialOrder::GradedReverseLexicographic,
        &options,
        &mut recorder,
    );
    let windows = recorder.finish();
    assert!(basis.is_ok(), "{name}: {:?}", basis.err());

    println!("\n## {name}, {workers} worker(s)\n");
    println!(
        "| batch | deg | rows | columns | density | window | forecast KiB | measured KiB | \
         forecast/measured | retained KiB | RSS MiB |"
    );
    println!("|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|");
    let mut construction = Vec::new();
    let mut elimination = Vec::new();
    for record in &windows {
        let Some(shape) = record.shape else { continue };
        let fill = statistics
            .degrees
            .get(record.degree)
            .filter(|degree| degree.batches == 1)
            .map_or(shape.nonzeros, |degree| degree.peak_live_nonzeros);
        let shape = shape
            .with_fill(fill)
            .with_workers(workers, shape.scratch_bytes_per_worker)
            .with_retained(record.live_at_start, 0);
        let forecast = shape.forecast().expect("fixture forecasts fit usize");
        let (predicted, measured) = match record.phase {
            Phase::Construction => (
                forecast.phase_bytes(Phase::Construction) - record.live_at_start,
                usize::try_from(record.net_growth()).unwrap_or(0),
            ),
            _ => (
                forecast.bytes(Component::FillEntries) + forecast.bytes(Component::WorkerScratch),
                record.peak_growth(),
            ),
        };
        if measured >= 64 << 10 {
            let ratio = predicted as f64 / measured as f64;
            if record.phase == Phase::Construction {
                construction.push(ratio);
            } else {
                elimination.push(ratio);
            }
        }
        row(record, &shape, predicted, measured);
    }
    summary("construction", &construction);
    summary("elimination", &elimination);
    summary(
        "batch peak (live heap)",
        &batch_peaks(&windows, &statistics_fill(&statistics, &windows), workers),
    );
    println!(
        "\nProcess peak RSS {} MiB (VmHWM; includes the allocator, the binary and every phase).",
        peak_resident_bytes().map_or("-".into(), |bytes| (bytes >> 20).to_string())
    );
}

/// Each window's peak entries from the run's per-degree statistics, where a degree had one batch.
fn statistics_fill(
    statistics: &zeebra::grobner::F4Statistics,
    windows: &[PhaseRecord],
) -> Vec<usize> {
    windows
        .iter()
        .map(|record| {
            let built = record.shape.map_or(0, |shape| shape.nonzeros);
            statistics
                .degrees
                .get(record.degree)
                .filter(|degree| degree.batches == 1)
                .map_or(built, |degree| degree.peak_live_nonzeros)
        })
        .collect()
}

/// Forecast and measured whole-batch peaks: what was live when the batch opened plus the
/// forecast's peak growth, against the higher peak of the batch's two windows.
fn batch_peaks(windows: &[PhaseRecord], fill: &[usize], workers: usize) -> Vec<f64> {
    let mut ratios = Vec::new();
    for (index, pair) in windows.windows(2).enumerate() {
        let (built, reduced) = (&pair[0], &pair[1]);
        if built.phase != Phase::Construction || reduced.batch != built.batch {
            continue;
        }
        let Some(shape) = built.shape else { continue };
        let shape = shape
            .with_fill(fill[index])
            .with_workers(workers, shape.scratch_bytes_per_worker)
            .with_retained(built.live_at_start, 0);
        let forecast = shape.forecast().expect("fixture forecasts fit usize");
        let measured = built.peak_live.max(reduced.peak_live);
        if measured - built.live_at_start >= 64 << 10 {
            ratios.push(forecast.peak_bytes() as f64 / measured as f64);
        }
    }
    ratios
}

fn row(record: &PhaseRecord, shape: &BatchShape, predicted: usize, measured: usize) {
    println!(
        "| {} | {} | {} | {} | {:.4} | {} | {} | {} | {} | {} | {} |",
        record.batch,
        record.degree,
        shape.rows,
        shape.columns,
        shape.density(),
        record.phase.name(),
        kib(predicted),
        kib(measured),
        ratio(predicted, measured),
        kib(record.live_at_start),
        record
            .resident_at_end
            .map_or("-".into(), |bytes| (bytes >> 20).to_string()),
    );
}

fn summary(window: &str, ratios: &[f64]) {
    if ratios.is_empty() {
        return;
    }
    let mut sorted = ratios.to_vec();
    sorted.sort_by(f64::total_cmp);
    println!(
        "\n{window}, windows over 64 KiB: n = {}, forecast/measured min {:.2}, median {:.2}, \
         max {:.2}",
        sorted.len(),
        sorted[0],
        sorted[sorted.len() / 2],
        sorted[sorted.len() - 1]
    );
}

fn main() {
    let mut args = std::env::args().skip(1);
    let wanted = args.next().unwrap_or_else(|| "katsura-7".into());
    let workers = args.next().map_or(1, |w| w.parse().expect("workers"));
    type F = Zp2147483647;
    match wanted.as_str() {
        "katsura-6" => run("katsura-6", &katsura::<6, F>(), workers),
        "katsura-7" => run("katsura-7", &katsura::<7, F>(), workers),
        "katsura-8" => run("katsura-8", &katsura::<8, F>(), workers),
        "cyclic-6" => run("cyclic-6", &cyclic::<6, F>(), workers),
        "eco-9" => run("eco-9", &eco::<9, F>(), workers),
        other => panic!("unknown system {other}: katsura-6/7/8, cyclic-6, eco-9"),
    }
}
