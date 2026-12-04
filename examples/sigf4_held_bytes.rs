//! #1542's count: the signature engine's heap peak over one call, exact, and what each serial
//! batch holds once its last target is reduced (`SigF4Statistics::held`).
//!
//! cargo run --release --features research-sigf4 --example sigf4_held_bytes -- \
//!     --field m31|w59 --row eco-13 [--no-shared-coefficients] [--narrow-columns] [--no-lane31]
//!
//! One worker, the engine's default options, the basis returned as a column basis as
//! `m34_matrix --engine adaptive --column-basis` returns it. The heap peak is a tracking
//! allocator's: every allocation's size, so it is deterministic and is not resident memory.

use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicUsize, Ordering},
};

use zeebra::{
    fields::{Zp18446744073709551557, Zp2147483647},
    grobner::{
        benchmark_systems::{eco, katsura},
        sigf4::{sig_f4_columns_reported, HeldBytes, SigF4Options},
    },
    util::{sha256_hex, Json},
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

struct Tracking;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grew(bytes: usize) {
    let live = LIVE.fetch_add(bytes, Ordering::Relaxed) + bytes;
    PEAK.fetch_max(live, Ordering::Relaxed);
}

unsafe impl GlobalAlloc for Tracking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let pointer = System.alloc(layout);
        if !pointer.is_null() {
            grew(layout.size());
        }
        pointer
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
        System.dealloc(pointer, layout);
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let moved = System.realloc(pointer, layout, new_size);
        if !moved.is_null() {
            if new_size >= layout.size() {
                grew(new_size - layout.size());
            } else {
                LIVE.fetch_sub(layout.size() - new_size, Ordering::Relaxed);
            }
        }
        moved
    }
}

#[global_allocator]
static ALLOCATOR: Tracking = Tracking;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

struct Args {
    field: String,
    row: String,
    options: SigF4Options,
}

fn args() -> Result<Args, String> {
    let mut a = Args {
        field: String::new(),
        row: String::new(),
        options: SigF4Options::default(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(flag) = it.next() {
        match flag.as_str() {
            "--field" => a.field = it.next().ok_or("--field needs a value")?,
            "--row" => a.row = it.next().ok_or("--row needs a value")?,
            "--no-shared-coefficients" => a.options.shared_coefficients = false,
            "--narrow-columns" => a.options.narrow_columns = true,
            "--no-lane31" => a.options.prime31_lane = false,
            other => return Err(format!("unknown flag {other}")),
        }
    }
    Ok(a)
}

fn held(h: &HeldBytes) -> Json {
    let n = Json::size;
    Json::object([
        ("columns", n(h.columns)),
        ("lane", Json::Bool(h.lane)),
        ("handles", n(h.handles)),
        ("reducer_entries", n(h.reducer_entries)),
        ("reducers", n(h.reducers)),
        ("reducer_indices", n(h.reducer_indices)),
        ("target_entries", n(h.target_entries)),
        ("targets", n(h.targets)),
        ("finals", n(h.finals)),
        ("element_entries", n(h.element_entries)),
        ("fixed", n(h.fixed)),
        ("basis_terms", n(h.basis_terms)),
        ("basis", n(h.basis)),
    ])
}

fn run<const N: usize, F: FiniteField>(
    system: Vec<MultivariatePolynomial<N, F>>,
    a: &Args,
) -> Json {
    let baseline = LIVE.load(Ordering::Relaxed);
    PEAK.store(baseline, Ordering::Relaxed);
    let clock = std::time::Instant::now();
    let (result, stats) = sig_f4_columns_reported(&system, ORDER, &a.options);
    let call = clock.elapsed();
    let peak = PEAK.load(Ordering::Relaxed) - baseline;
    let basis = result.expect("the run completes");
    let mut text = String::new();
    for i in 0..basis.len() {
        for (m, c) in basis.terms(i) {
            text.push_str(&format!("{m:?}{c};"));
        }
        text.push('\n');
    }
    Json::object([
        ("field", Json::string(a.field.clone())),
        ("row", Json::string(a.row.clone())),
        (
            "shared_coefficients",
            Json::Bool(a.options.shared_coefficients),
        ),
        ("narrow_columns", Json::Bool(a.options.narrow_columns)),
        ("prime31_lane", Json::Bool(a.options.prime31_lane)),
        ("heap_peak_bytes", Json::size(peak)),
        ("call_ns", Json::int(call.as_nanos() as i128)),
        ("basis_sha256", Json::string(sha256_hex(text.as_bytes()))),
        ("elements", Json::size(basis.len())),
        ("basis_terms", Json::size(basis.term_count())),
        ("batches", Json::size(stats.batches)),
        ("lane_batches", Json::size(stats.lane_batches)),
        (
            "coefficient_products",
            Json::int(stats.coefficient_products),
        ),
        ("reducer_rows", Json::size(stats.reducer_rows)),
        ("targets", Json::size(stats.targets)),
        (
            "signature_basis_terms",
            Json::size(stats.signature_basis_terms),
        ),
        (
            "signature_basis_term_bytes",
            Json::size(stats.signature_basis_term_bytes),
        ),
        (
            "signature_metadata_bytes",
            Json::size(stats.signature_metadata_bytes),
        ),
        ("peak_pending", Json::size(stats.peak_pending)),
        (
            "interreduction_nonzeros",
            Json::size(stats.interreduction_nonzeros),
        ),
        (
            "interreduction_columns",
            Json::size(stats.interreduction_columns),
        ),
        ("held", Json::Array(stats.held.iter().map(held).collect())),
    ])
}

fn field_run<F: FiniteField>(a: &Args) -> Result<Json, String> {
    Ok(match a.row.as_str() {
        "eco-12" => run(eco::<12, F>(), a),
        "eco-13" => run(eco::<13, F>(), a),
        "katsura-12" => run(katsura::<12, F>(), a),
        other => return Err(format!("no row {other}")),
    })
}

fn main() {
    let result = args().and_then(|a| match a.field.as_str() {
        "m31" => field_run::<Zp2147483647>(&a),
        "w59" => field_run::<Zp18446744073709551557>(&a),
        other => Err(format!("--field m31|w59, not {other:?}")),
    });
    match result {
        Ok(json) => println!("{}", json.to_json()),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    }
}
