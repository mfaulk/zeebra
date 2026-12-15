// Conversion counts and heap windows for the Poseidon2 R_F = 2 point rows at Goldilocks (#2154).
#[path = "../../examples/support/tracking_allocator.rs"]
mod tracking_allocator;
use std::{mem::size_of, time::Instant};
use zeebra::{
    fields::PrimeFieldElement64,
    grobner::{
        f4_with_options, fglm_to_lex_with_control, F4Limits, F4Options, F4Parallel, F4Reduction,
        FglmControl, FglmOptions, FglmStatistics, GradedEngine, ParallelForward, ParallelSymbolic,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial as Poly,
};
#[global_allocator]
static HEAP: tracking_allocator::TrackingAllocator = tracking_allocator::TrackingAllocator::heap();
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
type Gold = PrimeFieldElement64<18446744069414584321>;

fn stats_json(s: &FglmStatistics) -> String {
    let t = &s.timings;
    format!(
        r#"{{"route":"{:?}","d":{},"operators_built":{},"entries":{},"cells":{},"operator_bytes":{},"dense_columns":{},"normal_form_calls":{},"read_off":{},"products":{},"krylov_bytes":{},"construction_ns":{},"sequence_ns":{},"reconstruction_ns":{},"certificate_ns":{},"dependence_ns":{}}}"#,
        s.conversion_route,
        s.quotient_dimension,
        s.operators_built,
        s.memory.operator_entries,
        s.memory.operator_cells,
        s.memory.operator_bytes,
        s.memory.dense_columns,
        s.border.normal_form_calls,
        s.border.read_off_columns,
        s.wiedemann_products,
        s.memory.krylov_workspace_bytes,
        t.operator_construction().as_nanos(),
        t.scalar_sequence.as_nanos(),
        t.scalar_reconstruction.as_nanos(),
        t.scalar_certificate.as_nanos(),
        t.dependence.as_nanos(),
    )
}

fn run<const N: usize>(name: &str, system: Vec<Poly<N, Gold>>, workers: usize) {
    let f4 = F4Options::default().configured(|o| {
        o.parallel = F4Parallel {
            forward: ParallelForward::Auto {
                max_workers: workers,
            },
            symbolic: ParallelSymbolic::Auto {
                max_workers: workers,
            },
        };
        o.reduction = F4Reduction {
            graded_engine: GradedEngine::Adaptive,
            ..o.reduction
        };
        o.limits = F4Limits {
            max_matrix_rows: 100_000_000,
            max_matrix_columns: 100_000_000,
            max_live_bytes: 64 << 30,
            max_live_nonzeros: usize::MAX,
            ..o.limits
        };
    });
    let start = HEAP.reset_peak();
    let clock = Instant::now();
    let (basis, _) = f4_with_options(&system, ORDER, &f4).unwrap();
    let basis_ns = clock.elapsed().as_nanos();
    let basis_peak = HEAP.peak_since(start);
    let basis_live = HEAP.reset_peak() - start;
    let tail_terms: usize = basis.iter().map(|g| g.terms().len() - 1).sum();
    let term_bytes = size_of::<(Monomial<N>, Gold)>();
    let options = FglmOptions {
        max_quotient_dimension: 1 << 20,
        max_operator_entries: usize::MAX,
        max_operator_bytes: usize::MAX,
        max_span_entries: usize::MAX,
        max_span_bytes: usize::MAX,
        measure_stages: true,
        ..FglmOptions::recommended()
    };
    let mut first: Option<Vec<Poly<N, Gold>>> = None;
    for arm in ["forward", "moments"] {
        let control = match arm {
            "forward" => FglmControl::unlimited(),
            _ => FglmControl::unlimited().with_moment_certificate(),
        };
        let base = HEAP.reset_peak();
        let clock = Instant::now();
        let (lex, s) = fglm_to_lex_with_control(&basis, ORDER, &options, &control);
        let ns = clock.elapsed().as_nanos();
        let peak = HEAP.peak_since(base);
        let lex = lex.unwrap();
        let same = first.as_ref().map_or(true, |f| *f == lex);
        println!(
            r#"{{"name":"{name}","n":{N},"workers":{workers},"arm":"{arm}","basis_elements":{},"basis_ns":{basis_ns},"basis_peak":{basis_peak},"basis_live":{basis_live},"tail_terms":{tail_terms},"term_bytes":{term_bytes},"conversion_ns":{ns},"conversion_peak":{peak},"lex":{},"same_lex":{same},"fglm":{}}}"#,
            basis.len(),
            lex.len(),
            stats_json(&s)
        );
        if first.is_none() {
            first = Some(lex);
        }
    }
}

fn main() {
    let name = std::env::args().nth(1).unwrap();
    let workers: usize = std::env::args().nth(2).map_or(16, |w| w.parse().unwrap());
    match name.as_str() {
        "rp2" => run::<11>(&name, include!(env!("RP2")), workers),
        "rp3" => run::<12>(&name, include!(env!("RP3")), workers),
        _ => panic!("unknown row"),
    }
}
