#[path = "../../examples/support/tracking_allocator.rs"]
mod tracking_allocator;
use std::{collections::HashMap, hint::black_box, mem::size_of, time::Instant};
use zeebra::{
    fields::{PrimeFieldElement64, Zp18446744073709551263 as Wide},
    grobner::{
        benchmark_systems::katsura,
        f4_with_options,
        fglm::{BorderIndex, ColumnTarget, QuotientAlgebra, QuotientStatistics},
        fglm_to_lex_with_control, ConversionStrategy, F4Options, FglmControl, FglmOptions,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial as Poly,
};
#[global_allocator]
static HEAP: tracking_allocator::TrackingAllocator = tracking_allocator::TrackingAllocator::heap();
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
type Gold = PrimeFieldElement64<18446744069414584321>;

fn times<F: FiniteField>(mut product: impl FnMut() -> Vec<F>) -> Vec<u128> {
    drop(black_box(product()));
    (0..7)
        .map(|_| {
            let now = Instant::now();
            let out = black_box(product());
            let ns = now.elapsed().as_nanos();
            drop(out);
            ns
        })
        .collect()
}

fn run<const N: usize, F: FiniteField>(name: &str, system: Vec<Poly<N, F>>, expected: usize) {
    let (basis, _) = f4_with_options(&system, ORDER, &F4Options::default()).unwrap();
    let options = FglmOptions {
        conversion_strategy: ConversionStrategy::Wiedemann,
        wiedemann_workers: 8,
        ..FglmOptions::recommended()
    };
    let control = FglmControl::unlimited();
    let mut stats = QuotientStatistics::default();
    let baseline = HEAP.reset_peak();
    let algebra = QuotientAlgebra::new_controlled_partial(
        &basis,
        ORDER,
        &options,
        &control,
        &mut stats,
        N - 1,
    )
    .unwrap();
    let construction = HEAP.peak_since(baseline);
    let d = algebra.dimension();
    assert_eq!(d, expected);
    let op = algebra.operator(N - 1);
    let bytes = op.stored_bytes();
    let dense = op.dense_columns();
    let standard = op.standard_columns();
    let cells = op.stored_cells();
    let tail_terms: usize = basis.iter().map(|g| g.terms().len() - 1).sum();
    let term_bytes = size_of::<(Monomial<N>, F)>();
    let q = algebra.quotient_basis();
    let index = BorderIndex::new(q);
    let leads: HashMap<_, _> = basis
        .iter()
        .map(|g| (g.leading_monomial(ORDER), g))
        .collect();
    let mut mask = vec![F::ZERO; d];
    let mut readable = 0;
    let mut terms = 0;
    let v: Vec<_> = (0..d).map(|i| F::new((i * i + 7) as u64)).collect();
    let mut forward = vec![F::ZERO; d];
    let mut transpose = vec![F::ZERO; d];
    let mut missing = 0;
    for (j, target) in index.column_targets(N - 1).iter().enumerate() {
        let mut actual = Vec::new();
        match *target {
            ColumnTarget::Standard(k) => actual.push((k, F::ONE)),
            ColumnTarget::Border(b) => {
                let m = index.monomials()[b];
                let Some(g) = leads.get(&m) else {
                    missing += 1;
                    continue;
                };
                let scale = -g.leading_coefficient(ORDER).inverse();
                for (t, c) in g.terms() {
                    if *t != m {
                        actual.push((q.index_of(t).unwrap(), *c * scale));
                    }
                }
                actual.sort_unstable_by_key(|x| x.0);
                readable += 1;
                terms += actual.len();
            }
        }
        assert_eq!(op.column_entries(j), actual);
        if actual.len() * size_of::<(usize, F)>() > d * size_of::<F>() {
            mask[j] = v[j];
        }
        for (k, x) in actual {
            forward[k] += v[j] * x;
            transpose[j] += v[k] * x;
        }
    }
    assert_eq!(readable, stats.border.read_off_columns);
    assert_eq!(standard + readable + missing, d);
    if missing == 0 {
        assert_eq!(op.apply(&v), forward);
        assert_eq!(op.apply_transpose(&v), transpose);
        assert_eq!(mask.iter().filter(|&&x| x != F::ZERO).count(), dense);
    }
    let dense_ns = if dense > 0 && missing == 0 {
        times(|| op.apply(black_box(&mask)))
    } else {
        vec![]
    };
    let forward_ns = times(|| op.apply(black_box(&v)));
    let transpose_ns = times(|| op.apply_transpose(black_box(&v)));
    eprintln!("{name} D={d} bytes={bytes} construction={construction} missing={missing}");
    drop((algebra, index, leads, mask, v, forward, transpose));
    let base = HEAP.reset_peak();
    let (lex, s) = fglm_to_lex_with_control(&basis, ORDER, &options, &control);
    let peak = HEAP.peak_since(base);
    let size = lex.unwrap().len();
    assert_eq!(s.quotient_dimension, d);
    let route = s.conversion_route;
    println!(
        r#"{{"name":"{name}","d":{d},"standard":{standard},"dense":{dense},"readable":{readable},"missing":{missing},"cells":{cells},"operator":{bytes},"tail_terms":{tail_terms},"used_terms":{terms},"term_bytes":{term_bytes},"construction":{construction},"peak":{peak},"route":"{route:?}","lex":{size},"forward":{forward_ns:?},"transpose":{transpose_ns:?},"dense_ns":{dense_ns:?}}}"#
    );
}

fn main() {
    let name = std::env::args().nth(1).unwrap();
    match name.as_str() {
        "k12" => run::<12, Wide>(&name, katsura(), 2048),
        "k13" => run::<13, Wide>(&name, katsura(), 4096),
        "rp2" => run::<11, Gold>(&name, include!(env!("RP2")), 2401),
        "off" => run::<2, Wide>(
            &name,
            ["x^2-1", "y^2-x"]
                .map(|s| Poly::parse(s, ["x", "y"]).unwrap())
                .to_vec(),
            4,
        ),
        _ => panic!("unknown row"),
    }
}
