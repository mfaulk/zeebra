// The last multiplication operator applied from the basis tails and the staircase index alone,
// checked cell for cell against the stored operator and timed beside it (#1966, bench stage).
#[path = "../../examples/support/tracking_allocator.rs"]
mod tracking_allocator;
use std::{collections::HashMap, hint::black_box, mem::size_of, ops::Range, time::Instant};
use zeebra::{
    fields::{PrimeFieldElement32, PrimeFieldElement64, Zp18446744073709551263 as Wide},
    grobner::{
        benchmark_systems::katsura,
        f4_with_options,
        fglm::{BorderIndex, ColumnTarget, QuotientAlgebra, QuotientBasis, QuotientStatistics},
        fglm_to_lex_with_control, ConversionStrategy, F4Options, FglmControl, FglmOptions,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial as Poly,
};
#[global_allocator]
static HEAP: tracking_allocator::TrackingAllocator = tracking_allocator::TrackingAllocator::heap();
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
type Gold = PrimeFieldElement64<18446744069414584321>;
type M31 = PrimeFieldElement32<2147483647>;
type Small = PrimeFieldElement32<32003>;

/// One column of the implicit operator: a staircase index, or a basis element whose lead is the
/// border monomial, with `-1 / lc` folded in once per product.
enum Col<'a, const N: usize, F: FiniteField> {
    Standard(usize),
    Border(&'a Poly<N, F>, Monomial<N>, F),
}

struct Implicit<'a, const N: usize, F: FiniteField> {
    q: &'a QuotientBasis<N>,
    cols: Vec<Col<'a, N, F>>,
}

impl<const N: usize, F: FiniteField> Implicit<'_, N, F> {
    fn column_bytes(&self) -> usize {
        self.cols.capacity() * size_of::<Col<'_, N, F>>()
    }

    fn transpose_range(&self, v: &[F], range: Range<usize>) -> Vec<F> {
        self.cols[range]
            .iter()
            .map(|c| match c {
                Col::Standard(k) => v[*k],
                Col::Border(g, lead, scale) => {
                    let mut s = F::ZERO;
                    for (t, x) in g.terms() {
                        if t != lead {
                            s += v[self.q.index_of(t).unwrap()] * *x;
                        }
                    }
                    s * *scale
                }
            })
            .collect()
    }

    fn apply(&self, v: &[F]) -> Vec<F> {
        let mut out = vec![F::ZERO; v.len()];
        for (c, w) in self.cols.iter().zip(v) {
            if *w == F::ZERO {
                continue;
            }
            match c {
                Col::Standard(k) => out[*k] += *w,
                Col::Border(g, lead, scale) => {
                    let w = *w * *scale;
                    for (t, x) in g.terms() {
                        if t != lead {
                            out[self.q.index_of(t).unwrap()] += w * *x;
                        }
                    }
                }
            }
        }
        out
    }
}

/// Every block on its own scoped thread, the same harness for both operators.
fn on_blocks<F: FiniteField + Send + Sync>(
    blocks: &[Range<usize>],
    f: impl Fn(Range<usize>) -> Vec<F> + Sync,
) -> Vec<F> {
    if blocks.len() == 1 {
        return f(blocks[0].clone());
    }
    std::thread::scope(|s| {
        let parts: Vec<_> = blocks
            .iter()
            .map(|r| {
                let f = &f;
                let r = r.clone();
                s.spawn(move || f(r))
            })
            .collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    })
}

fn median<F>(mut product: impl FnMut() -> Vec<F>) -> u128 {
    drop(black_box(product()));
    let mut ns: Vec<u128> = (0..7)
        .map(|_| {
            let now = Instant::now();
            let out = black_box(product());
            let ns = now.elapsed().as_nanos();
            drop(out);
            ns
        })
        .collect();
    ns.sort_unstable();
    ns[3]
}

fn run<const N: usize, F: FiniteField + Send + Sync>(
    name: &str,
    system: Vec<Poly<N, F>>,
    timed: bool,
) {
    let clock = Instant::now();
    let (basis, _) = f4_with_options(&system, ORDER, &F4Options::default()).unwrap();
    let f4_s = clock.elapsed().as_secs_f64();
    let options = FglmOptions {
        conversion_strategy: ConversionStrategy::Wiedemann,
        wiedemann_workers: 8,
        max_quotient_dimension: usize::MAX,
        max_operator_entries: usize::MAX,
        max_operator_bytes: usize::MAX,
        max_span_entries: usize::MAX,
        max_span_bytes: usize::MAX,
        ..FglmOptions::recommended()
    };
    let control = FglmControl::unlimited();
    let mut stats = QuotientStatistics::default();
    let baseline = HEAP.reset_peak();
    let algebra = QuotientAlgebra::new_controlled_borrowing(
        &basis,
        ORDER,
        &options,
        &control,
        &mut stats,
        Some(N - 1),
    )
    .unwrap();
    let construction = HEAP.peak_since(baseline);
    let d = algebra.dimension();
    let op = algebra.operator(N - 1);
    let q = algebra.quotient_basis();
    let index = BorderIndex::new(q);
    let leads: HashMap<_, _> = basis
        .iter()
        .map(|g| (g.leading_monomial(ORDER), g))
        .collect();
    let mut missing = 0;
    let cols: Vec<_> = index
        .column_targets(N - 1)
        .iter()
        .map(|target| match *target {
            ColumnTarget::Standard(k) => Col::Standard(k),
            ColumnTarget::Border(b) => {
                let m = index.monomials()[b];
                match leads.get(&m) {
                    Some(g) => Col::Border(*g, m, -g.leading_coefficient(ORDER).inverse()),
                    None => {
                        missing += 1;
                        Col::Standard(usize::MAX)
                    }
                }
            }
        })
        .collect();
    let implicit = Implicit { q, cols };
    let tail_terms: usize = implicit
        .cols
        .iter()
        .map(|c| match c {
            Col::Border(g, ..) => g.terms().len() - 1,
            Col::Standard(_) => 0,
        })
        .sum();
    let standard = op.standard_columns();
    let mut row = format!(
        r#"{{"name":"{name}","n":{N},"d":{d},"f4_s":{f4_s:.3},"standard":{standard},"dense":{},"missing":{missing},"cells":{},"entries":{},"operator":{},"implicit_columns":{},"used_terms":{tail_terms},"term_bytes":{},"construction":{construction}"#,
        op.dense_columns(),
        op.stored_cells(),
        op.stored_entries(),
        op.stored_bytes(),
        implicit.column_bytes(),
        size_of::<(Monomial<N>, F)>(),
    );
    if missing == 0 {
        // Equality: three vectors, both directions, every entry.
        for seed in [1u64, 7, 1_000_003] {
            let v: Vec<F> = (0..d as u64)
                .map(|i| F::new(i.wrapping_mul(i).wrapping_add(seed) % 4_294_967_291))
                .collect();
            assert_eq!(implicit.apply(&v), op.apply(&v), "{name} forward");
            assert_eq!(
                implicit.transpose_range(&v, 0..d),
                op.apply_transpose(&v),
                "{name} transpose"
            );
            for w in [2, 8] {
                let blocks = op.transpose_blocks(w);
                assert_eq!(
                    on_blocks(&blocks, |r| implicit.transpose_range(&v, r)),
                    op.apply_transpose(&v),
                    "{name} blocks"
                );
            }
        }
        row += r#","equal":true"#;
        if timed {
            let v: Vec<F> = (0..d as u64).map(|i| F::new(i * i + 7)).collect();
            let sf = median(|| op.apply(black_box(&v)));
            let mf = median(|| implicit.apply(black_box(&v)));
            row += &format!(r#","forward_ns":[{sf},{mf}]"#);
            for w in [1, 8, 16] {
                let blocks = op.transpose_blocks(w);
                let st = median(|| on_blocks(&blocks, |r| op.transpose_range(black_box(&v), r)));
                let mt = median(|| {
                    on_blocks(&blocks, |r| implicit.transpose_range(black_box(&v), r))
                });
                row += &format!(r#","transpose_{w}_ns":[{st},{mt}]"#);
            }
        }
    }
    drop(implicit);
    drop((algebra, index, leads));
    let base = HEAP.reset_peak();
    let clock = Instant::now();
    let (lex, s) = fglm_to_lex_with_control(&basis, ORDER, &options, &control);
    let conversion_s = clock.elapsed().as_secs_f64();
    let peak = HEAP.peak_since(base);
    lex.unwrap();
    assert_eq!(s.quotient_dimension, d);
    println!(
        r#"{row},"peak":{peak},"conversion_s":{conversion_s:.3},"route":"{:?}"}}"#,
        s.conversion_route
    );
}

fn main() {
    let name = std::env::args().nth(1).unwrap();
    match name.as_str() {
        "k6-wide" => run::<6, Wide>(&name, katsura(), false),
        "k6-gold" => run::<6, Gold>(&name, katsura(), false),
        "k6-m31" => run::<6, M31>(&name, katsura(), false),
        "k7-small" => run::<7, Small>(&name, katsura(), false),
        "k12" => run::<12, Wide>(&name, katsura(), true),
        "k13" => run::<13, Wide>(&name, katsura(), true),
        "k14" => run::<14, Wide>(&name, katsura(), true),
        "rp3" => run::<12, Gold>(&name, include!(env!("RP3")), true),
        "off" => run::<2, Wide>(
            &name,
            ["x^2-1", "y^2-x"]
                .map(|s| Poly::parse(s, ["x", "y"]).unwrap())
                .to_vec(),
            false,
        ),
        _ => panic!("unknown row"),
    }
}
