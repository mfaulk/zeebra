//! One arity per binary, three field implementations. Count work only.
use zeebra::{
    fields::{Zp2147483647, Zp31, Zp32003},
    grobner::{
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, BatchObserver},
        f4_observed_reported,
        pairs::CriticalPair,
        sigf4::{sig_f4_reported, SigF4Options},
        F4Options, F4Parallel,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

#[derive(Default)]
struct Matrices;
impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Matrices {
    fn batch(&mut self, _: &MonicBasis<N, F>, _: &[CriticalPair<N>]) {}
    fn matrix(&mut self, m: &MacaulayMatrix<N, F>) {
        let degree = m.columns().iter().map(|c| c.degree()).max().unwrap_or(0);
        println!("f4 {degree} {} {}", m.num_rows(), m.num_columns());
    }
}

fn run<const N: usize, F: FiniteField>(input: &str) {
    let system = input
        .trim()
        .split("\n\n")
        .map(|row| {
            let terms = row
                .lines()
                .map(|line| {
                    let mut words = line.split_whitespace();
                    let c = F::new(words.next().unwrap().parse().unwrap());
                    let e: Vec<u32> = words.map(|w| w.parse().unwrap()).collect();
                    assert_eq!(e.len(), N);
                    (Monomial::<N>::new(&e), c)
                })
                .collect::<Vec<_>>();
            MultivariatePolynomial::new(&terms)
        })
        .collect::<Vec<_>>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let mut opts = F4Options::conventional();
    opts.parallel = F4Parallel::baseline();
    let (basis, stats) = f4_observed_reported(&system, order, &opts, &mut Matrices);
    let basis = basis.unwrap();
    println!("pair {}", stats.max_pair_degree);
    let options = SigF4Options::default().configured(|o| {
        o.workers = 1;
        o.measure_stages = true;
    });
    let (sig, stats) = sig_f4_reported(&system, order, &options);
    for b in stats.batch_series {
        assert!(b.completed);
        println!("sig {} {} {}", b.degree, b.rows, b.columns);
    }
    let sig = sig.unwrap();
    assert_eq!(basis.len(), sig.len());
    assert!(sig.iter().all(|p| basis.contains(p)));
    for p in basis {
        println!("poly");
        for (m, c) in p.terms() {
            println!("term {c} {:?}", m.exponents());
        }
    }
}

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let (field, input) = text.split_once('\n').unwrap();
    const N: usize = include!("arity.rs");
    match field {
        "31" => run::<N, Zp31>(input),
        "32003" => run::<N, Zp32003>(input),
        "2147483647" => run::<N, Zp2147483647>(input),
        _ => panic!("unknown field"),
    }
}
