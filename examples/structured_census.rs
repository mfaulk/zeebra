//! #1986. Read one prime-field system from research/1986-structured/panel.py.
//! Input is p, arity, equation count, one block label per variable, then for
//! each equation its term count followed by (coefficient, exponent vector).
use zeebra::{
    fields::{
        BabyBear, Zp18446744069414584321, Zp18446744073709551557, Zp2147483647, Zp31, Zp32003,
    },
    grobner::{
        bilinear_census::bidegree_census,
        planning::{multigrading, BlockSplit},
        F4Options,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

fn run<const N: usize, F: FiniteField>(input: &mut impl Iterator<Item = u64>) {
    let mut read = || usize::try_from(input.next().unwrap()).unwrap();
    let n = read();
    let m = read();
    assert!((1..=N).contains(&n));
    let mut labels: Vec<_> = (0..n).map(|_| read()).collect();
    // Trailing inactive variables leave grevlex and block degrees unchanged.
    labels.resize(N, labels[n - 1]);
    let split = BlockSplit::new(labels).unwrap();
    let system: Vec<MultivariatePolynomial<N, F>> = (0..m)
        .map(|_| {
            let count = input.next().unwrap();
            let terms: Vec<_> = (0..count)
                .map(|_| {
                    let c = F::new(input.next().unwrap());
                    let mut e = [0; N];
                    for v in &mut e[..n] {
                        *v = u32::try_from(input.next().unwrap()).unwrap();
                    }
                    (c, Monomial::new(&e))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    assert!(input.next().is_none());
    let homogeneous = multigrading(&system, &split).unwrap().is_multihomogeneous();
    let (basis, _, census) = bidegree_census(
        &system,
        &split,
        MonomialOrder::GradedReverseLexicographic,
        &F4Options::conventional(),
    )
    .unwrap();
    println!(
        "basis {} {} {}",
        basis.len(),
        basis.iter().map(|p| p.degree()).max().unwrap_or(0),
        homogeneous
    );
    for b in census.batches() {
        assert_eq!(b.rows, b.blocks.iter().map(|x| x.rows).sum::<usize>());
        assert_eq!(
            b.nonzeros,
            b.blocks.iter().map(|x| x.nonzeros).sum::<usize>()
        );
        assert!(!homogeneous || b.block_diagonal());
        let peak = b.largest_block().unwrap();
        println!(
            "batch {} {} {} {} {} {} {} {:?}",
            b.degree,
            b.rows,
            b.columns,
            b.regrouped_columns(),
            b.homogeneous_rows,
            peak.rows,
            peak.columns,
            peak.multidegree
        );
    }
    if std::env::args().any(|arg| arg == "--basis") {
        for p in &basis {
            println!("poly");
            for (m, c) in p.terms() {
                println!("term {c} {:?}", &m.exponents()[..n]);
            }
        }
    }
}
fn main() {
    let data = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut input = data.split_whitespace().map(|s| s.parse().unwrap());
    match input.next().unwrap() {
        31 => run::<24, Zp31>(&mut input),
        32003 => run::<24, Zp32003>(&mut input),
        2147483647 => run::<24, Zp2147483647>(&mut input),
        18446744069414584321 => run::<24, Zp18446744069414584321>(&mut input),
        18446744073709551557 => run::<24, Zp18446744073709551557>(&mut input),
        2013265921 => run::<314, BabyBear>(&mut input),
        p => panic!("unsupported characteristic {p}"),
    }
}
