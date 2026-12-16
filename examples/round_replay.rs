//! #1990. See research/1990-round-replay for the public inputs and wire format.
use zeebra::{
    fields::{BabyBear, KoalaBear, Zp18446744069414584321, Zp18446744073709551557},
    grobner::{f4::tracing, F4Options, F4Parallel, ReplayCheck, ReplayOutcome, ReplayTrace},
    linalg::work,
    KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

fn read<const N: usize, F: KnownOrder>(
    it: &mut impl Iterator<Item = u64>,
) -> Vec<MultivariatePolynomial<N, F>> {
    (0..it.next().unwrap())
        .map(|_| {
            let pairs: Vec<_> = (0..it.next().unwrap())
                .map(|_| {
                    let c = F::new(it.next().unwrap());
                    let mut e = [0; N];
                    for x in &mut e {
                        *x = u32::try_from(it.next().unwrap()).unwrap();
                    }
                    (c, Monomial::new(&e))
                })
                .collect();
            MultivariatePolynomial::new(&pairs)
        })
        .collect()
}

fn run<const N: usize, F: KnownOrder>(it: &mut impl Iterator<Item = u64>) {
    let order = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::conventional().configured(|o| o.parallel = F4Parallel::baseline());
    let source = read::<N, F>(it);
    let (basis, trace) = ReplayTrace::learn(&source, order, &options).unwrap();
    let (reference, original) = tracing::learn(&source, order, &options).unwrap();
    assert_eq!(basis, reference);
    drop((basis, reference));
    while let Some(seed) = it.next() {
        let system = read::<N, F>(it);
        let ((cold, observed), report) =
            work::measure(|| tracing::learn(&system, order, &options).unwrap());
        let cmp = tracing::compare(&original, &observed);
        let forward: usize = report
            .batches
            .iter()
            .map(|b| b.forward.coefficient_products)
            .sum();
        let backward: usize = report
            .batches
            .iter()
            .map(|b| b.backward.coefficient_products)
            .sum();
        let prefix: usize = report
            .batches
            .iter()
            .take(cmp.matched_rounds)
            .map(|b| b.forward.coefficient_products + b.backward.coefficient_products)
            .sum();
        let cold_rounds = observed.rounds.len();
        assert_eq!(report.batches.len(), cold_rounds);
        drop((observed, report));
        let (result, stats, status) = match trace
            .apply(&system, order, &options, ReplayCheck::new(seed))
            .unwrap()
        {
            ReplayOutcome::Replayed(r) => (r.basis, r.statistics, String::from("ok")),
            ReplayOutcome::FellBack {
                basis,
                reason,
                replay,
                ..
            } => (basis, replay, format!("{reason:?}")),
        };
        assert_eq!(cold, result);
        println!(
            "{seed}\t{}\t{}\t{}\t{:?}\t{status}\t{forward}\t{backward}\t{prefix}\t{}\t{}\t{}",
            original.rounds.len(),
            cold_rounds,
            cmp.matched_rounds,
            cmp.divergence,
            stats.forward_products,
            stats.backward_products,
            stats.check_products
        );
    }
}

fn main() {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut it = text.split_whitespace().map(|s| s.parse::<u64>().unwrap());
    match (it.next().unwrap(), it.next().unwrap()) {
        (2013265921, 314) => run::<314, BabyBear>(&mut it),
        (2130706433, 20) => run::<20, KoalaBear>(&mut it),
        (2130706433, 21) => run::<21, KoalaBear>(&mut it),
        (18446744069414584321, 11) => run::<11, Zp18446744069414584321>(&mut it),
        (18446744069414584321, 12) => run::<12, Zp18446744069414584321>(&mut it),
        (18446744073709551557, 7) => run::<7, Zp18446744073709551557>(&mut it),
        (18446744073709551557, 8) => run::<8, Zp18446744073709551557>(&mut it),
        (18446744073709551557, 9) => run::<9, Zp18446744073709551557>(&mut it),
        shape => panic!("unsupported panel shape {shape:?}"),
    }
}
