//! The contract every probabilistic Gröbner route returns under (#1326), and the randomized
//! two-part output check.
//!
//! The theorems are in `docs/research/false-zero-bound.md` (#1309). Two of them shape this file.
//! Theorem 3: a route that strengthens its zero tests as its *failed* tests accumulate holds a
//! whole-call bound `delta` fixed before the run, with no cap on the number of tests. Theorem 7: a
//! check of the S-pairs alone accepts every Gröbner basis of a smaller ideal, so the check here also
//! combines the generators.

use rand::{rngs::StdRng, SeedableRng};

use crate::{
    grobner::f4::{symbolic::MonicBasis, F4Statistics},
    poly::{MonomialMap, MonomialOrder},
    FiniteField, Monomial, MultivariatePolynomial,
};

/// Which engine produced a probabilistic basis.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum ProbabilisticRoute {
    /// Conventional F4 with block screening ([`f4_monte_carlo`](super::f4_monte_carlo)).
    ConventionalF4,
    /// The signature engine with a randomized zero test.
    Signature,
    /// A signature prefix handed over to screened conventional F4.
    Handover,
    /// A learned conventional-F4 trace replayed ([`ReplayTrace`](super::ReplayTrace)). The replay
    /// states no bound of its own: `run_bound` is `1.0` and the output check carries the guarantee.
    TraceReplay,
}

/// Where a call's seed came from, which decides whom the bound holds against.
///
/// The probability is over the seed. With [`Self::Entropy`] the bound holds for every input,
/// adversarial ones included. With [`Self::Fixed`] it holds for inputs chosen independently of the
/// seed, and not for an input crafted against it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum SeedSource {
    /// The caller supplied the seed, for reproducibility.
    Fixed,
    /// The seed was drawn from the operating system when the configuration was built.
    Entropy,
}

/// What the randomized output check found, when it ran.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OutputCheckOutcome {
    /// The check was not requested.
    NotRun,
    /// Every repetition accepted the basis.
    Accepted {
        /// Independent repetitions, each accepting a wrong basis with probability at most the atom.
        repetitions: u32,
    },
    /// A repetition rejected the probabilistic basis, which proves it wrong; the basis returned is
    /// the exact route's.
    RejectedThenExact {
        /// Repetitions requested.
        repetitions: u32,
    },
}

/// The guarantee a probabilistic basis was computed under, the same record for every route.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ProbabilisticGuarantee {
    /// The engine.
    pub route: ProbabilisticRoute,
    /// The seed the call's draws were derived from. With the input and options it reproduces the
    /// call.
    pub seed: u64,
    /// Where the seed came from.
    pub seed_source: SeedSource,
    /// The largest probability [`FiniteField::random`] gives any one element, `1/q` when uniform.
    pub atom: f64,
    /// `delta`: the probability, fixed before the run, that the run settles any row falsely. `1.0`
    /// when the configuration states no bound (a fixed test strength, or fault injection).
    pub run_bound: f64,
    /// Tests that failed, that is, found a row outside the pivot span. A diagnostic: the bound is
    /// `run_bound` whatever this is.
    pub failures: u64,
    /// The randomized output check.
    pub output_check: OutputCheckOutcome,
    /// Whether the exact certificate ran and passed.
    pub certified: bool,
}

// Its probabilities are never NaN: each is an atom, a bound in `[0, 1]`, or `1.0`.
impl Eq for ProbabilisticGuarantee {}

impl ProbabilisticGuarantee {
    /// Whether the returned basis is exact: certified, or recomputed exactly after a rejection.
    pub fn is_exact(&self) -> bool {
        self.certified
            || matches!(
                self.output_check,
                OutputCheckOutcome::RejectedThenExact { .. }
            )
    }

    /// An upper bound on the probability that the returned basis is not the reduced Gröbner basis:
    /// `0` when exact, and otherwise `min(run_bound, atom^repetitions)`.
    pub fn wrong_output_bound(&self) -> f64 {
        if self.is_exact() {
            return 0.0;
        }
        match self.output_check {
            OutputCheckOutcome::Accepted { repetitions } => self
                .run_bound
                .min(self.atom.powi(repetitions.min(i32::MAX as u32) as i32)),
            _ => self.run_bound,
        }
        .min(1.0)
    }
}

/// A basis from a probabilistic route: a distinct type, so it cannot be passed where an exact basis
/// is expected without the caller saying so. `S` is the producing engine's statistics.
#[derive(Clone, Debug)]
pub struct ProbabilisticBasis<const N: usize, F: FiniteField, S = F4Statistics> {
    /// Every element is in the input ideal. Unless [`ProbabilisticGuarantee::is_exact`], it is the
    /// reduced Gröbner basis with probability at least `1 - guarantee.wrong_output_bound()`, and
    /// otherwise generates a leading ideal strictly inside the true one.
    pub basis: Vec<MultivariatePolynomial<N, F>>,
    /// The bound, and what discharged or tightened it.
    pub guarantee: ProbabilisticGuarantee,
    /// The run's statistics.
    pub statistics: S,
}

/// What one call of [`randomized_output_check`] did.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OutputCheckReport {
    /// Whether every repetition's residue was zero. `false` proves the basis is not a Gröbner basis
    /// of the generators' ideal; `true` is wrong with probability at most `atom^repetitions`.
    pub accepted: bool,
    /// Repetitions requested. Fewer run when one rejects.
    pub repetitions: u32,
    /// Pairs of basis elements.
    pub pairs: u64,
    /// Pairs combined, after the product criterion and the strict chain criterion.
    pub pairs_kept: u64,
    /// Coefficient products, over the repetitions that ran: building the combination and reducing.
    pub products: u64,
}

/// The check's matrix, built once a call and shared by its repetitions.
///
/// Every monomial a repetition can reach is a column, sorted descending by the order: the tails of
/// the kept pairs' multiples, the generators' terms, and, closed under reduction, the tail of each
/// column's reducer. A column's reducer is the first basis element whose lead divides it, as in
/// [`MonicBasis::find_divisor`], so the support does not depend on the coefficients drawn.
struct CheckMatrix<const N: usize> {
    /// Per column: the basis element that reduces it, or `None` when no lead divides it.
    reducer: Vec<Option<u32>>,
    /// Per column: where its reducer's tail columns sit in `tails`.
    tail_span: Vec<(u32, u32)>,
    /// The columns of each reducer's tail, in the element's term order.
    tails: Vec<u32>,
    /// Per kept pair: the columns of the two multiples' tails, the first's then the second's.
    pair_columns: Vec<u32>,
    /// Per generator: the columns of its terms.
    generator_columns: Vec<u32>,
    columns: usize,
    _monomial: std::marker::PhantomData<Monomial<N>>,
}

impl<const N: usize> CheckMatrix<N> {
    fn new<F: FiniteField>(
        monic: &MonicBasis<N, F>,
        kept: &[(usize, usize, Monomial<N>)],
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> Self {
        let shifted_tail = |index: usize, lcm: &Monomial<N>| {
            let element = monic.element(index);
            let shift = lcm
                .checked_div(&element.leading_monomial)
                .expect("a lead divides its pair's lcm");
            element.terms[1..].iter().map(move |&(m, _)| m * shift)
        };

        // Discover every reachable monomial and its reducer; `found` is in discovery order.
        let mut slot: MonomialMap<N, u32> = MonomialMap::default();
        let mut found: Vec<Monomial<N>> = Vec::new();
        let mut visit = |m: Monomial<N>, found: &mut Vec<Monomial<N>>| {
            slot.entry(m).or_insert_with(|| {
                found.push(m);
                found.len() as u32 - 1
            });
        };
        for &(i, j, lcm) in kept {
            for m in shifted_tail(i, &lcm).chain(shifted_tail(j, &lcm)) {
                visit(m, &mut found);
            }
        }
        for generator in generators {
            for m in generator.terms().keys() {
                visit(*m, &mut found);
            }
        }
        let mut divisor: Vec<Option<(usize, Monomial<N>)>> = Vec::new();
        let mut next = 0;
        while next < found.len() {
            let m = found[next];
            let hit = monic.find_divisor(&m);
            if let Some((index, shift)) = hit {
                for &(t, _) in &monic.element(index).terms[1..] {
                    visit(t * shift, &mut found);
                }
            }
            divisor.push(hit);
            next += 1;
        }

        // Columns descending by the order; `rank[k]` is the column of `found[k]`.
        let mut by_order: Vec<u32> = (0..found.len() as u32).collect();
        by_order.sort_unstable_by(|&a, &b| order.cmp(&found[b as usize], &found[a as usize]));
        let mut rank = vec![0u32; found.len()];
        for (column, &k) in by_order.iter().enumerate() {
            rank[k as usize] = column as u32;
        }
        let column = |m: &Monomial<N>| rank[slot[m] as usize];

        let mut reducer = vec![None; found.len()];
        let mut tail_span = vec![(0, 0); found.len()];
        let mut tails = Vec::new();
        for (k, hit) in divisor.iter().enumerate() {
            if let Some((index, shift)) = hit {
                let start = tails.len() as u32;
                tails.extend(
                    monic.element(*index).terms[1..]
                        .iter()
                        .map(|&(t, _)| column(&(t * *shift))),
                );
                reducer[rank[k] as usize] = Some(*index as u32);
                tail_span[rank[k] as usize] = (start, tails.len() as u32);
            }
        }
        let pair_columns = kept
            .iter()
            .flat_map(|&(i, j, lcm)| shifted_tail(i, &lcm).chain(shifted_tail(j, &lcm)))
            .map(|m| column(&m))
            .collect();
        let generator_columns = generators
            .iter()
            .flat_map(|g| g.terms().keys().map(column))
            .collect();
        Self {
            reducer,
            tail_span,
            tails,
            pair_columns,
            generator_columns,
            columns: found.len(),
            _monomial: std::marker::PhantomData,
        }
    }
}

/// The two-part randomized check of `false-zero-bound.md` Theorem 7, `repetitions` times.
///
/// Each repetition draws one coefficient per kept S-pair of `basis` and one per generator, sums
/// the S-polynomials and generators under them, and reduces the sum by `basis`. A nonzero residue
/// rejects.
///
/// The reducer of a monomial is the first basis element whose lead divides it, a function of the
/// monomial alone. The reduction is therefore linear, and the residue of the sum is the same
/// combination of the summands' residues. So if any S-polynomial or generator has a nonzero
/// residue, a repetition accepts with probability at most the field's atom. If none has, `basis`
/// satisfies Buchberger's criterion and reduces every generator to zero.
///
/// Because the reducer depends on the monomial alone, so does every monomial a repetition can
/// reach. The check finds them once, as the columns of one matrix, and each repetition reduces a
/// dense vector over those columns from the largest down (#1190).
///
/// The caller supplies what the check does not test: that `basis` lies in the generators' ideal
/// (true of any engine output here, false zeros included) and that it is reduced. Given both,
/// acceptance of a basis other than the reduced Gröbner basis has probability at most
/// `atom^repetitions`, whatever happened in the run that produced it. Draw `seed` independently of
/// that run.
///
/// # Panics
/// If `basis` contains a zero polynomial.
pub fn randomized_output_check<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    seed: u64,
    repetitions: u32,
) -> OutputCheckReport {
    let monic = MonicBasis::new(basis, order);
    let leads: Vec<Monomial<N>> = monic.leading_monomials().collect();
    let mut report = OutputCheckReport {
        accepted: true,
        repetitions,
        ..OutputCheckReport::default()
    };

    let coprime = |a: &Monomial<N>, b: &Monomial<N>| {
        a.exponents()
            .iter()
            .zip(b.exponents())
            .all(|(x, y)| *x == 0 || *y == 0)
    };
    let mut kept: Vec<(usize, usize, Monomial<N>)> = Vec::new();
    for i in 0..leads.len() {
        for j in i + 1..leads.len() {
            report.pairs += 1;
            let (a, b) = (leads[i], leads[j]);
            if coprime(&a, &b) {
                continue;
            }
            let lcm = Monomial::lcm(&a, &b);
            // The strict chain criterion: a third lead dividing the lcm whose pairs with both have
            // a strictly smaller lcm. Those pairs are kept or dropped by the same rules, so by
            // induction on the lcm this pair has a standard representation when the kept ones do.
            let chained = leads.iter().enumerate().any(|(k, c)| {
                k != i
                    && k != j
                    && lcm.checked_div(c).is_some()
                    && Monomial::lcm(&a, c) != lcm
                    && Monomial::lcm(&b, c) != lcm
            });
            if !chained {
                kept.push((i, j, lcm));
            }
        }
    }
    report.pairs_kept = kept.len() as u64;
    if repetitions == 0 {
        return report;
    }

    let matrix = CheckMatrix::new(&monic, &kept, generators, order);
    let mut rng = StdRng::seed_from_u64(seed);
    let mut sum = vec![F::ZERO; matrix.columns];
    for _ in 0..repetitions {
        sum.iter_mut().for_each(|v| *v = F::ZERO);
        let mut columns = matrix.pair_columns.iter();
        for &(i, j, _) in &kept {
            let c = F::random(&mut rng);
            for (index, sign) in [(i, c), (j, -c)] {
                // The leads cancel, so the combination starts below each pair's lcm.
                let tail = &monic.element(index).terms[1..];
                for (&(_, v), &column) in tail.iter().zip(columns.by_ref()) {
                    sum[column as usize] += sign * v;
                }
                report.products += tail.len() as u64;
            }
        }
        // A term map unchanged since the matrix was built iterates in the same order.
        let mut columns = matrix.generator_columns.iter();
        for generator in generators {
            let c = F::random(&mut rng);
            for ((_, v), &column) in generator.terms().iter().zip(columns.by_ref()) {
                sum[column as usize] += c * *v;
            }
            report.products += generator.terms().len() as u64;
        }

        for column in 0..matrix.columns {
            let c = sum[column];
            if c.is_zero() {
                continue;
            }
            let Some(index) = matrix.reducer[column] else {
                report.accepted = false;
                return report;
            };
            let tail = &monic.element(index as usize).terms[1..];
            let (start, end) = matrix.tail_span[column];
            report.products += tail.len() as u64;
            // Every tail column is below `column`, so it is reduced later in this sweep.
            for (&(_, v), &target) in tail.iter().zip(&matrix.tails[start as usize..end as usize]) {
                sum[target as usize] -= c * v;
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::{
        randomized_output_check, OutputCheckOutcome, OutputCheckReport, ProbabilisticGuarantee,
        ProbabilisticRoute, SeedSource,
    };
    use crate::{
        fields::{Zp2147483647, Zp541},
        grobner::{
            benchmark_systems::{cyclic, eco, katsura},
            f4::f4,
            sigf4::{sig_f4_reported, SigF4Options},
        },
        poly::MonomialOrder,
        MultivariatePolynomial,
    };

    use crate::{grobner::f4::symbolic::MonicBasis, FiniteField, Monomial};
    use rand::{rngs::StdRng, SeedableRng};
    use std::collections::{BinaryHeap, HashMap, HashSet};

    type F = Zp2147483647;

    /// A monomial ordered by a monomial order, for the reduction's heap.
    struct Ordered<const N: usize>(Monomial<N>, MonomialOrder);

    impl<const N: usize> PartialEq for Ordered<N> {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }
    impl<const N: usize> Eq for Ordered<N> {}
    impl<const N: usize> PartialOrd for Ordered<N> {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }
    impl<const N: usize> Ord for Ordered<N> {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            self.1.cmp(&self.0, &other.0)
        }
    }

    /// The check as it was before #1190: a hash map and a heap. Kept as the oracle the matrix form
    /// must equal report for report.
    fn heap_reference_check<const N: usize, F: FiniteField>(
        generators: &[MultivariatePolynomial<N, F>],
        basis: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        seed: u64,
        repetitions: u32,
    ) -> OutputCheckReport {
        let monic = MonicBasis::new(basis, order);
        let leads: Vec<Monomial<N>> = monic.leading_monomials().collect();
        let mut report = OutputCheckReport {
            accepted: true,
            repetitions,
            ..OutputCheckReport::default()
        };

        let coprime = |a: &Monomial<N>, b: &Monomial<N>| {
            a.exponents()
                .iter()
                .zip(b.exponents())
                .all(|(x, y)| *x == 0 || *y == 0)
        };
        let mut kept: Vec<(usize, usize, Monomial<N>)> = Vec::new();
        for i in 0..leads.len() {
            for j in i + 1..leads.len() {
                report.pairs += 1;
                let (a, b) = (leads[i], leads[j]);
                if coprime(&a, &b) {
                    continue;
                }
                let lcm = Monomial::lcm(&a, &b);
                // The strict chain criterion: a third lead dividing the lcm whose pairs with both have
                // a strictly smaller lcm. Those pairs are kept or dropped by the same rules, so by
                // induction on the lcm this pair has a standard representation when the kept ones do.
                let chained = leads.iter().enumerate().any(|(k, c)| {
                    k != i
                        && k != j
                        && lcm.checked_div(c).is_some()
                        && Monomial::lcm(&a, c) != lcm
                        && Monomial::lcm(&b, c) != lcm
                });
                if !chained {
                    kept.push((i, j, lcm));
                }
            }
        }
        report.pairs_kept = kept.len() as u64;

        let mut rng = StdRng::seed_from_u64(seed);
        for _ in 0..repetitions {
            let mut sum: HashMap<Monomial<N>, F> = HashMap::new();
            for &(i, j, lcm) in &kept {
                let c = F::random(&mut rng);
                for (index, sign) in [(i, c), (j, -c)] {
                    let element = monic.element(index);
                    let shift = lcm
                        .checked_div(&element.leading_monomial)
                        .expect("a lead divides its pair's lcm");
                    // The leads cancel, so the combination starts below each pair's lcm.
                    for &(m, v) in &element.terms[1..] {
                        *sum.entry(m * shift).or_insert(F::ZERO) += sign * v;
                    }
                    report.products += element.terms.len() as u64 - 1;
                }
            }
            for generator in generators {
                let c = F::random(&mut rng);
                for (m, v) in generator.terms() {
                    *sum.entry(*m).or_insert(F::ZERO) += c * *v;
                }
                report.products += generator.terms().len() as u64;
            }

            let mut heap: BinaryHeap<Ordered<N>> = sum.keys().map(|&m| Ordered(m, order)).collect();
            let mut seen: HashSet<Monomial<N>> = sum.keys().copied().collect();
            while let Some(Ordered(m, _)) = heap.pop() {
                let Some(c) = sum.remove(&m).filter(|c| !c.is_zero()) else {
                    continue;
                };
                let Some((index, shift)) = monic.find_divisor(&m) else {
                    report.accepted = false;
                    return report;
                };
                let element = monic.element(index);
                report.products += element.terms.len() as u64 - 1;
                for &(t, v) in &element.terms[1..] {
                    let shifted = t * shift;
                    *sum.entry(shifted).or_insert(F::ZERO) -= c * v;
                    // Every term reached is below `m` and everything popped is at or above it, so a
                    // monomial seen before is still on the heap.
                    if seen.insert(shifted) {
                        heap.push(Ordered(shifted, order));
                    }
                }
            }
        }
        report
    }
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn guarantee(run_bound: f64, output_check: OutputCheckOutcome) -> ProbabilisticGuarantee {
        ProbabilisticGuarantee {
            route: ProbabilisticRoute::ConventionalF4,
            seed: 1,
            seed_source: SeedSource::Fixed,
            atom: 0.5_f64.powi(31),
            run_bound,
            failures: 0,
            output_check,
            certified: false,
        }
    }

    /// The stated bound is the run's alone without a check, the smaller of the two after an
    /// accepted check, and zero once the basis is certified or recomputed exactly.
    #[test]
    fn test_the_stated_bound_combines_the_run_and_the_check() {
        let delta = 0.5_f64.powi(32);
        let plain = guarantee(delta, OutputCheckOutcome::NotRun);
        assert_eq!(plain.wrong_output_bound(), delta);
        assert!(!plain.is_exact());

        let checked = guarantee(delta, OutputCheckOutcome::Accepted { repetitions: 2 });
        assert_eq!(checked.wrong_output_bound(), 0.5_f64.powi(62));
        let weak = guarantee(1.0, OutputCheckOutcome::Accepted { repetitions: 1 });
        assert_eq!(weak.wrong_output_bound(), 0.5_f64.powi(31));
        assert_eq!(
            guarantee(1.0, OutputCheckOutcome::NotRun).wrong_output_bound(),
            1.0
        );

        let rerun = guarantee(
            1.0,
            OutputCheckOutcome::RejectedThenExact { repetitions: 1 },
        );
        assert!(rerun.is_exact());
        assert_eq!(rerun.wrong_output_bound(), 0.0);
        let certified = ProbabilisticGuarantee {
            certified: true,
            ..plain
        };
        assert_eq!(certified.wrong_output_bound(), 0.0);
    }

    /// The check accepts the reduced basis of each family at every seed: it never rejects a
    /// correct basis.
    #[test]
    fn test_the_check_accepts_every_exact_basis() {
        fn check<const N: usize>(system: Vec<MultivariatePolynomial<N, F>>, name: &str) {
            for order in [GREVLEX, MonomialOrder::Lexicographic] {
                let basis = f4(&system, order).unwrap();
                for seed in [0, 7, u64::MAX] {
                    let report = randomized_output_check(&system, &basis, order, seed, 2);
                    assert!(report.accepted, "{name} seed {seed}");
                    assert!(report.pairs_kept <= report.pairs, "{name}");
                    assert!(report.products > 0, "{name}");
                }
            }
        }
        check(katsura::<4, F>(), "katsura-4");
        check(cyclic::<4, F>(), "cyclic-4");
        check(eco::<5, F>(), "eco-5");
    }

    /// The check rejects a basis with an element removed, which fails Buchberger's criterion or
    /// leaves a generator irreducible.
    #[test]
    fn test_the_check_rejects_a_truncated_basis() {
        let system = katsura::<4, F>();
        let basis = f4(&system, GREVLEX).unwrap();
        for drop in 0..basis.len() {
            let mut short = basis.clone();
            short.remove(drop);
            let report = randomized_output_check(&system, &short, GREVLEX, 3, 1);
            assert!(!report.accepted, "without element {drop}");
        }
    }

    /// The reduced basis of a proper sub-ideal passes any S-pair check, and is rejected only
    /// because the generators are combined too (Theorem 7's second case).
    #[test]
    fn test_the_generator_part_rejects_a_basis_of_a_smaller_ideal() {
        let system = katsura::<4, F>();
        for dropped in 0..system.len() {
            let mut fewer = system.clone();
            fewer.remove(dropped);
            let smaller = f4(&fewer, GREVLEX).unwrap();
            assert!(
                randomized_output_check(&fewer, &smaller, GREVLEX, 5, 1).accepted,
                "a basis of its own ideal"
            );
            assert!(randomized_output_check::<4, F>(&[], &smaller, GREVLEX, 5, 1).accepted);
            assert!(
                !randomized_output_check(&system, &smaller, GREVLEX, 5, 1).accepted,
                "without generator {dropped}"
            );
        }
    }

    /// Fault injection on the signature engine: every false zero that changes the output is
    /// rejected by the check, and every one that does not is accepted.
    #[test]
    fn test_the_check_rejects_every_wrong_signature_output() {
        let system = katsura::<4, F>();
        let expected = f4(&system, GREVLEX).unwrap();
        let rows = sig_f4_reported(&system, GREVLEX, &SigF4Options::default())
            .1
            .nonzero_rows;
        let mut wrong = 0;
        for k in 0..rows {
            let options = SigF4Options {
                research: crate::grobner::sigf4::SignatureResearch {
                    false_zero: Some(k),
                    ..(SigF4Options::default()).research
                },
                ..SigF4Options::default()
            };
            let output = sig_f4_reported(&system, GREVLEX, &options).0.unwrap();
            let report = randomized_output_check(&system, &output, GREVLEX, k as u64, 1);
            assert_eq!(report.accepted, output == expected, "false zero at row {k}");
            wrong += usize::from(output != expected);
        }
        assert!(wrong > 0, "no false zero of {rows} changed the output");
    }

    /// #1190: the matrix form reports what the heap form did, draw for draw: the verdict, the
    /// pairs and every product. Exact bases, a truncated basis, a smaller ideal's basis, both
    /// orders, a small field where coefficients cancel more often, and no repetition at all.
    #[test]
    fn test_the_matrix_check_equals_the_heap_check() {
        fn agree<const N: usize, G: FiniteField>(
            generators: &[MultivariatePolynomial<N, G>],
            basis: &[MultivariatePolynomial<N, G>],
            order: MonomialOrder,
            name: &str,
        ) -> bool {
            let mut accepted = true;
            for seed in [0, 7, u64::MAX] {
                for repetitions in [0, 1, 2, 4] {
                    let matrix =
                        randomized_output_check(generators, basis, order, seed, repetitions);
                    let heap = heap_reference_check(generators, basis, order, seed, repetitions);
                    assert_eq!(matrix, heap, "{name} seed {seed} repetitions {repetitions}");
                    accepted &= matrix.accepted;
                }
            }
            accepted
        }
        fn family<const N: usize, G: FiniteField>(
            system: Vec<MultivariatePolynomial<N, G>>,
            name: &str,
            orders: &[MonomialOrder],
        ) {
            for &order in orders {
                let basis = f4(&system, order).unwrap();
                assert!(agree(&system, &basis, order, name), "{name} exact");
                let short: Vec<_> = basis[1..].to_vec();
                assert!(!agree(&system, &short, order, name), "{name} truncated");
                let fewer = &system[1..];
                let smaller = f4(fewer, order).unwrap();
                assert!(agree(fewer, &smaller, order, name), "{name} own ideal");
                assert!(
                    !agree(&system, &smaller, order, name),
                    "{name} smaller ideal"
                );
            }
        }
        let both = [GREVLEX, MonomialOrder::Lexicographic];
        family(katsura::<4, F>(), "katsura-4", &both);
        family(cyclic::<4, F>(), "cyclic-4", &both);
        family(eco::<5, F>(), "eco-5", &both);
        family(katsura::<4, Zp541>(), "katsura-4 @ 541", &both);
        family(katsura::<6, F>(), "katsura-6", &[GREVLEX]);
        family(eco::<6, Zp541>(), "eco-6 @ 541", &[GREVLEX]);
    }
}
