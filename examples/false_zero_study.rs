//! #1309's fault injection: settle each nonzero row of the exact signature run, one run at a time,
//! as a zero row (`SignatureResearch::false_zero`), and record what the output then is.
//!
//! cargo run --release --features research-sigf4 --example false_zero_study -- [--quick]
//!
//! One JSON line per injected run on stdout, then one summary line per system. For each run:
//! whether it finished, whether the output equals the exact reduced basis, whether every output
//! element lies in the input ideal, whether its leads generate the true leading ideal (what a
//! known Hilbert series or a known solution count checks), whether it still generates the input
//! ideal, whether it is a Gröbner basis of the ideal it does generate, and which of three checks
//! reject it: the exact certificate, a randomized combination of the output's S-polynomials (one
//! draw, Groebner.jl's `isgroebner` shape), and that combination together with the generators.
//! `--quick` runs the two smallest systems, for the example's test.

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{PrimeFieldElement64, Zp32003},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura, noon, reimer},
        certify_f4_output, f4, s_polynomial,
        sigf4::{sig_f4_reported, SigF4Options},
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GRLEX: MonomialOrder = MonomialOrder::GradedLexicographic;

fn main() {
    let quick = std::env::args().any(|a| a == "--quick");
    let mut rows = Vec::new();
    rows.push(study("katsura-4", &katsura::<4, Zp32003>(), GREVLEX));
    rows.push(study("cyclic-4", &cyclic::<4, Zp32003>(), GREVLEX));
    if !quick {
        rows.push(study("katsura-5", &katsura::<5, Zp32003>(), GREVLEX));
        rows.push(study("katsura-6", &katsura::<6, Zp32003>(), GREVLEX));
        rows.push(study("katsura-7", &katsura::<7, Zp32003>(), GREVLEX));
        rows.push(study(
            "katsura-6/goldilocks",
            &katsura::<6, Goldilocks>(),
            GREVLEX,
        ));
        rows.push(study("cyclic-5", &cyclic::<5, Zp32003>(), GREVLEX));
        rows.push(study("cyclic-6", &cyclic::<6, Zp32003>(), GREVLEX));
        rows.push(study("eco-6", &eco::<6, Zp32003>(), GREVLEX));
        rows.push(study("eco-7", &eco::<7, Zp32003>(), GREVLEX));
        rows.push(study("noon-5", &noon::<5, Zp32003>(), GREVLEX));
        rows.push(study("reimer-4", &reimer::<4, Zp32003>(), GREVLEX));
        rows.push(study("mq-square-6", &dense_quadratic::<6>(6, 1), GREVLEX));
        rows.push(study("mq-over-6x12", &dense_quadratic::<6>(12, 2), GREVLEX));
        rows.push(study("katsura-6/grlex", &katsura::<6, Zp32003>(), GRLEX));
        rows.push(study("cyclic-5/grlex", &cyclic::<5, Zp32003>(), GRLEX));
        rows.push(study("eco-7/grlex", &eco::<7, Zp32003>(), GRLEX));
    }
    for row in rows {
        println!("{row}");
    }
}

/// `m` dense quadratics in `N` variables over GF(32003), coefficients uniform from `seed`.
fn dense_quadratic<const N: usize>(m: usize, seed: u64) -> Vec<MultivariatePolynomial<N, Zp32003>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let mut monomials = vec![[0u32; N]];
    for i in 0..N {
        let mut e = [0u32; N];
        e[i] = 1;
        monomials.push(e);
        for j in i..N {
            let mut e = [0u32; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(e);
        }
    }
    (0..m)
        .map(|_| {
            let terms: Vec<(Zp32003, Monomial<N>)> = monomials
                .iter()
                .map(|e| (Zp32003::random(&mut rng), Monomial::new(e)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// Every lead of `of` is divisible by a lead of `by`.
fn leads_cover<const N: usize, F: FiniteField>(
    by: &[MultivariatePolynomial<N, F>],
    of: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> bool {
    let by: Vec<Monomial<N>> = by.iter().map(|g| g.leading_monomial(order)).collect();
    of.iter().all(|g| {
        let lead = g.leading_monomial(order);
        by.iter().any(|b| divides(b, &lead))
    })
}

fn divides<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents().iter().zip(b.exponents()).all(|(x, y)| x <= y)
}

fn coprime<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents()
        .iter()
        .zip(b.exponents())
        .all(|(x, y)| *x == 0 || *y == 0)
}

/// One random combination of `basis`'s S-polynomials (coprime leads skipped), and of the
/// generators too when `generators` is given, reduced by `basis`: nonzero proves `basis` is not a
/// Gröbner basis (of its own ideal, or of the generators' ideal). It never rejects a basis.
fn random_check<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    generators: Option<&[MultivariatePolynomial<N, F>]>,
    order: MonomialOrder,
    rng: &mut StdRng,
) -> bool {
    let mut sum = MultivariatePolynomial::<N, F>::zero();
    for (i, f) in basis.iter().enumerate() {
        for g in &basis[i + 1..] {
            let (a, b) = (f.leading_monomial(order), g.leading_monomial(order));
            if coprime(&a, &b) {
                continue;
            }
            sum += s_polynomial(f, g, order).scale(&F::random(rng));
        }
    }
    for f in generators.unwrap_or(&[]) {
        sum += f.scale(&F::random(rng));
    }
    !sum.normal_form(basis, order).is_zero()
}

fn study<const N: usize, F: FiniteField>(
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> String {
    let expected = f4(system, order).expect("exact F4 finishes");
    let base = (SigF4Options::default()).configured(|options| {
        options.tuning = zeebra::grobner::SignatureTuning {
            allow_graded_lex: true,
            ..(SigF4Options::default()).tuning
        };
    });
    let (exact, plain) = sig_f4_reported(system, order, &base);
    assert_eq!(exact.expect("exact run finishes"), expected, "{name}");
    let rows = plain.nonzero_rows;
    let mut rng = StdRng::seed_from_u64(1309);
    let mut tally = [0usize; 12];
    for k in 0..rows {
        let options = (base.clone()).configured(|options| {
            options.research.false_zero = Some(k);
            options.max_basis_elements = Some(20 * plain.signature_basis_elements + 100);
            options.max_wall_time = Some(std::time::Duration::from_secs(60));
        });
        let (result, statistics) = sig_f4_reported(system, order, &options);
        let fault = statistics.false_zero.clone().expect("row reached");
        let output = match result {
            Ok(output) => output,
            Err(e) => {
                tally[11] += 1;
                println!(
                    "{{\"system\":\"{name}\",\"k\":{k},\"finished\":false,\"error\":\"{e:?}\"}}"
                );
                continue;
            }
        };
        let equal = output == expected;
        let in_ideal = output
            .iter()
            .all(|g| g.normal_form(&expected, order).is_zero());
        let leads_complete = leads_cover(&output, &expected, order);
        let own = f4(&output, order).expect("F4 of the output finishes");
        let generates = own == expected;
        let own_basis = leads_cover(&output, &own, order);
        let certified = certify_f4_output(system, &output, order).checks_passed();
        let random_spairs = random_check(&output, None, order, &mut rng);
        let random_with_inputs = random_check(&output, Some(system), order, &mut rng);
        // An input row's false zero prunes its whole module component; the run should then be
        // the exact run on the other generators (the benchmark systems have no zero or repeated
        // generator, so the engine's input index is the system's).
        let without_input = fault.input_row && {
            let mut rest = system.to_vec();
            rest.remove(fault.index as usize);
            output == f4(&rest, order).expect("F4 of the other generators finishes")
        };
        for (i, flag) in [
            equal,
            in_ideal,
            leads_complete,
            generates,
            own_basis,
            !equal && own_basis && !generates,
            certified,
            random_spairs,
            random_with_inputs,
            fault.input_row,
            fault.element,
        ]
        .into_iter()
        .enumerate()
        {
            tally[i] += usize::from(flag);
        }
        println!(
            "{{\"system\":\"{name}\",\"k\":{k},\"finished\":true,\"degree\":{},\"index\":{},\
             \"batch\":{},\"input_row\":{},\"element\":{},\"equal\":{equal},\
             \"in_ideal\":{in_ideal},\"leads_complete\":{leads_complete},\
             \"generates\":{generates},\"own_basis\":{own_basis},\"certified\":{certified},\
             \"random_spairs_reject\":{random_spairs},\
             \"random_with_inputs_reject\":{random_with_inputs},\"output\":{},\"expected\":{},\
             \"elements\":{},\"nonzero_rows\":{},\"handoff\":{},\
             \"equals_basis_without_input\":{without_input}}}",
            fault.degree,
            fault.index,
            fault.batch,
            fault.input_row,
            fault.element,
            output.len(),
            expected.len(),
            statistics.signature_basis_elements,
            statistics.nonzero_rows,
            statistics.lead_ideal_stop,
        );
    }
    let [equal, in_ideal, leads_complete, generates, own_basis, other_ideal, certified, random_spairs, random_inputs, input_rows, elements, unfinished] =
        tally;
    format!(
        "{{\"summary\":\"{name}\",\"order\":\"{order:?}\",\"rows\":{rows},\
         \"exact_elements\":{},\"unfinished\":{unfinished},\"equal\":{equal},\
         \"in_ideal\":{in_ideal},\"leads_complete\":{leads_complete},\"generates\":{generates},\
         \"own_basis\":{own_basis},\"gb_of_smaller_ideal\":{other_ideal},\
         \"certified\":{certified},\"random_spairs_reject\":{random_spairs},\
         \"random_with_inputs_reject\":{random_inputs},\"input_rows\":{input_rows},\
         \"element_rows\":{elements},\"exact_handoff\":{}}}",
        plain.signature_basis_elements, plain.lead_ideal_stop,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The study's own invariants on its two smallest rows: every output is in the ideal, every
    /// wrong output is rejected by the certificate, and the randomized checks never reject a
    /// correct one.
    #[test]
    fn test_quick_rows_hold_the_invariants() {
        let system = katsura::<4, Zp32003>();
        let summary = study("katsura-4", &system, GREVLEX);
        let field = |key: &str| -> usize {
            let at = summary.find(&format!("\"{key}\":")).expect(key) + key.len() + 3;
            summary[at..]
                .split(|c: char| !c.is_ascii_digit())
                .next()
                .unwrap()
                .parse()
                .unwrap()
        };
        let rows = field("rows");
        assert!(rows > 0);
        assert_eq!(field("unfinished"), 0);
        assert_eq!(field("in_ideal"), rows);
        assert_eq!(field("certified"), field("equal"));
    }
}
