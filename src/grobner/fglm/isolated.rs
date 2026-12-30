//! Lex conversion of a direct product with isolated univariate factors (#1967).

use super::{conversion::convert, FglmControl, FglmError, FglmOptions, FglmStage, FglmStatistics};
use crate::{FiniteField, Monomial, MonomialOrder, MultivariatePolynomial as Poly};

/// Work performed by [isolated-factor conversion](fglm_to_lex_with_isolated_factors).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct IsolatedFactorStatistics {
    /// Nonlinear univariate relations replaced by linear ones for conversion.
    pub factors: usize,
    /// Statistics for the system actually converted. Its dimension excludes the
    /// detached degrees. With no split these are ordinary full-system statistics.
    pub core: FglmStatistics,
}

/// Convert a Gröbner basis to reduced lex order, splitting isolated factors when possible.
///
/// Experimental opt-in. The source must already be a Gröbner basis for `order`, as for
/// [ordinary conversion](super::fglm_to_lex_with_control). Each monic nonlinear
/// univariate relation whose variable appears nowhere else is already reduced in lex
/// order. Keep the last variable for projection. Replace the other isolated relations
/// by their variables, convert once, then restore them. With no eligible relation the
/// ordinary algorithm runs on the original basis.
///
/// The dimension, operator and span budgets apply to the smaller conversion. The
/// temporary source copy and restored output are subject to the same resident check,
/// deadline and cancellation as the conversion. Support scanning and copying poll
/// between polynomials (reported as quotient enumeration), restoration between
/// factors and after the final sort (reported as the route that returned the basis).
/// The core stage timings exclude this extra work.
///
/// # Errors
/// As for [ordinary conversion](super::fglm_to_lex_with_control). Failure of the core
/// conversion is final. No retry on the full quotient or partial answer is returned.
pub fn fglm_to_lex_with_isolated_factors<const N: usize, F: FiniteField>(
    basis: &[Poly<N, F>],
    order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
) -> (Result<Vec<Poly<N, F>>, FglmError>, IsolatedFactorStatistics) {
    control.watch_resident(options.memory_ceiling);
    let mut stats = IsolatedFactorStatistics::default();
    stats.core.source_basis_elements = basis.len();
    let result = split(basis, order, options, control, &mut stats);
    if let Err(
        FglmError::DeadlineExceeded { stage }
        | FglmError::Cancelled { stage }
        | FglmError::MemoryCeilingExceeded { stage, .. },
    ) = result
    {
        stats.core.stopped_at = Some(stage);
    }
    (result, stats)
}

fn split<const N: usize, F: FiniteField>(
    basis: &[Poly<N, F>],
    order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    stats: &mut IsolatedFactorStatistics,
) -> Result<Vec<Poly<N, F>>, FglmError> {
    // Count polynomials, not terms. Occurrences in tails matter just as much as leaders.
    let mut uses = [0usize; N];
    let mut candidates = Vec::new();
    for (index, p) in basis.iter().enumerate() {
        control.poll(FglmStage::QuotientEnumeration)?;
        if p.is_constant() {
            // In particular the unit ideal has no variable relations to restore.
            candidates.clear();
            break;
        }
        let mut support = [false; N];
        for m in p.terms().keys() {
            for (used, &e) in support.iter_mut().zip(m.exponents()) {
                *used |= e != 0;
            }
        }
        for (count, present) in uses.iter_mut().zip(support) {
            *count += usize::from(present);
        }
        let mut variables = (0..N).filter(|&i| support[i]);
        if let (Some(i), None) = (variables.next(), variables.next()) {
            if i + 1 < N && p.degree() > 1 && p.leading_coefficient(order).is_one() {
                candidates.push((index, i));
            }
        }
    }
    candidates.retain(|&(_, i)| uses[i] == 1);
    stats.factors = candidates.len();
    if candidates.is_empty() {
        return convert(basis, order, options, control, &mut stats.core, None);
    }

    let mut core = Vec::with_capacity(basis.len());
    let mut pending = candidates.iter().copied().peekable();
    for (index, p) in basis.iter().enumerate() {
        control.poll(FglmStage::QuotientEnumeration)?;
        core.push(match pending.next_if(|&(j, _)| j == index) {
            Some((_, i)) => Poly::new(&[(Monomial::univariate(i, 1), F::one())]),
            None => p.clone(),
        });
    }
    let mut out = convert(&core, order, options, control, &mut stats.core, None)?;
    let stage = match stats.core.conversion_route {
        super::ConversionRoute::Wiedemann | super::ConversionRoute::BlockWiedemann => {
            FglmStage::Wiedemann
        }
        super::ConversionRoute::Classical => FglmStage::ClassicalWalk,
    };
    // The core ideal contains each replaced variable. Its reduced basis contains
    // that variable alone, and no other term can contain it. Restoring the monic
    // factors preserves reducedness and all cross S-pairs have coprime leaders.
    for (index, _) in candidates {
        control.poll(stage)?;
        let slot = out
            .iter_mut()
            .find(|p| **p == core[index])
            .ok_or(FglmError::NotAGrobnerBasis)?;
        *slot = basis[index].clone();
    }
    let lex = MonomialOrder::Lexicographic;
    crate::sorting::sort_by_monomial_descending(&mut out, lex, |p| p.leading_monomial(lex));
    control.poll(stage)?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp65537 as F,
        grobner::{fglm_to_lex_with_options, resource_policy::with_resident, ConversionStrategy},
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn basis(rows: &[&str]) -> Vec<Poly<3, F>> {
        rows.iter()
            .map(|p| Poly::parse(p, ["x", "y", "z"]).unwrap())
            .collect()
    }

    #[test]
    fn repeated_and_separable_factors_restore_in_lex_order() {
        let opts = FglmOptions::baseline();
        for first in ["x^2", "x^2-1", "x^2+x+1"] {
            let source = basis(&["z^3-z", first, "y^3-1"]);
            let (expected, full) = fglm_to_lex_with_options(&source, ORDER, &opts).unwrap();
            let (out, report) =
                fglm_to_lex_with_isolated_factors(&source, ORDER, &opts, &FglmControl::unlimited());
            assert_eq!(out.unwrap(), expected);
            assert_eq!(report.factors, 2);
            assert_eq!(report.core.quotient_dimension, 3);
            assert_eq!(full.quotient_dimension, 18);
        }
    }

    #[test]
    fn a_tail_blocks_the_split_even_with_the_same_leaders() {
        let opts = FglmOptions::baseline();
        for source in [
            basis(&["x^2-1", "y^3-x", "z^2-y"]),
            basis(&["2*x^2-1", "y", "z^2-1"]),
            basis(&["1", "x^2"]),
        ] {
            let (expected, stats) = fglm_to_lex_with_options(&source, ORDER, &opts).unwrap();
            let (out, report) =
                fglm_to_lex_with_isolated_factors(&source, ORDER, &opts, &FglmControl::unlimited());
            assert_eq!(report.factors, 0);
            assert_eq!(out.unwrap(), expected);
            assert_eq!(report.core, stats);
        }
    }

    #[test]
    fn cap_applies_to_the_only_walk() {
        let source = basis(&["x^2-1", "y^3-z", "z^2-y"]);
        let mut opts = FglmOptions::recommended();
        opts.conversion_strategy = ConversionStrategy::Classical;
        opts.max_quotient_dimension = 6;
        let run = |options: &FglmOptions| {
            fglm_to_lex_with_isolated_factors(&source, ORDER, options, &FglmControl::unlimited())
        };
        assert!(fglm_to_lex_with_options(&source, ORDER, &opts).is_err());
        let (out, report) = run(&opts);
        assert_eq!(
            out.unwrap(),
            fglm_to_lex_with_options(&source, ORDER, &FglmOptions::baseline())
                .unwrap()
                .0
        );
        assert_eq!(report.core.quotient_dimension, 6);
        opts.max_quotient_dimension = 5;
        assert_eq!(
            run(&opts).0,
            Err(FglmError::QuotientDimensionExceeded { limit: 5 })
        );
    }

    #[test]
    fn expired_deadline_and_infinite_core_return_no_basis() {
        let source = basis(&["x^2-1", "y^3-z"]);
        let opts = FglmOptions::recommended();
        let expired = FglmControl::unlimited().with_time_limit(std::time::Duration::ZERO);
        let (out, report) = fglm_to_lex_with_isolated_factors(&source, ORDER, &opts, &expired);
        assert!(matches!(out, Err(FglmError::DeadlineExceeded { .. })));
        assert_eq!(report.core.stopped_at, Some(FglmStage::QuotientEnumeration));

        let (out, report) =
            fglm_to_lex_with_isolated_factors(&source, ORDER, &opts, &FglmControl::unlimited());
        assert_eq!(report.factors, 1);
        assert_eq!(out, Err(FglmError::PositiveDimensional));
        assert_eq!(report.core.stopped_at, None);
    }

    #[test]
    fn stop_before_copy_and_during_conversion() {
        let source = basis(&["x^2", "y^3-z", "z^2-y"]);
        let opts = FglmOptions::recommended();
        let (out, report) = with_resident(1 << 30, || {
            fglm_to_lex_with_isolated_factors(
                &source,
                ORDER,
                &opts.with_memory_ceiling(1 << 28),
                &FglmControl::unlimited(),
            )
        });
        assert!(matches!(out, Err(FglmError::MemoryCeilingExceeded { .. })));
        assert_eq!(report.core.stopped_at, Some(FglmStage::QuotientEnumeration));
        let stop = |stage| {
            (stage == FglmStage::ClassicalWalk)
                .then_some(super::super::control::StopReason::Cancelled)
        };
        let control = FglmControl::unlimited().with_hook(&stop);
        let (out, report) = fglm_to_lex_with_isolated_factors(&source, ORDER, &opts, &control);
        assert_eq!(report.factors, 1);
        assert_eq!(report.core.stopped_at, Some(FglmStage::ClassicalWalk));
        assert_eq!(out.unwrap_err(), control.stopped().unwrap());
    }
}
