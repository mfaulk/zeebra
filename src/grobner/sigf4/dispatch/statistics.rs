//! What a signature run under `GradedEngine::Adaptive` reports in conventional F4's terms (#1680).
//!
//! A field of [`F4Statistics`] is filled from [`SigF4Statistics`] only where the two mean the same
//! thing. The guide's *Diagnostics on the signature route* table names every field that stays zero
//! and why (`docs/guide/grobner-bases.md`).

use super::{F4Options, F4Statistics, SigF4Statistics};
use crate::FiniteField;

/// `work` as conventional F4's statistics. The clocks are copied only under `measure_stages`, so
/// two runs' statistics compare equal without it, as conventional F4's do.
pub(super) fn conventional_terms<F: FiniteField>(
    work: &SigF4Statistics,
    measure_stages: bool,
) -> F4Statistics {
    let bytes_per_entry = F4Options::bytes_per_entry::<F>();
    let mut statistics = F4Statistics {
        common: work.common,
        signature_band_rows: work.band_rows,
        max_live_nonzeros: work.claim_peak_live_bytes / bytes_per_entry,
        bytes_per_entry,
        // The largest batch's charged bytes. Conventional F4 adds its dense buffers and
        // workspaces; the signature engine's schedule scratch is an upper bound kept apart
        // (`claim_peak_scratch_bytes`), so this is the charged part alone.
        max_estimated_bytes: work.claim_peak_live_bytes,
        // Multiples symbolic preprocessing added, and rows that reduced to zero: in the signature
        // engine only targets are reduced, so its zero rows are conventional F4's.
        reducer_rows: work.reducer_rows,
        zero_rows: work.zero_rows,
        // The working basis before interreduction. The signature basis only grows and its
        // elements are not rewritten, so its size at the end is its peak.
        peak_basis_elements: work.signature_basis_elements,
        peak_basis_terms: work.signature_basis_terms,
        interreduction_elements: work.reduced_basis_elements,
        ..F4Statistics::default()
    };
    if measure_stages {
        // Symbolic preprocessing, elimination (the rows' construction is inside it) and the final
        // interreduction. Pair bookkeeping has no stage in `stages`, as in conventional F4: it is
        // `total` less `stages.sum()`, which `signature_stages` divides (#1907).
        statistics.stages.symbolic = work.symbolic;
        statistics.stages.elimination = work.elimination;
        statistics.stages.interreduction = work.interreduction;
        statistics.total = work.total;
        statistics.signature_stages = work.signature_stages();
    }
    statistics
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::katsura,
            f4::{f4_reported, F4Diagnostics, F4Options, GradedEngine},
            SignatureRoute,
        },
        poly::MonomialOrder,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn adaptive(measure_stages: bool) -> F4Options {
        let options = F4Options {
            diagnostics: F4Diagnostics {
                measure_stages,
                ..F4Diagnostics::baseline()
            },
            ..F4Options::default()
        };
        assert_eq!(options.reduction.graded_engine, GradedEngine::Adaptive);
        options
    }

    /// #1680: a default call on a signature-route input with `measure_stages` set reports the
    /// signature engine's clocks, and the basis is the one an unmeasured call returns.
    #[test]
    fn test_a_default_signature_route_call_reports_its_stage_clocks() {
        let system = katsura::<7, Zp32003>();
        let (basis, s) = f4_reported(&system, GREVLEX, &adaptive(true));
        let route = s.graded_route.expect("a graded order is routed");
        assert_eq!(route.route, SignatureRoute::Signature);
        assert!(s.stages.symbolic > Duration::ZERO, "{:?}", s.stages);
        assert!(s.stages.elimination > Duration::ZERO, "{:?}", s.stages);
        assert!(s.stages.interreduction > Duration::ZERO, "{:?}", s.stages);
        assert!(s.total >= s.stages.sum(), "{:?} < {:?}", s.total, s.stages);
        let (unmeasured, _) = f4_reported(&system, GREVLEX, &adaptive(false));
        assert_eq!(basis.unwrap(), unmeasured.unwrap());
    }

    /// #1907: a measured signature-route call divides `total` less `stages.sum()` by stage, and
    /// an unmeasured one reports no stage.
    #[test]
    fn test_a_measured_signature_route_call_splits_its_remainder() {
        let system = katsura::<7, Zp32003>();
        let (_, s) = f4_reported(&system, GREVLEX, &adaptive(true));
        let split = s.signature_stages;
        assert!(split.pairs > Duration::ZERO, "{split:?}");
        assert!(split.criteria > Duration::ZERO, "{split:?}");
        assert!(split.update > Duration::ZERO, "{split:?}");
        assert!(split.elimination_setup > Duration::ZERO, "{split:?}");
        assert!(s.total >= s.stages.sum() + split.sum(), "{s:?}");
        let (_, unmeasured) = f4_reported(&system, GREVLEX, &adaptive(false));
        assert_eq!(unmeasured.signature_stages, Default::default());
    }

    /// The counters with a shared meaning are filled whether or not the clocks are, and the
    /// clocks stay zero without `measure_stages`, so two unmeasured runs compare equal.
    #[test]
    fn test_signature_route_counters_are_always_on_and_clocks_are_gated() {
        let system = katsura::<7, Zp32003>();
        let (basis, s) = f4_reported(&system, GREVLEX, &adaptive(false));
        let basis = basis.unwrap();
        assert!(s.reducer_rows > 0);
        assert!(s.peak_basis_elements >= basis.len());
        assert!(s.peak_basis_terms >= s.peak_basis_elements);
        assert_eq!(s.interreduction_elements, basis.len());
        assert!(s.max_estimated_bytes >= s.peak_live_bytes() && s.max_estimated_bytes > 0);
        assert_eq!(s.stages, Default::default());
        assert_eq!(s.total, Duration::ZERO);
        let (_, again) = f4_reported(&system, GREVLEX, &adaptive(false));
        assert_eq!(s, again);
        let (_, measured) = f4_reported(&system, GREVLEX, &adaptive(true));
        assert_eq!(measured.reducer_rows, s.reducer_rows);
        assert_eq!(measured.zero_rows, s.zero_rows);
    }
}
