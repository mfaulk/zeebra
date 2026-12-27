use super::*;
use crate::grobner::benchmark_systems::{cyclic, eco, katsura, noon, planted};

type P = Zp2147483647;

fn serial(configure: impl FnOnce(&mut F4Options)) -> F4Options {
    F4Options::conventional()
        .configured(|options| options.parallel = F4Parallel::baseline())
        .configured(configure)
}

/// What the promotion changes: row operations and the inversions that make pivots.
fn work<const N: usize>(
    system: &[MultivariatePolynomial<N, P>],
    options: &F4Options,
) -> (Vec<MultivariatePolynomial<N, P>>, [usize; 2]) {
    let (basis, statistics) =
        f4_reported(system, MonomialOrder::GradedReverseLexicographic, options);
    (
        basis.expect("within limits"),
        [statistics.row_operations, statistics.pivot_inversions],
    )
}

/// The admission table of #2459's promotion rule: a generator of degree two and none above it.
#[test]
fn test_the_promotion_rule_admits_quadratic_input_and_nothing_of_higher_degree() {
    let point: Vec<P> = (1..=6).map(P::new).collect();
    assert!(F4Reduction::admits_quadratic(&katsura::<7, P>()));
    assert!(F4Reduction::admits_quadratic(&planted::<6, P>(&point)));
    // Unit coefficients on the listed exponents.
    let poly = |exponents: &[[u32; 3]]| {
        let terms: Vec<(Monomial<3>, P)> = exponents
            .iter()
            .map(|e| (Monomial::new(e), P::new(1)))
            .collect();
        MultivariatePolynomial::new(&terms)
    };
    let bilinear = [poly(&[[1, 0, 1], [0, 1, 0]]), poly(&[[0, 1, 1], [1, 0, 0]])];
    assert!(F4Reduction::admits_quadratic(&bilinear));
    assert!(!F4Reduction::admits_quadratic(&cyclic::<5, P>()));
    assert!(!F4Reduction::admits_quadratic(&eco::<6, P>()));
    assert!(!F4Reduction::admits_quadratic(&noon::<4, P>()));
    let linear = [poly(&[[1, 0, 0], [0, 1, 0]]), poly(&[[0, 0, 1]])];
    assert!(!F4Reduction::admits_quadratic(&linear));
    assert!(!F4Reduction::admits_quadratic::<3, P>(&[]));
    let cubic = [poly(&[[1, 1, 0]]), poly(&[[1, 1, 1], [0, 0, 1]])];
    assert!(!F4Reduction::admits_quadratic(&cubic));
}

/// On admitted input the rule does the forced promotion's work, on refused input the shipping
/// pass's, and the basis is the shipping pass's on both.
#[test]
fn test_the_promotion_rule_promotes_on_quadratic_input_only() {
    let off = serial(|_| {});
    let rule = serial(|options| options.reduction.promote_first_on_quadratic = true);
    let forced = serial(|options| options.reduction.promote_first = true);
    let admitted = katsura::<7, P>();
    let (basis, shipped) = work(&admitted, &off);
    assert_eq!(work(&admitted, &rule), work(&admitted, &forced));
    assert_eq!(work(&admitted, &rule).0, basis);
    assert_ne!(work(&admitted, &rule).1, shipped);
    let refused = cyclic::<5, P>();
    assert_eq!(work(&refused, &rule), work(&refused, &off));
    assert_ne!(work(&refused, &forced).1, work(&refused, &off).1);
    assert_eq!(work(&refused, &forced).0, work(&refused, &off).0);
}

/// Every pending switch is off at the three presets, and `with_pending_defaults` sets exactly the
/// seven: four shape rules, the uncounted forward pass and the two forward lanes.
#[test]
fn test_the_pending_defaults_are_off_at_every_preset_and_set_together() {
    fn pending(options: &F4Options) -> [bool; 7] {
        [
            options.signature.coprime_stop_on_overdetermined,
            options.signature.interreduction_lane_by_occupancy,
            options.signature.sparse_bilinear_parallel,
            options.reduction.promote_first_on_quadratic,
            options.reduction.uncounted_forward,
            options.lanes.prime31_lane,
            options.lanes.prime64_lane,
        ]
    }
    for preset in [
        F4Options::baseline(),
        F4Options::recommended(),
        F4Options::conventional(),
    ] {
        assert_eq!(pending(&preset), [false; 7]);
        let set = preset.clone().with_pending_defaults();
        assert_eq!(pending(&set), [true; 7]);
        let cleared = set.configured(|options| {
            options.signature.coprime_stop_on_overdetermined = false;
            options.signature.interreduction_lane_by_occupancy = false;
            options.signature.sparse_bilinear_parallel = false;
            options.reduction.promote_first_on_quadratic = false;
            options.reduction.uncounted_forward = false;
            options.lanes.prime31_lane = false;
            options.lanes.prime64_lane = false;
        });
        assert_eq!(cleared, preset);
    }
}
