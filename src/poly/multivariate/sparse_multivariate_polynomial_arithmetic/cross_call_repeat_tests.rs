use crate::{
    fields::PrimeFieldElement64,
    poly::{CrossCallRepeats, MonomialOrder, NormalFormCounts},
    MultivariatePolynomial,
};

type F = PrimeFieldElement64<13>;

fn parse(text: &str) -> MultivariatePolynomial<1, F> {
    MultivariatePolynomial::parse(text, ["x"]).expect("a polynomial")
}

/// One reduction on its own has nothing to repeat against: every step is a first sighting.
#[test]
fn test_a_single_call_reports_no_repeats() {
    let order = MonomialOrder::Lexicographic;
    let mut counts = NormalFormCounts::default();
    let mut repeats = CrossCallRepeats::default();

    parse("x^4").normal_form_counted_into(
        std::slice::from_ref(&parse("x - 1")),
        order,
        &mut counts,
        &mut repeats,
    );

    assert_eq!(repeats.calls(), 1);
    assert_eq!(repeats.steps(), counts.reduction_steps);
    assert_eq!(repeats.repeated_steps(), 0);
    assert_eq!(repeats.distinct_pairs(), counts.reduction_steps);
    assert_eq!(repeats.repeat_rate(), 0.0);
}

/// Popped monomials strictly descend within a call, so a `(quotient, reducer)` pair cannot
/// recur inside one reduction — which is what makes every repeat this counter reports a
/// repeat *across* calls.
#[test]
fn test_no_pair_recurs_within_one_call() {
    let order = MonomialOrder::Lexicographic;
    let divisors = [parse("x^3 - x^2 - x - 1"), parse("x^2 - x - 1")];
    let mut counts = NormalFormCounts::default();
    let mut repeats = CrossCallRepeats::default();

    parse("x^12 + x^9 + x^5").normal_form_counted_into(&divisors, order, &mut counts, &mut repeats);

    assert!(counts.reduction_steps > 1, "a reduction with several steps");
    assert_eq!(repeats.repeated_steps_within_one_call(), 0);
}

/// The same reduction run twice against the same divisors repeats every step, and every
/// repeat is reusable because the divisor tails did not change between the calls.
#[test]
fn test_the_same_reduction_twice_repeats_every_step_reusably() {
    let order = MonomialOrder::Lexicographic;
    let divisor = parse("x^2 - x - 1");
    let mut counts = NormalFormCounts::default();
    let mut repeats = CrossCallRepeats::default();

    for _ in 0..2 {
        parse("x^8").normal_form_counted_into(
            std::slice::from_ref(&divisor),
            order,
            &mut counts,
            &mut repeats,
        );
    }

    let steps_per_call = counts.reduction_steps / 2;
    assert!(steps_per_call > 0);
    assert_eq!(repeats.calls(), 2);
    assert_eq!(repeats.repeated_steps(), steps_per_call);
    assert_eq!(repeats.repeated_steps_with_the_same_tail(), steps_per_call);
    assert_eq!(repeats.repeat_rate(), 0.5);
    assert_eq!(repeats.reusable_rate(), 0.5);
}

/// And the tail fingerprint is what separates a repeat from a *reusable* repeat: the same
/// pair against a reducer whose tail has since been rewritten counts as repeated and not as
/// reusable, which is the distinction the interreduction loop's in-place update creates.
#[test]
fn test_a_rewritten_tail_repeats_without_being_reusable() {
    let order = MonomialOrder::Lexicographic;
    let mut counts = NormalFormCounts::default();
    let mut repeats = CrossCallRepeats::default();

    // Both divisors lead in `x^2`, so `x^4` takes the same two `(quotient, reducer lead)`
    // pairs under either — but their tails differ, so neither step is reusable.
    for tail in ["x^2 - x - 1", "x^2 - 2*x - 3"] {
        parse("x^4").normal_form_counted_into(
            std::slice::from_ref(&parse(tail)),
            order,
            &mut counts,
            &mut repeats,
        );
    }

    assert_eq!(repeats.calls(), 2);
    assert!(repeats.repeated_steps() > 0, "the pairs recur");
    assert_eq!(
        repeats.repeated_steps_with_the_same_tail(),
        0,
        "no repeat is reusable, because every tail was rewritten"
    );
    assert_eq!(repeats.reusable_rate(), 0.0);
}

/// The fingerprint recorded belongs to the reducer that was *applied*, not to the first one
/// scanned — the index is derived from the scan length, so an off-by-one here would silently
/// attribute one reducer's tail to another.
#[test]
fn test_the_fingerprint_follows_the_applied_reducer_not_the_first_scanned() {
    let order = MonomialOrder::Lexicographic;
    // `x^7` leads above `x^4` and can never apply, so the applicable reducer is at index 1.
    // Its tail differs between the calls while `x^7`'s empty tail does not: reading the
    // fingerprint off index 0 would report these repeats as reusable.
    let mut counts = NormalFormCounts::default();
    let mut differing = CrossCallRepeats::default();
    for tail in ["x^2 - x - 1", "x^2 - 2*x - 3"] {
        parse("x^4").normal_form_counted_into(
            &[parse("x^7"), parse(tail)],
            order,
            &mut counts,
            &mut differing,
        );
    }
    assert!(differing.repeated_steps() > 0, "the pairs recur");
    assert_eq!(differing.repeated_steps_with_the_same_tail(), 0);

    // And the key is the reducer's leading monomial rather than its position, so moving the
    // same reducer down the divisor list keeps the repeat reusable.
    let mut counts = NormalFormCounts::default();
    let mut moved = CrossCallRepeats::default();
    for divisors in [
        vec![parse("x^7"), parse("x^2 - x - 1")],
        vec![parse("x^2 - x - 1"), parse("x^7")],
    ] {
        parse("x^4").normal_form_counted_into(&divisors, order, &mut counts, &mut moved);
    }
    assert!(moved.repeated_steps() > 0);
    assert_eq!(
        moved.repeated_steps_with_the_same_tail(),
        moved.repeated_steps(),
        "the same divisor at a different index is the same reusable work"
    );
}

/// The counted entry point that keeps no tracker agrees with the one that does, on both the
/// remainder and the operation counts — the tracker observes the reduction and cannot change
/// it.
#[test]
fn test_tracking_repeats_changes_neither_the_answer_nor_the_counts() {
    let order = MonomialOrder::Lexicographic;
    let divisors = [parse("x^3 - x - 1"), parse("x^2 - 1")];
    let dividend = parse("x^11 + x^7 + 1");

    let (plain, plain_counts) = dividend.normal_form_counted(&divisors, order);

    let mut counts = NormalFormCounts::default();
    let mut repeats = CrossCallRepeats::default();
    let tracked = dividend.normal_form_counted_into(&divisors, order, &mut counts, &mut repeats);

    assert_eq!(tracked, plain);
    assert_eq!(counts, plain_counts);
    assert_eq!(repeats.steps(), counts.reduction_steps);
}
