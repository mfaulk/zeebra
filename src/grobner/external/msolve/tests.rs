use super::{
    computational_datum, draws_are_park_miller, eliminant_answer, failure_from_log,
    host_rand_is_park_miller, input_file, leading_monomial, parse_basis, parse_boolean_basis,
    parse_lex_basis, parse_list, parse_parametrization, parse_stages, render_eliminant,
    ring_input_file, unknown_identifier, unverified_configuration, MsolveSolver, Parametrization,
    MAX_CHARACTERISTIC, MAX_CHARACTERISTIC_ELIMINANT, MAX_CHARACTERISTIC_LEX, MAX_STAGES,
    MIN_CHARACTERISTIC_ELIMINANT,
};
use crate::{
    fields::PrimeFieldElement64,
    grobner::{
        benchmark_systems::{cyclic, katsura},
        differential::monomial_to_string,
        external::{
            corpus, ExternalSolver, FieldSpec, Instance, Invariants, Limits, Measurement,
            RunFailure, RunReport, RunStatus, Support, Task, Unsupported, REFERENCE_CHARACTERISTIC,
        },
        f4, f4_with_options, F4Limits, F4Options,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};
use std::time::Duration;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
/// The corpus's reference field, `2^31 - 1`. Also the ceiling of msolve's `-x` less one, and
/// **above** the eliminant ceiling, which is why the eliminant rungs use `P30`.
const P31: u64 = REFERENCE_CHARACTERISTIC;
/// The corpus's reference field type, for recomputing a rung's basis in Zeebra.
type Reference = PrimeFieldElement64<REFERENCE_CHARACTERISTIC>;
/// The prime the recorded parametrization fixtures were taken over, `2^30 + 3`. Below
/// [`MAX_CHARACTERISTIC_ELIMINANT`], which `P31` is not.
///
/// Taken from the corpus rather than written again: the corpus generates over the prime it
/// declares, so a rung at a prime the corpus has no compiled field for is `None` — and a
/// literal here would make that a panic in these tests instead of a build error.
const P30: u64 = corpus::ALTERNATE_CHARACTERISTIC;

// ---------------------------------------------------------------------------------------
// Fixtures. Every one is **verbatim output of msolve** on this machine from an input file this
// adapter's own `input_file` generated: 0.11.0 on 2026-11-06 unless it says 0.12.0, which is
// 2026-12-23 (#2256). The 0.11.0 basis and parametrization fixtures are byte-identical under
// 0.12.0. Recorded rather than re-run so that the parse, the normalization and the agreement
// with Zeebra are all tested in CI with no msolve installed.
// ---------------------------------------------------------------------------------------

/// `msolve -g 2` on **the corpus's `katsura-4`** at [`REFERENCE_CHARACTERISTIC`], the exact
/// instance #263's sweep will run — digest `825a3aa54e15…`, matching `corpus::ladder`'s frozen
/// value. Captured from `input_file(corpus::instance("katsura-4", ..))`.
const KATSURA_4_BASIS: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 2147483647
#variable order:       x1, x2, x3, x4
#monomial order:       graded reverse lexicographical
#length of basis:      7 elements sorted by increasing leading monomials
#---
[1*x1^1+2*x2^1+2*x3^1+2*x4^1+2147483646,
1*x3^2+2*x2^1*x4^1+920350139*x3^1*x4^1+306783382*x4^2+306783378*x2^1+1227133512*x3^1+613566755*x4^1,
1*x2^1*x3^1+2147483645*x2^1*x4^1+613566753*x3^1*x4^1+920350131*x4^2+1994091958*x2^1+1533916891*x3^1+1840700270*x4^1,
1*x2^2+2*x2^1*x4^1+1840700270*x3^1*x4^1+613566758*x4^2+613566756*x2^1+306783378*x3^1+1227133512*x4^1,
1*x3^1*x4^2+1908874354*x4^3+119304647*x2^1*x4^1+2120971503*x3^1*x4^1+318145725*x4^2+1391887549*x2^1+888156817*x3^1+636291451*x4^1,
1*x2^1*x4^2+715827882*x4^3+238609294*x2^1*x4^1+1391887549*x3^1*x4^1+1908874353*x4^2+1133394147*x2^1+1511192196*x3^1,
1*x4^4+1349709138*x4^3+1819697142*x2^1*x4^1+1238170675*x3^1*x4^1+1345692147*x4^2+440061417*x2^1+755127449*x3^1+912660465*x4^1]:
";

/// `msolve -g 2` on **the corpus's `cyclic-4`** at [`REFERENCE_CHARACTERISTIC`], digest
/// `e1d8d59448b3…`.
///
/// cyclic-4 is **positive-dimensional** (`benchmark_systems.rs:10-15`), which does not stop it
/// having a perfectly good grevlex basis — it stops it having an eliminant, which is a
/// separate fixture below.
const CYCLIC_4_BASIS: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 2147483647
#variable order:       x1, x2, x3, x4
#monomial order:       graded reverse lexicographical
#length of basis:      7 elements sorted by increasing leading monomials
#---
[1*x1^1+1*x2^1+1*x3^1+1*x4^1,
1*x2^2+2*x2^1*x4^1+1*x4^2,
1*x2^1*x3^2+1*x3^2*x4^1+2147483646*x2^1*x4^2+2147483646*x4^3,
1*x2^1*x3^1*x4^2+1*x3^2*x4^2+2147483646*x2^1*x4^3+1*x3^1*x4^3+2147483646*x4^4+2147483646,
1*x2^1*x4^4+1*x4^5+2147483646*x2^1+2147483646*x4^1,
1*x3^3*x4^2+1*x3^2*x4^3+2147483646*x3^1+2147483646*x4^1,
1*x3^2*x4^4+1*x2^1*x3^1+2147483646*x2^1*x4^1+1*x3^1*x4^1+2147483645*x4^2]:
";

/// `msolve -g 1` on `x^2*y+1, x*y^2+x+1` over `GF(1073741827)` with **`x,y`** on line 1.
///
/// Half of the variable-order witness: the same two generators under the other order give a
/// basis of a different *cardinality*, so no amount of coefficient normalization could
/// reconcile them.
const ASYMMETRIC_X_FIRST: &str = "\
#Leading ideal data
#---
#field characteristic: 1073741827
#variable order:       x, y
#monomial order:       graded reverse lexicographical
#length of basis:      3 elements sorted by increasing leading monomials
#---
[x^1*y^1,
x^2,
y^3]:
";

/// The same two generators with **`y,x`** on line 1. Two leading monomials, not three.
const ASYMMETRIC_Y_FIRST: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 1073741827
#variable order:       y, x
#monomial order:       graded reverse lexicographical
#length of basis:      2 elements sorted by increasing leading monomials
#---
[1*x^2+1073741826*y^1+1*x^1,
1*y^2+1073741826*y^1*x^1+1]:
";

/// The default mode on `x^2-2, y-x-1` over `GF(1073741827)`: generic, so the variable list is
/// untouched and the linear form is the last variable alone.
const GENERIC_PARAMETRIZATION: &str = "\
[0, [1073741827,
2,
2,
['x', 'y'],
[0, 1],
[1,
[[2,
[1073741826, 1073741825, 1]],
[0,
[1]],
[
[[1,
[1, 1073741826]]]
]]]]]:
";

/// The default mode on the smoke system over `GF(1073741827)`.
///
/// **The silent failure.** Exit 0, a well-formed parametrization, and a fourth variable `A`
/// that was never in the input — msolve's genericity recovery substituting a problem it could
/// solve. Truncated after the eliminant, which is all the parser reads.
const ADDED_VARIABLE_PARAMETRIZATION: &str = "\
[0, [1073741827,
4,
12,
['x', 'y', 'z', 'A'],
[1,2,3,1],
[1,
[[12,
[3083428, 62208, 1072369795, 17280, 321120, 432, 1073707323, 0, 2160, 0, 1073741755, 0, 1]],
[0,
[1]],
[
[[11,
[311843434, 18732829, 277220721, 227251407, 410133853, 509849746, 1013921499, 597713747, 848965636, 1013763370, 376241973, 501401011]]]
]]]]]:
";

/// 0.12.0's default mode on `x^2-2, y-x-1` over `GF(101)`: below `2^15` the envelope carries the
/// reduced lex basis and not a parametrization.
const SMALL_PRIME_LEX_BASIS: &str =
    "[0, [101, \n2, \n2, \n['x', 'y'],\n[0,1],\n[1*y^2+99*y^1+100,\n1*x^1+100*y^1+1]]]:\n";

/// 0.12.0's default mode on `x^2-1, y^2-1` over `GF(101)`: not in shape position, and still the
/// input's own two variables, where the same system at `2^30 + 3` comes back with an added `A`.
const SMALL_PRIME_LEX_BASIS_NOT_IN_SHAPE_POSITION: &str =
    "[0, [101, \n2, \n4, \n['x', 'y'],\n[0,1],\n[1*y^2+100,\n1*x^2+100]]]:\n";

/// 0.12.0's `-x 2` on [`pair`] over `GF(2^31 - 1)`.
const PAIR_LEX_BASIS: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 2147483647
#variable order:       x1, x2
#monomial order:       lexicographical
#length of basis:      2 elements sorted by increasing leading monomials
#---
[1*x2^2+2147483646,
1*x1^2+1*x2^1]:
";

/// The `-v 1` log of that run, trimmed to the blocks the adapter reads and with the grevlex
/// basis size changed from 2 to 3, so a test can tell which of the two sizes was compared.
const PAIR_LEX_LOG: &str = "
---------------- TIMINGS ----------------
overall(elapsed)        0.00 sec
overall(cpu)            0.00 sec
select                  0.00 sec   0.0%
symbolic prep.          0.00 sec   3.6%
update                  0.00 sec   0.0%
convert                 0.00 sec  11.6%
linear algebra          0.00 sec   9.8%
reduce gb               0.00 sec   0.0%
-----------------------------------------

---------- COMPUTATIONAL DATA -----------
size of basis                     3
#terms in basis                   4
-----------------------------------------


---------------- TIMINGS ----------------
overall(elapsed)        0.00 sec
overall(cpu)            0.00 sec
normal forms(elapsed)   0.00 sec
-----------------------------------------

---------- COMPUTATIONAL DATA -----------
degree of ideal                   4
#dense rows                       4
#normal forms                     1
deg. elim. pol.                   2
size of basis                     2
#terms in basis                   4
-----------------------------------------


------------------------------------------------------------------------------------
msolve computation time       1.25 sec (elapsed) /  1.20 sec (cpu)
msolve output time            0.50 sec (elapsed) /  0.45 sec (cpu)
msolve overall time           1.75 sec (elapsed) /  1.65 sec (cpu)
------------------------------------------------------------------------------------
";

/// The default mode on `cyclic::<4>` over `GF(1073741827)`: `-1` in the third field.
const POSITIVE_DIMENSIONAL: &str = "[1, 4, -1, []]:\n";

/// The default mode on `x-1, x-2, y-1`: the variety is empty.
const NO_SOLUTION: &str = "[-1]:\n";

/// The verbose log of `msolve -f katsura-4.ms -g 2 -v 1`, trimmed to the two blocks the
/// adapter reads. The figures really are `0.00`: msolve's resolution is 10 ms and katsura-4
/// takes under a millisecond, which is itself worth pinning.
const KATSURA_4_LOG: &str = "
---------------- TIMINGS ----------------
overall(elapsed)        0.00 sec
overall(cpu)            0.00 sec
select                  0.00 sec   4.9%
symbolic prep.          0.00 sec   5.9%
update                  0.00 sec  35.4%
convert                 0.00 sec  13.0%
linear algebra          0.00 sec   8.0%
reduce gb               0.00 sec   0.0%
-----------------------------------------

---------- COMPUTATIONAL DATA -----------
size of basis                     7
#terms in basis                  49
-----------------------------------------
";

/// msolve's three `TIMINGS` writers in the order a parametrization run emits them, with the
/// seconds scaled above the 10 ms resolution so the values can be asserted. The labels and the
/// layout are byte-for-byte msolve's.
const THREE_BLOCK_LOG: &str = "
---------------- TIMINGS ----------------
overall(elapsed)        1.50 sec
overall(cpu)            1.50 sec
select                  0.10 sec   3.8%
symbolic prep.          0.20 sec   4.1%
update                  0.30 sec  25.0%
convert                 0.40 sec  25.4%
linear algebra          0.50 sec   6.8%
reduce gb               0.00 sec   0.0%
-----------------------------------------

---------- COMPUTATIONAL DATA -----------
size of basis                    22
-----------------------------------------


---------------- TIMINGS ----------------
overall(elapsed)        2.25 sec
overall(cpu)            2.25 sec
-----------------------------------------

---------- COMPUTATIONAL DATA -----------
degree of ideal                  32
deg. elim. pol.                  32
-----------------------------------------


---------------- TIMINGS ----------------
rational param(elapsed)         0.75 sec
rational param(cpu)             0.75 sec
-----------------------------------------
";

// ---------------------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------------------

fn instance(name: &str, characteristic: u64, variables: &[&str], system: &[&str]) -> Instance {
    Instance::new(
        name,
        "test",
        FieldSpec::prime(characteristic),
        variables.iter().map(|v| v.to_string()).collect(),
        system.iter().map(|s| s.to_string()).collect(),
        GREVLEX,
    )
}

fn pair(characteristic: u64) -> Instance {
    instance(
        "pair",
        characteristic,
        &["x1", "x2"],
        &["x1^2+x2", "x2^2-1"],
    )
}

/// Where one test's scratch files go, so that a test can also assert what is *not* written.
fn scratch_root(tag: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!(
        "zeebra-msolve-solver-{}-{}-{:?}",
        tag,
        std::process::id(),
        std::thread::current().id()
    ))
}

fn solver(binary: &str, tag: &str) -> MsolveSolver {
    MsolveSolver::new(binary, scratch_root(tag))
}

/// A corpus rung as the rendered [`Instance`] #263's sweep will hand msolve.
///
/// **Digest-identical** to the sweep's, including the `x1..xN` naming — which is the naming
/// with the `x1`/`x10` prefix hazard in it. Separate from [`corpus_pair`] so that a caller
/// wanting only the instance does not ask for an oracle it then discards: several rungs here
/// are built at [`P30`], where an oracle over [`Reference`] would be over the *wrong field*.
fn corpus_instance(name: &str, characteristic: u64) -> Instance {
    corpus::instance(name, characteristic, GREVLEX)
        .unwrap_or_else(|| panic!("{} is a corpus rung", name))
}

/// A corpus instance, and Zeebra's own invariants for it under grevlex.
///
/// Zeebra's side is computed here and now, so an agreement test is live Zeebra against
/// recorded msolve rather than two recordings.
///
/// Panics if the rung has no oracle. Every caller names its rung as a literal at [`P31`], so
/// that is a programming error rather than a gap; the ladder-wide test uses
/// [`has_compiled_pair`] and [`zeebra_oracle`] directly, because it needs to tell a rung with
/// no oracle from one whose oracle ran out of budget.
fn corpus_pair(name: &str, characteristic: u64) -> (Instance, Invariants) {
    let instance = corpus_instance(name, characteristic);
    let invariants = zeebra_oracle(&instance).unwrap_or_else(|| {
        panic!(
            "no oracle for {} at characteristic {}",
            name, characteristic
        )
    });
    (instance, invariants)
}

/// The variable counts Zeebra's side has a compiled instantiation for.
///
/// The whole coupling this list replaces: the dispatch used to be on **family name**, so each
/// of the twelve families #324 added needed an edit in two places before it had an oracle, and
/// had none until someone made it. Dispatching on width means a family added at a count
/// already here is covered with no edit at all. Only a genuinely new width needs a line — and
/// [`zeebra_oracle`] panics rather than silently reporting "no oracle" if this list and its
/// match ever disagree.
const COMPILED_WIDTHS: &[usize] = &[4, 5, 6, 7, 8, 9, 10, 11, 14];

/// Whether a rung can have an oracle at all, from its field and its width alone.
///
/// Cheap by design: it runs no F4, so the ladder-wide coverage assertion can cover all
/// twenty-six rungs without computing a fourteen-variable basis.
///
/// The field check is not a formality. Parsing a rung's text into [`Reference`] reduces its
/// coefficients modulo [`REFERENCE_CHARACTERISTIC`], so an oracle built for a rung over any
/// other prime would be an answer to a different problem — silently.
fn has_compiled_pair(instance: &Instance) -> bool {
    instance.field.characteristic == REFERENCE_CHARACTERISTIC
        && COMPILED_WIDTHS.contains(&instance.variables.len())
}

/// Zeebra's invariants for a rung, by **parsing the rung's own text**.
///
/// `None` for two different reasons, which [`has_compiled_pair`] separates: the rung has no
/// oracle (another field, or an uncompiled width), or Zeebra's own F4 crossed
/// [`ZEEBRA_ORACLE_BUDGET`]. Neither is a disagreement, and a caller must not report them as
/// one.
///
/// # Why parse rather than re-instantiate the family
///
/// Rebuilding from `katsura::<4, _>()` *assumes* that the rendered corpus text and the typed
/// generator agree. Parsing the text instead means **the bytes checked are the bytes every
/// engine is handed**: the corpus renders through `polynomial_to_string` and this reads back
/// through `parse`, so a round-trip failure in either direction surfaces as a disagreement
/// rather than as a silently different problem.
///
/// That matters most for msolve. The one hazard cross-engine agreement structurally *cannot*
/// catch is text misread identically by everything, because every engine was handed the same
/// bytes — and `iofiles.c:57-62` has no `else`, so a factor naming a variable not on line 1 is
/// **silently dropped**. The fourteen-variable rungs are where that is live.
fn zeebra_oracle(instance: &Instance) -> Option<Invariants> {
    if !has_compiled_pair(instance) {
        return None;
    }
    let leading = match instance.variables.len() {
        4 => zeebra_leading_parsed::<4>(instance),
        5 => zeebra_leading_parsed::<5>(instance),
        6 => zeebra_leading_parsed::<6>(instance),
        7 => zeebra_leading_parsed::<7>(instance),
        8 => zeebra_leading_parsed::<8>(instance),
        9 => zeebra_leading_parsed::<9>(instance),
        10 => zeebra_leading_parsed::<10>(instance),
        11 => zeebra_leading_parsed::<11>(instance),
        14 => zeebra_leading_parsed::<14>(instance),
        // `has_compiled_pair` admitted this width, so a missing arm is a bug in this file and
        // not a rung without an oracle. Reporting it as the latter is how a rung quietly loses
        // its oracle, which is the recurring defect this issue exists to remove.
        other => panic!("COMPILED_WIDTHS admits {} with no dispatch arm", other),
    }?;
    Some(Invariants::none().with_leading_monomials(leading))
}

/// How long Zeebra's own F4 is given per rung when it is acting as the oracle.
///
/// Not a measurement and not a claim about Zeebra's speed — it is the budget that keeps this
/// test runnable. The default `F4Options` limits are *resource* bounds with `max_wall_time`
/// unset, so a hard rung such as fourteen random quadratics in fourteen variables can grind
/// for a long time before crossing one. An oracle slower than the tool it checks makes the
/// test impractical to run, which is how a test stops being run and therefore stops being
/// true. It is also symmetric with the external side, which always gets a `Limits::wall`.
///
/// The same budget and the same reasoning as `tests/external_comparands.rs`.
///
/// **It is not a reliable bound, which is why [`DEFAULT_ORACLE_WIDTH_CEILING`] exists too.**
/// The check is cooperative and happens once per batch (`src/grobner/f4/mod.rs:416`), so a
/// single long matrix reduction overruns it: measured here, `mq-random-10` ran past **ten
/// minutes** under this 120-second budget. The budget still earns its place for rungs where a
/// batch boundary arrives in time; it just cannot be the only guard.
const ZEEBRA_ORACLE_BUDGET: Duration = Duration::from_secs(120);

/// The widest rung the live ladder test builds an oracle for unless asked otherwise.
///
/// **A test-runtime bound, not a capability claim.** [`zeebra_oracle`] handles every width in
/// [`COMPILED_WIDTHS`]; this only decides what one `cargo test` pays for by default, because
/// `test_a_real_msolve_agrees_with_zeebra_on_katsura_and_cyclic` is deliberately **not**
/// `#[ignore]`d — it runs whenever msolve is installed.
///
/// Measured on the provisioning machine: the rungs at or below seven variables built their
/// oracles in **1.4 seconds in total**, while `mq-random-10` alone did not finish in ten
/// minutes. A test that takes ten minutes stops being run, and a test that stops being run
/// stops being true.
///
/// **That figure is now ~29 s, and the ceiling was kept at 7 anyway.** #424 added `cyclic-7`,
/// which is also seven variables and about fifteen times `katsura-7`'s cost — width is a crude
/// proxy for work, and this is where that shows. The trade was taken deliberately: `cyclic-7`
/// is the top of the *reachable* cyclic family and the rung whose `D = 924` is the one
/// externally published count the crate can check, so an oracle for it is worth having on every
/// `cargo test`. Twenty-nine seconds is still two orders of magnitude inside the threshold the
/// paragraph above sets. Lowering the ceiling to 6 would buy the time back and cost both
/// `katsura-7`'s and `cyclic-7`'s coverage, which is the worse half of the trade.
///
/// `ZEEBRA_FULL_CORPUS_ORACLE=1` lifts it, for a machine that wants the eight- to
/// fourteen-variable rungs covered. Rungs left out are **printed**, never silently dropped.
const DEFAULT_ORACLE_WIDTH_CEILING: usize = 7;

/// [`DEFAULT_ORACLE_WIDTH_CEILING`], or no ceiling when `ZEEBRA_FULL_CORPUS_ORACLE` is set.
fn oracle_width_ceiling() -> usize {
    if std::env::var_os("ZEEBRA_FULL_CORPUS_ORACLE").is_some() {
        usize::MAX
    } else {
        DEFAULT_ORACLE_WIDTH_CEILING
    }
}

/// The leading monomials of Zeebra's grevlex basis of `instance`, parsed from its own text.
///
/// `None` when Zeebra's F4 crosses one of its `F4Options` limits, including
/// [`ZEEBRA_ORACLE_BUDGET`]. A parse failure is **not** folded into that: the corpus text is
/// Zeebra's own rendering, so failing to read it back is a defect rather than a budget, and it
/// panics with the offending generator.
fn zeebra_leading_parsed<const N: usize>(instance: &Instance) -> Option<Vec<String>> {
    let names: Vec<&str> = instance.variable_refs();
    let fixed: [&str; N] = names.clone().try_into().ok()?;
    let system: Vec<MultivariatePolynomial<N, Reference>> = instance
        .system
        .iter()
        .map(|generator| {
            MultivariatePolynomial::parse(generator, fixed).unwrap_or_else(|e| {
                panic!(
                    "Zeebra cannot parse its own corpus text {:?}: {}",
                    generator, e
                )
            })
        })
        .collect();
    let options = F4Options {
        limits: F4Limits {
            max_wall_time: Some(ZEEBRA_ORACLE_BUDGET),
            ..F4Limits::default()
        },
        ..F4Options::default()
    };
    let (basis, _statistics) = f4_with_options(&system, GREVLEX, &options).ok()?;
    Some(
        basis
            .iter()
            .map(|p| monomial_to_string(&p.leading_monomial(GREVLEX), &names))
            .collect(),
    )
}

/// Fixed wide-field rungs are outside this reference-field oracle's compiled pairs.
const WITHOUT_A_COMPILED_PAIR: &[&str] = &[
    "mq-planted-wide-6",
    "mq-planted-wide-10",
    "mq-planted-wide-14",
];

/// Every rung at the reference field has an oracle; only the other-field ones do not.
///
/// The property #345 is about. The dispatch is on **variable count**, so a family added at a
/// width already present — 4, 5, 6, 7, 10 or 14 — is covered with no edit here, and
/// [`WITHOUT_A_COMPILED_PAIR`] shrinks to the rungs that are genuinely out of reach. The
/// previous dispatch was on family name, so each of the twelve families #324 added arrived
/// with no oracle until someone wrote a match arm.
///
/// Deliberately checks the *decision* and not the oracle: `has_compiled_pair` reads the
/// instance's characteristic and width, so this checks the whole ladder without running
/// Zeebra's F4 on a fourteen-variable system.
#[test]
fn test_every_reference_field_rung_has_a_compiled_oracle() {
    let mut without: Vec<&str> = Vec::new();
    for entry in corpus::ladder() {
        let instance = corpus_instance(entry.name, P31);
        if !has_compiled_pair(&instance) {
            without.push(entry.name);
            continue;
        }
        assert_eq!(
            instance.field.characteristic, P31,
            "{}: an oracle at another field would parse into the wrong one",
            entry.name
        );
        assert!(
            COMPILED_WIDTHS.contains(&instance.variables.len()),
            "{}: {} variables",
            entry.name,
            instance.variables.len()
        );
    }
    without.sort_unstable();
    let mut expected = WITHOUT_A_COMPILED_PAIR.to_vec();
    expected.sort_unstable();
    assert_eq!(
        without, expected,
        "a corpus rung gained or lost a compiled Zeebra side; see #333"
    );
}

/// Parsing the rung's own text gives the same basis as instantiating the family in Rust.
///
/// The guard on replacing the route. Rebuilding from `katsura::<4, _>()` *assumes* that the
/// rendered corpus text and the typed generator agree; parsing the text instead makes a
/// round-trip failure in either direction show up, because the bytes parsed are the bytes
/// every engine is handed. This asserts the two routes coincide where both exist, so the
/// change is a strengthening rather than a substitution.
#[test]
fn test_the_parsed_oracle_agrees_with_the_instantiated_one() {
    // Both sides go through `with_leading_monomials`, which sorts: the initial ideal is a
    // *set*, so comparing print order would be comparing something that carries no meaning.
    let instantiated = |leading: Vec<String>| Invariants::none().with_leading_monomials(leading);

    let katsura_4 = corpus_instance("katsura-4", P31);
    let refs: Vec<&str> = katsura_4.variable_refs();
    assert_eq!(
        zeebra_oracle(&katsura_4).expect("katsura-4 has an oracle"),
        instantiated(zeebra_leading(&katsura::<4, Reference>(), &refs)),
        "parsing katsura-4's text must give the basis katsura::<4> does"
    );

    let cyclic_4 = corpus_instance("cyclic-4", P31);
    let refs: Vec<&str> = cyclic_4.variable_refs();
    assert_eq!(
        zeebra_oracle(&cyclic_4).expect("cyclic-4 has an oracle"),
        instantiated(zeebra_leading(&cyclic::<4, Reference>(), &refs)),
        "parsing cyclic-4's text must give the basis cyclic::<4> does"
    );
}

/// The leading monomials of Zeebra's grevlex basis, rendered with `variables`.
fn zeebra_leading<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    variables: &[&str],
) -> Vec<String> {
    f4(system, GREVLEX)
        .expect("Zeebra computes a basis for a corpus rung")
        .iter()
        .map(|p| monomial_to_string(&p.leading_monomial(GREVLEX), variables))
        .collect()
}

/// The msolve binary, when one is installed where the M25 provisioning puts it.
///
/// Returns `None` otherwise, which is how the live tests skip: CI has no msolve and must not
/// need one, so nothing below may assert on its presence.
pub(in crate::grobner::external) fn installed_binary() -> Option<String> {
    let path = std::path::Path::new(env!("HOME"))
        .join(".local/opt/zeebra-ext/bin/msolve")
        .to_string_lossy()
        .into_owned();
    let found = std::path::Path::new(&path).is_file().then_some(path);
    if found.is_none() {
        // Three outcomes, not two. A test that returns early on an absent tool is
        // indistinguishable in the harness's output from one that ran and agreed, which is
        // how a panic on the mq/poseidon rungs reached `main` with CI green: CI has no
        // msolve, so the only machine that runs these for real is the one no automated
        // check covers (#333). The line below makes "not checked" say so, and
        // `ZEEBRA_REQUIRE_MSOLVE=1` turns absence into a failure for any environment that
        // does have the binary and wants to assert coverage rather than hope for it.
        // This is the same discipline `zb-claim.sh` applies to a board read and
        // `Outcome::instead_of_a_time` applies to a row that carries no wall time.
        eprintln!("msolve NOT CHECKED: no binary at $HOME/.local/opt/zeebra-ext/bin/msolve");
        assert!(
            std::env::var_os("ZEEBRA_REQUIRE_MSOLVE").is_none(),
            "ZEEBRA_REQUIRE_MSOLVE is set and msolve is absent: coverage was asserted, \
             not obtained"
        );
    }
    found
}

// ---------------------------------------------------------------------------------------
// Input conversion: the variable order
// ---------------------------------------------------------------------------------------

/// The input file is variables, characteristic, then one generator per line without a trailing
/// comma — msolve's three-part format.
#[test]
fn test_the_input_file_has_msolves_three_parts() {
    let text = input_file(&pair(P30));
    assert_eq!(text, "x1,x2\n1073741827\nx1^2+x2,\nx2^2-1\n");
    assert!(
        !text.trim_end().ends_with(','),
        "msolve rejects a trailing comma after the last generator"
    );
}

/// Line 1 is the instance's variable order verbatim, because for msolve that line *is* the
/// order.
#[test]
fn test_line_one_is_the_instances_variable_order_verbatim() {
    let forward = instance("f", P30, &["x", "y", "z"], &["x+y+z"]);
    let reversed = instance("r", P30, &["z", "y", "x"], &["x+y+z"]);
    assert_eq!(input_file(&forward).lines().next(), Some("x,y,z"));
    assert_eq!(input_file(&reversed).lines().next(), Some("z,y,x"));
    // And the two are different problems to the contract as well as to msolve.
    assert_ne!(forward.digest(), reversed.digest());
}

// ---------------------------------------------------------------------------------------
// Leading monomials
// ---------------------------------------------------------------------------------------

/// A leading monomial drops msolve's explicit coefficient and its `^1` exponents, matching
/// Zeebra's rendering.
#[test]
fn test_the_leading_monomial_is_normalized_to_zeebras_rendering() {
    assert_eq!(leading_monomial("1*x^1*y^1+1*x^1*z^1"), "x*y");
    assert_eq!(leading_monomial("920350139*u2^2+2*u1^1"), "u2^2");
    assert_eq!(leading_monomial("1*u1^1*u3^12+1*u3^1"), "u1*u3^12");
    // `-g 1` prints the same monomial with no coefficient at all.
    assert_eq!(leading_monomial("x^1*y^1"), "x*y");
    assert_eq!(leading_monomial("y^3"), "y^3");
}

/// A basis element that is a nonzero constant has leading monomial `1`, not the empty string.
#[test]
fn test_a_constant_element_has_leading_monomial_one() {
    assert_eq!(leading_monomial("1"), "1");
    assert_eq!(leading_monomial("1073741826"), "1");
}

// ---------------------------------------------------------------------------------------
// The variable-order hazard, which is the whole point
// ---------------------------------------------------------------------------------------

/// The same two generators give bases of **different cardinality** under a permuted variable
/// order, so a wrong order cannot be rescued by normalizing coefficients.
///
/// Both sides are recorded msolve output. This is the witness the adapter's order handling is
/// defended by: three leading monomials under `x > y`, two under `y > x`.
#[test]
fn test_an_asymmetric_system_has_a_different_basis_under_a_permuted_order() {
    let x_first = instance("asym", P30, &["x", "y"], &["x^2*y+1", "x*y^2+x+1"]);
    let y_first = instance("asym", P30, &["y", "x"], &["x^2*y+1", "x*y^2+x+1"]);

    let under_x = parse_basis(ASYMMETRIC_X_FIRST, &x_first, "").expect("x-first parses");
    let under_y = parse_basis(ASYMMETRIC_Y_FIRST, &y_first, "").expect("y-first parses");

    assert_eq!(
        under_x.invariants.leading_monomials,
        Some(vec![
            "x*y".to_string(),
            "x^2".to_string(),
            "y^3".to_string()
        ])
    );
    assert_eq!(
        under_y.invariants.leading_monomials,
        Some(vec!["x^2".to_string(), "y^2".to_string()])
    );
    assert_eq!(under_x.invariants.basis_cardinality, Some(3));
    assert_eq!(under_y.invariants.basis_cardinality, Some(2));

    // The invariants genuinely disagree, and on something both sides reported.
    let disagreements = under_x.invariants.agree(&under_y.invariants);
    assert!(under_x.invariants.overlap(&under_y.invariants) > 0);
    assert!(
        !disagreements.is_empty(),
        "a permuted variable order must be visible as a disagreement"
    );
}

/// A header reporting a variable order other than the instance's is rejected, never parsed.
///
/// The structural defence: even if the input file were written wrong, msolve's echo of the
/// order it used does not match, and the run becomes a failure rather than an incomparable
/// basis.
#[test]
fn test_a_basis_whose_header_reports_another_variable_order_is_rejected() {
    // The y-first output offered against an x-first instance.
    let x_first = instance("asym", P30, &["x", "y"], &["x^2*y+1", "x*y^2+x+1"]);
    match parse_basis(ASYMMETRIC_Y_FIRST, &x_first, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("variable order"), "got {:?}", detail);
            assert!(detail.contains("y, x"), "got {:?}", detail);
        }
        other => panic!("expected a rejected variable order, got {:?}", other),
    }
}

// ---------------------------------------------------------------------------------------
// Agreement with Zeebra, recorded
// ---------------------------------------------------------------------------------------

/// msolve's recorded katsura-4 basis agrees with Zeebra's freshly computed one.
///
/// The Katsura rung of the correctness check: Zeebra runs F4 here and now, msolve's answer is
/// the recorded fixture, and `agree` compares the leading monomials and the cardinality with a
/// non-zero overlap asserted so the agreement is not vacuous.
#[test]
fn test_the_recorded_katsura_4_basis_agrees_with_zeebras() {
    let (instance, ours) = corpus_pair("katsura-4", P31);
    let theirs = parse_basis(KATSURA_4_BASIS, &instance, KATSURA_4_LOG)
        .expect("the recorded katsura-4 basis parses")
        .invariants;

    assert_eq!(ours.basis_cardinality, Some(7));
    assert!(
        ours.overlap(&theirs) >= 2,
        "both sides must report the leading monomials and the cardinality"
    );
    assert_eq!(
        ours.agree(&theirs),
        vec![],
        "msolve and Zeebra must agree on katsura-4"
    );
}

/// msolve's recorded cyclic-4 basis agrees with Zeebra's freshly computed one.
///
/// The Cyclic rung. cyclic-4 is positive-dimensional, which is a fact about its *eliminant*
/// and not about its grevlex basis — both engines produce the same seven leading monomials.
#[test]
fn test_the_recorded_cyclic_4_basis_agrees_with_zeebras() {
    let (instance, ours) = corpus_pair("cyclic-4", P31);
    let theirs = parse_basis(CYCLIC_4_BASIS, &instance, "")
        .expect("the recorded cyclic-4 basis parses")
        .invariants;

    assert_eq!(ours.basis_cardinality, Some(7));
    assert!(ours.overlap(&theirs) >= 2);
    assert_eq!(
        ours.agree(&theirs),
        vec![],
        "msolve and Zeebra must agree on cyclic-4"
    );
}

/// msolve's katsura convention is Zeebra's: `katN` is **N variables**, not `n + 1`.
///
/// Pinned because external tools differ on it and `katsura::<N, F>()` is N = n + 1 variables
/// (`benchmark_systems.rs:54-66`). msolve's shipped `input_files/kat6-31.ms` declares
/// `x1..x6` — six variables — and its first equation is the linear one, matching
/// `katsura::<6, F>()` term for term under `x_{j+1} = u_j`. So the two agree on the variable
/// count for a given label and a row named `katsura-6` means the same system to both.
#[test]
fn test_the_katsura_convention_is_the_variable_count() {
    assert_eq!(
        katsura::<4, Reference>().len(),
        4,
        "katsura::<4> is four equations"
    );
    let instance = corpus_instance("katsura-4", P31);
    assert_eq!(instance.variables.len(), 4);
    // And msolve's echo of that input agrees it read four variables, under the corpus's own
    // `x1..xN` naming.
    assert_eq!(
        super::header(KATSURA_4_BASIS, "variable order"),
        Some("x1, x2, x3, x4".to_string())
    );
}

// ---------------------------------------------------------------------------------------
// Header and list defences
// ---------------------------------------------------------------------------------------

/// A header characteristic that disagrees with the input file is self-inconsistent.
#[test]
fn test_a_header_characteristic_that_disagrees_is_self_inconsistent() {
    let wrong = instance("katsura-4", P30, &["x1", "x2", "x3", "x4"], &["x1"]);
    match parse_basis(KATSURA_4_BASIS, &wrong, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("characteristic"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

/// A monomial-order header that is not plain grevlex is rejected.
///
/// `-e` makes msolve print an elimination-order line instead (`iofiles.c:212-218`), and a
/// two-block order is not the order the instance declared.
#[test]
fn test_an_elimination_order_header_is_rejected() {
    let elimination = KATSURA_4_BASIS.replace(
        "#monomial order:       graded reverse lexicographical",
        "#monomial order:       eliminating first variable, blocks: graded reverse lexicographical",
    );
    let instance = corpus_instance("katsura-4", P31);
    match parse_basis(&elimination, &instance, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("monomial order"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

/// A declared basis length that disagrees with the list is self-inconsistent.
#[test]
fn test_a_declared_length_that_disagrees_with_the_list_is_rejected() {
    let lying = KATSURA_4_BASIS.replace("7 elements", "9 elements");
    let instance = corpus_instance("katsura-4", P31);
    match parse_basis(&lying, &instance, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("declares 9"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

/// A verbose `size of basis` that disagrees with the output file is self-inconsistent.
///
/// msolve's two independent routes to the same number: the printer walks the basis, while
/// `size of basis` comes from `get_final_statistics`. A disagreement is the tool contradicting
/// itself and nothing may be concluded from the run.
#[test]
fn test_a_verbose_basis_size_that_disagrees_is_self_inconsistent() {
    let lying = KATSURA_4_LOG.replace("size of basis                     7", "size of basis 9");
    let instance = corpus_instance("katsura-4", P31);
    match parse_basis(KATSURA_4_BASIS, &instance, &lying) {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("verbose log"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

/// A basis list without its closing `]:` is a truncated write, not a short basis.
#[test]
fn test_a_truncated_basis_list_is_a_missing_marker() {
    // Drop the final element, and with it the closing `]:` — exactly what a process killed
    // mid-write leaves behind.
    let truncated = KATSURA_4_BASIS
        .rsplit_once(",\n")
        .map(|(head, _)| head.to_string())
        .expect("the fixture has more than one element");
    assert!(!truncated.contains("]:"));
    assert!(matches!(
        parse_list(&truncated),
        Err(RunFailure::MissingMarker { .. })
    ));
}

/// The singular `1 element` header parses, because msolve writes it without the trailing
/// clause (`iofiles.c:216-220`).
#[test]
fn test_a_one_element_basis_header_parses() {
    let single = "\
#Reduced Groebner basis data
#---
#field characteristic: 1073741827
#variable order:       x1, x2
#monomial order:       graded reverse lexicographical
#length of basis:      1 element
#---
[1]:
";
    let answer = parse_basis(single, &pair(P30), "").expect("a one-element basis parses");
    assert_eq!(answer.invariants.basis_cardinality, Some(1));
    assert_eq!(
        answer.invariants.leading_monomials,
        Some(vec!["1".to_string()])
    );
}

// ---------------------------------------------------------------------------------------
// The parametrization, and the silent failure
// ---------------------------------------------------------------------------------------

/// `[-1]:` is recognised as an empty variety rather than parsed as a basis.
#[test]
fn test_the_no_solution_output_is_recognised() {
    assert_eq!(
        parse_parametrization(NO_SOLUTION),
        Ok(Parametrization::NoSolution)
    );
}

/// `[1, nvars, -1, []]:` is recognised as positive-dimensional.
#[test]
fn test_the_positive_dimensional_output_is_recognised() {
    assert_eq!(
        parse_parametrization(POSITIVE_DIMENSIONAL),
        Ok(Parametrization::PositiveDimensional)
    );
}

/// cyclic-4's eliminant request fails with the reason, because the ideal is not
/// zero-dimensional — recorded rather than assumed from Zeebra's classification.
#[test]
fn test_cyclic_4_has_no_eliminant_and_says_why() {
    let instance = corpus_instance("cyclic-4", P30);
    // The corpus agrees it is not zero-dimensional, which is why the rung is there.
    assert!(corpus::ladder()
        .iter()
        .any(|e| e.name == "cyclic-4" && !e.zero_dimensional));
    let parsed = parse_parametrization(POSITIVE_DIMENSIONAL).expect("parses");
    match eliminant_answer(parsed, &instance, "") {
        Err(RunFailure::Reported { message }) => {
            assert!(
                message.contains("not zero-dimensional"),
                "got {:?}",
                message
            )
        }
        other => panic!("expected a reported failure, got {:?}", other),
    }
}

/// A generic parametrization yields the quotient dimension, the eliminant degree and the
/// eliminant itself.
#[test]
fn test_a_generic_parametrization_yields_the_eliminant() {
    let instance = instance("gen", P30, &["x", "y"], &["x^2-2", "y-x-1"]);
    let parsed = parse_parametrization(GENERIC_PARAMETRIZATION).expect("parses");
    let answer = eliminant_answer(
        parsed,
        &instance,
        THREE_BLOCK_LOG.replace("32", "2").as_str(),
    )
    .expect("a generic parametrization is an answer");
    assert_eq!(answer.invariants.quotient_dimension, Some(2));
    assert_eq!(answer.invariants.eliminant_degree, Some(2));
    // Coefficients ascending in msolve, descending here: y^2 - 2y - 1 over GF(1073741827).
    assert_eq!(
        answer.eliminant.as_deref(),
        Some("y^2+1073741825*y+1073741826")
    );
}

/// **The silent failure mode.** An added variable is a failure, never a `Complete` answer.
///
/// msolve exits 0 and writes a well-formed parametrization of an ideal it augmented with a
/// random linear form in a new variable `A`. The only signal is the output's variable list,
/// and this asserts the adapter reads it.
#[test]
fn test_an_added_variable_is_a_failure_and_never_an_answer() {
    let smoke = instance(
        "smoke",
        P30,
        &["x", "y", "z"],
        &["x^2+y^2+z^2-1", "x*y+y*z+z*x-1", "x*y*z-1"],
    );
    let parsed = parse_parametrization(ADDED_VARIABLE_PARAMETRIZATION).expect("parses");
    // The parse itself succeeds — the output really is well-formed, which is the hazard.
    match &parsed {
        Parametrization::Zero { variables, .. } => {
            assert_eq!(variables, &["x", "y", "z", "A"])
        }
        other => panic!("expected a parametrization, got {:?}", other),
    }
    match eliminant_answer(parsed, &smoke, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("added the variable"), "got {:?}", detail);
            assert!(detail.contains('A'), "got {:?}", detail);
            assert!(detail.contains("-c 0"), "got {:?}", detail);
        }
        other => panic!("an added variable must not be an answer, got {:?}", other),
    }
}

/// A permutation alone — msolve's first genericity remedy — is also a failure.
#[test]
fn test_a_permuted_parametrization_is_a_failure() {
    let smoke = instance("gen", P30, &["x", "y"], &["x^2-2", "y-x-1"]);
    let permuted = GENERIC_PARAMETRIZATION.replace("['x', 'y']", "['y', 'x']");
    let parsed = parse_parametrization(&permuted).expect("parses");
    match eliminant_answer(parsed, &smoke, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("permuted"), "got {:?}", detail)
        }
        other => panic!("expected a permutation failure, got {:?}", other),
    }
}

/// A linear form that is not the last variable alone is rejected: the eliminant would be the
/// minimal polynomial of a combination, not of the requested variable.
#[test]
fn test_a_non_identity_linear_form_is_rejected() {
    let instance = instance("gen", P30, &["x", "y"], &["x^2-2", "y-x-1"]);
    let combined = GENERIC_PARAMETRIZATION.replace("[0, 1],", "[3, 1],");
    let parsed = parse_parametrization(&combined).expect("parses");
    match eliminant_answer(parsed, &instance, "") {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("linear form"), "got {:?}", detail)
        }
        other => panic!("expected a linear-form failure, got {:?}", other),
    }
}

/// A declared eliminant degree that disagrees with the coefficient count is
/// self-inconsistent.
#[test]
fn test_an_eliminant_degree_that_disagrees_with_its_coefficients_is_rejected() {
    let instance = instance("gen", P30, &["x", "y"], &["x^2-2", "y-x-1"]);
    let lying = GENERIC_PARAMETRIZATION.replace("[[2,", "[[5,");
    let parsed = parse_parametrization(&lying).expect("parses");
    assert!(matches!(
        eliminant_answer(parsed, &instance, ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
}

/// A verbose `degree of ideal` that disagrees with the output file is self-inconsistent.
#[test]
fn test_a_verbose_quotient_dimension_that_disagrees_is_rejected() {
    let instance = instance("gen", P30, &["x", "y"], &["x^2-2", "y-x-1"]);
    let parsed = parse_parametrization(GENERIC_PARAMETRIZATION).expect("parses");
    // The log says 32, the output file says 2.
    match eliminant_answer(parsed, &instance, THREE_BLOCK_LOG) {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("degree of ideal"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

/// An empty output file is a missing marker, not an empty answer.
#[test]
fn test_an_empty_parametrization_file_is_a_missing_marker() {
    assert!(matches!(
        parse_parametrization(""),
        Err(RunFailure::MissingMarker { .. })
    ));
    assert!(matches!(
        parse_parametrization("[0, [1073741827,\n2,\n"),
        Err(RunFailure::MissingMarker { .. })
    ));
}

/// The eliminant renders descending in the last variable, matching Zeebra's printer.
#[test]
fn test_the_eliminant_renders_descending_with_unit_coefficients_implicit() {
    let coefficients = ["5".to_string(), "0".to_string(), "1".to_string()];
    assert_eq!(render_eliminant(&coefficients, "y"), "y^2+5");
    let linear = ["7".to_string(), "1".to_string()];
    assert_eq!(render_eliminant(&linear, "z"), "z+7");
    assert_eq!(render_eliminant(&[], "y"), "0");
}

// ---------------------------------------------------------------------------------------
// Stage timings
// ---------------------------------------------------------------------------------------

/// The F4 stage labels are msolve's own, verbatim, and not renamed to Zeebra's spelling.
///
/// The correspondence between msolve's stage names and Zeebra's is the finding; a translation
/// layer here would hide it.
#[test]
fn test_the_f4_stage_labels_are_msolves_own() {
    let stages = parse_stages(KATSURA_4_LOG);
    let names: Vec<&str> = stages.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(
        names,
        vec![
            "f4/overall(elapsed)",
            "f4/overall(cpu)",
            "f4/select",
            "f4/symbolic prep.",
            "f4/update",
            "f4/convert",
            "f4/linear algebra",
            "f4/reduce gb",
        ]
    );
    // katsura-4 finishes inside msolve's 10 ms resolution, so every figure really is zero.
    assert!(stages.iter().all(|(_, elapsed)| elapsed.is_zero()));
}

/// msolve's three `TIMINGS` writers are told apart, so F4's `overall(elapsed)` and
/// sparse-FGLM's are not conflated.
#[test]
fn test_the_three_timings_blocks_are_distinguished() {
    let stages = parse_stages(THREE_BLOCK_LOG);
    let find = |name: &str| {
        stages
            .iter()
            .find(|(stage, _)| stage == name)
            .map(|(_, elapsed)| *elapsed)
    };
    assert_eq!(
        find("f4/overall(elapsed)"),
        Some(Duration::from_millis(1500))
    );
    assert_eq!(
        find("sparse-fglm/overall(elapsed)"),
        Some(Duration::from_millis(2250))
    );
    assert_eq!(
        find("rational-param/rational param(elapsed)"),
        Some(Duration::from_millis(750))
    );
    assert_eq!(find("f4/linear algebra"), Some(Duration::from_millis(500)));
    assert_eq!(find("f4/convert"), Some(Duration::from_millis(400)));
}

/// A repeated stage is suffixed rather than dropped, because a genericity retry is real work.
#[test]
fn test_a_repeated_stage_is_suffixed_and_not_dropped() {
    let twice = format!("{}{}", THREE_BLOCK_LOG, THREE_BLOCK_LOG);
    let stages = parse_stages(&twice);
    assert!(stages.iter().any(|(name, _)| name == "f4/select"));
    assert!(stages.iter().any(|(name, _)| name == "f4/select#2"));
}

/// The stage list is capped, so a runaway retry loop cannot produce an unusable report.
#[test]
fn test_the_stage_list_is_capped() {
    let runaway = THREE_BLOCK_LOG.repeat(40);
    assert_eq!(parse_stages(&runaway).len(), MAX_STAGES);
}

/// A `COMPUTATIONAL DATA` integer is read from the column msolve pads it into.
#[test]
fn test_a_computational_datum_is_read_from_its_padded_column() {
    assert_eq!(computational_datum(KATSURA_4_LOG, "size of basis"), Some(7));
    assert_eq!(
        computational_datum(THREE_BLOCK_LOG, "deg. elim. pol."),
        Some(32)
    );
    assert_eq!(computational_datum(KATSURA_4_LOG, "no such label"), None);
}

// ---------------------------------------------------------------------------------------
// 0.12.0: the lex basis, the small-prime default mode, the run totals
// ---------------------------------------------------------------------------------------

/// Below `2^15` the default mode's lex basis yields the eliminant as its first element.
#[test]
fn test_a_small_prime_lex_basis_yields_the_eliminant() {
    let instance = instance("gen", 101, &["x", "y"], &["x^2-2", "y-x-1"]);
    let parsed = parse_parametrization(SMALL_PRIME_LEX_BASIS).expect("parses");
    assert!(matches!(parsed, Parametrization::LexBasis { .. }));
    let answer = eliminant_answer(parsed, &instance, "").expect("a lex basis is an answer");
    assert_eq!(answer.invariants.quotient_dimension, Some(2));
    assert_eq!(answer.invariants.eliminant_degree, Some(2));
    assert_eq!(answer.eliminant.as_deref(), Some("y^2+99*y+100"));
}

/// Out of shape position the small-prime eliminant is still the first element, of lower degree
/// than the quotient dimension, with no variable added.
#[test]
fn test_a_small_prime_lex_basis_out_of_shape_position_yields_the_eliminant() {
    let instance = instance("square", 101, &["x", "y"], &["x^2-1", "y^2-1"]);
    let parsed =
        parse_parametrization(SMALL_PRIME_LEX_BASIS_NOT_IN_SHAPE_POSITION).expect("parses");
    let answer = eliminant_answer(parsed, &instance, "").expect("a lex basis is an answer");
    assert_eq!(answer.invariants.quotient_dimension, Some(4));
    assert_eq!(answer.invariants.eliminant_degree, Some(2));
    assert_eq!(answer.eliminant.as_deref(), Some("y^2+100"));
}

/// A small-prime lex basis whose first element is not univariate in the last variable is
/// rejected, not read as an eliminant.
#[test]
fn test_a_small_prime_lex_basis_without_a_univariate_first_element_is_rejected() {
    let instance = instance("gen", 101, &["x", "y"], &["x^2-2", "y-x-1"]);
    let swapped = SMALL_PRIME_LEX_BASIS.replace("1*y^2+99*y^1+100", "1*x^1*y^1+100");
    let parsed = parse_parametrization(&swapped).expect("parses");
    assert!(matches!(
        eliminant_answer(parsed, &instance, ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
}

/// `-x 2` output parses to the lex leading monomials, checked against the lex basis's own size
/// in the log and not the grevlex basis's.
#[test]
fn test_a_lex_basis_parses_against_the_last_logged_size() {
    let answer =
        parse_lex_basis(PAIR_LEX_BASIS, &pair(P31), PAIR_LEX_LOG).expect("the lex basis parses");
    assert_eq!(
        answer.invariants,
        Invariants::none().with_leading_monomials(vec!["x2^2".to_string(), "x1^2".to_string()])
    );
    // The same file is not a grevlex basis, and a grevlex basis is not a lex one.
    assert!(matches!(
        parse_basis(PAIR_LEX_BASIS, &pair(P31), ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
    assert!(matches!(
        parse_lex_basis(KATSURA_4_BASIS, &corpus_instance("katsura-4", P31), ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
}

/// The run totals 0.12.0 prints after the blocks are kept under msolve's labels, elapsed only.
#[test]
fn test_the_run_totals_are_stages_under_msolves_labels() {
    let stages = parse_stages(PAIR_LEX_LOG);
    let named = |name: &str| {
        stages
            .iter()
            .find(|(label, _)| label == name)
            .map(|(_, elapsed)| *elapsed)
    };
    assert_eq!(
        named("msolve/computation time"),
        Some(Duration::from_millis(1250))
    );
    assert_eq!(
        named("msolve/output time"),
        Some(Duration::from_millis(500))
    );
    assert_eq!(
        named("msolve/overall time"),
        Some(Duration::from_millis(1750))
    );
    assert_eq!(
        named("sparse-fglm/normal forms(elapsed)"),
        Some(Duration::ZERO)
    );
}

// ---------------------------------------------------------------------------------------
// Capability: `supports`
// ---------------------------------------------------------------------------------------

/// A characteristic at or above msolve's own bound is unsupported, naming the bound.
#[test]
fn test_a_characteristic_above_msolves_bound_is_unsupported() {
    let solver = solver("msolve", "char");
    let goldilocks = 0xFFFF_FFFF_0000_0001;
    match solver.supports(&pair(goldilocks), Task::ReducedGrobnerBasis) {
        Support::No(Unsupported::Characteristic {
            characteristic,
            supported_below,
        }) => {
            assert_eq!(characteristic, goldilocks);
            assert_eq!(supported_below, MAX_CHARACTERISTIC);
        }
        other => panic!("expected an unsupported characteristic, got {:?}", other),
    }
    // And the top of the supported range is supported.
    assert!(solver
        .supports(&pair(MAX_CHARACTERISTIC - 1), Task::ReducedGrobnerBasis)
        .is_supported());
}

/// The eliminant task has a much lower ceiling, and it is declared rather than discovered by
/// running into msolve's unbounded retry loop.
///
/// `Mersenne31` is above it, so a basis comparison over `GF(2^31 - 1)` is possible and an
/// eliminant comparison over the same field is not.
#[test]
fn test_the_eliminant_ceiling_is_lower_than_the_basis_ceiling() {
    let solver = solver("msolve", "elim-char");
    const { assert!(MAX_CHARACTERISTIC_ELIMINANT < MAX_CHARACTERISTIC) };

    // Mersenne31: fine for a basis, refused for an eliminant.
    assert!(solver
        .supports(&pair(P31), Task::ReducedGrobnerBasis)
        .is_supported());
    match solver.supports(&pair(P31), Task::UnivariateEliminant) {
        Support::No(Unsupported::Characteristic {
            characteristic,
            supported_below,
        }) => {
            assert_eq!(characteristic, P31);
            assert_eq!(supported_below, MAX_CHARACTERISTIC_ELIMINANT);
        }
        other => panic!("expected the eliminant ceiling, got {:?}", other),
    }
    // Just inside it, the eliminant is on offer.
    assert!(solver
        .supports(
            &pair(MAX_CHARACTERISTIC_ELIMINANT - 2),
            Task::UnivariateEliminant
        )
        .is_supported());
}

/// An extension msolve has no field line for is unsupported, and one it reads under another
/// modulus is refused by name: `Gf256Mq`'s 0x11D is not msolve's GF(256).
#[test]
fn test_an_extension_msolve_does_not_read_is_refused_by_name() {
    let solver = solver("msolve", "ext");
    let over = |field: FieldSpec| {
        let mut extension = pair(2);
        extension.field = field;
        solver.supports(&extension, Task::ReducedGrobnerBasis)
    };
    for (field, degree) in [
        (FieldSpec::extension(2, 5, "t^5+t^2+1"), 5),
        (FieldSpec::extension(13, 2, "t^2+2"), 2),
        (FieldSpec::extension(2, 16, "t^16+t^5+t^3+t+1"), 16),
    ] {
        assert!(
            matches!(
                over(field.clone()),
                Support::No(Unsupported::ExtensionField { extension_degree, .. })
                    if extension_degree == degree
            ),
            "{field:?}"
        );
    }
    match over(FieldSpec::extension(2, 8, "t^8+t^4+t^3+t^2+1")) {
        Support::No(Unsupported::Representation { detail }) => {
            assert!(detail.contains("0x11d"), "{detail}");
            assert!(detail.contains("0x11b"), "{detail}");
        }
        other => panic!("expected a named refusal, got {other:?}"),
    }
    for field in [
        FieldSpec::extension(2, 4, "t^4+t^3+1"),
        FieldSpec {
            defining_polynomial: None,
            ..FieldSpec::extension(2, 8, "")
        },
    ] {
        assert!(
            matches!(
                over(field.clone()),
                Support::No(Unsupported::Representation { .. })
            ),
            "{field:?}"
        );
    }
}

/// Characteristic zero is unsupported: on line 2 of msolve's input file it means Q.
#[test]
fn test_characteristic_zero_is_unsupported_because_it_means_the_rationals() {
    let solver = solver("msolve", "qq");
    assert!(matches!(
        solver.supports(&pair(0), Task::ReducedGrobnerBasis),
        Support::No(Unsupported::Representation { .. })
    ));
}

/// A reduced basis posed under lex or grlex is unsupported: `-g` only ever computes grevlex,
/// and the lex basis is its own task.
#[test]
fn test_a_non_grevlex_basis_is_an_unsupported_order() {
    let solver = solver("msolve", "order");
    for order in [
        MonomialOrder::Lexicographic,
        MonomialOrder::GradedLexicographic,
    ] {
        let mut posed = pair(P30);
        posed.order = order;
        match solver.supports(&posed, Task::ReducedGrobnerBasis) {
            Support::No(Unsupported::Order { order: reported }) => {
                assert_eq!(reported, order)
            }
            other => panic!(
                "expected an unsupported order for {:?}, got {:?}",
                order, other
            ),
        }
    }
}

/// The solution tasks are refused by name, and the four msolve has a mode for are on offer.
///
/// Over `GF(p)` msolve returns a rational parametrization or a basis and its root-isolation path
/// is for rational input, so enumerating points is not a mode msolve has.
#[test]
fn test_the_tasks_msolve_has_no_mode_for_are_refused_by_name() {
    let solver = solver("msolve", "tasks");
    for task in [Task::OneFiniteFieldSolution, Task::AllFiniteFieldSolutions] {
        match solver.supports(&pair(P30), task) {
            Support::No(Unsupported::Task { task: reported }) => assert_eq!(reported, task),
            other => panic!("expected {} to be refused, got {:?}", task, other),
        }
    }
    for task in [
        Task::ReducedGrobnerBasis,
        Task::UnivariateEliminant,
        Task::LexBasisByConversion,
    ] {
        assert!(
            solver.supports(&pair(P30), task).is_supported(),
            "{} should be supported",
            task
        );
    }
}

/// A lex basis is on offer by `-x`: by conversion from any posed order, and as the lex basis
/// itself only where the instance is posed under lex.
#[test]
fn test_the_lex_tasks_are_served_and_the_lex_basis_needs_a_lex_instance() {
    let solver = solver("msolve", "lex-tasks");
    let mut posed_lex = pair(P31);
    posed_lex.order = MonomialOrder::Lexicographic;
    assert!(solver.supports(&posed_lex, Task::LexBasis).is_supported());
    assert!(solver
        .supports(&posed_lex, Task::LexBasisByConversion)
        .is_supported());
    assert!(solver
        .supports(&pair(P31), Task::LexBasisByConversion)
        .is_supported());
    match solver.supports(&pair(P31), Task::LexBasis) {
        Support::No(Unsupported::Order { order }) => assert_eq!(order, GREVLEX),
        other => panic!("expected an unsupported order, got {:?}", other),
    }
}

/// The lex tasks stop at `2^31`, below the basis ceiling and above the eliminant's.
#[test]
fn test_the_lex_ceiling_is_two_to_the_31() {
    let solver = solver("msolve", "lex-char");
    const { assert!(MAX_CHARACTERISTIC_ELIMINANT < MAX_CHARACTERISTIC_LEX) };
    const { assert!(MAX_CHARACTERISTIC_LEX < MAX_CHARACTERISTIC) };
    assert_eq!(MAX_CHARACTERISTIC_LEX, 1 << 31);
    let above = pair((1 << 32) + 15);
    assert!(solver
        .supports(&above, Task::ReducedGrobnerBasis)
        .is_supported());
    match solver.supports(&above, Task::LexBasisByConversion) {
        Support::No(Unsupported::Characteristic {
            supported_below, ..
        }) => assert_eq!(supported_below, MAX_CHARACTERISTIC_LEX),
        other => panic!("expected the lex ceiling, got {:?}", other),
    }
}

/// The basis ceiling is `2^62`: the largest prime below it is served and `2^62` is not.
#[test]
fn test_the_basis_ceiling_is_two_to_the_62() {
    let solver = solver("msolve", "wide-char");
    assert_eq!(MAX_CHARACTERISTIC, 1 << 62);
    for p in [2_147_483_659, 4_294_967_291, (1 << 62) - 57] {
        assert!(
            solver
                .supports(&pair(p), Task::ReducedGrobnerBasis)
                .is_supported(),
            "{}",
            p
        );
    }
    assert!(matches!(
        solver.supports(&pair(1 << 62), Task::ReducedGrobnerBasis),
        Support::No(Unsupported::Characteristic { .. })
    ));
}

/// The eliminant ceiling is the prime bound msolve 0.12.0 prints, and its floor is `GF(2)`.
#[test]
fn test_the_eliminant_range_is_gf2_to_msolves_printed_bound() {
    let solver = solver("msolve", "elim-range");
    assert_eq!(MAX_CHARACTERISTIC_ELIMINANT, 1_515_531_528);
    assert_eq!(MIN_CHARACTERISTIC_ELIMINANT, 2);
    for p in [2, 3, 32003, 1_515_531_527] {
        assert!(
            solver
                .supports(&pair(p), Task::UnivariateEliminant)
                .is_supported(),
            "{}",
            p
        );
    }
    assert!(matches!(
        solver.supports(&pair(1_515_531_529), Task::UnivariateEliminant),
        Support::No(Unsupported::Characteristic { .. })
    ));
}

/// A generator carrying one of msolve's delimiters is refused rather than silently split.
#[test]
fn test_a_generator_carrying_a_delimiter_is_unrepresentable() {
    let solver = solver("msolve", "delim");
    for bad in ["x1^2+x2,x2", "x1^2\n+x2"] {
        let broken = instance("broken", P30, &["x1", "x2"], &[bad]);
        assert!(
            matches!(
                solver.supports(&broken, Task::ReducedGrobnerBasis),
                Support::No(Unsupported::Representation { .. })
            ),
            "{:?} must be refused",
            bad
        );
    }
}

/// An instance with no variables or no generators is unrepresentable.
#[test]
fn test_an_empty_instance_is_unrepresentable() {
    let solver = solver("msolve", "empty");
    let no_variables = instance("empty", P30, &[], &["1"]);
    let no_generators = instance("empty", P30, &["x"], &[]);
    for bad in [no_variables, no_generators] {
        assert!(matches!(
            solver.supports(&bad, Task::ReducedGrobnerBasis),
            Support::No(Unsupported::Representation { .. })
        ));
    }
}

// ---------------------------------------------------------------------------------------
// The absent-tool path, which CI must be able to exercise
// ---------------------------------------------------------------------------------------

/// An absent msolve is reported as unavailable from a run under a budget nothing could meet,
/// and without writing a scratch file.
///
/// Needs no msolve installed, which is the point: CI must exercise this and must never depend
/// on the binary's presence.
#[test]
fn test_an_absent_binary_is_reported_and_not_a_failed_solve() {
    let mut solver = solver("zeebra-no-such-msolve", "absent");
    // `Duration::ZERO`, because the assertion is about *which* failure is reported and must not
    // depend on a wall budget the spawn-and-fail path could lose a race with under suite load
    // (#391). A clock-coupled verdict fails this every time instead of once in a while.
    let report = solver.run(
        &pair(P30),
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::ZERO),
    );
    match &report.status {
        RunStatus::Failed(RunFailure::Unavailable { binary, .. }) => {
            assert_eq!(binary, "zeebra-no-such-msolve")
        }
        other => panic!("expected Unavailable, got {:?}", other),
    }
    assert!(report.was_skipped(), "an absent tool is a skipped row");
    assert!(!report.status.is_timing_evidence());
    assert!(report.measurement.is_unmeasured());
    assert_eq!(report.instance, "pair");
    // The command line is still recorded, so the row says what was attempted.
    assert!(report
        .command_line
        .as_deref()
        .is_some_and(|line| line.contains("zeebra-no-such-msolve")));
    // Nothing was written, so nothing about the filesystem can decide this row either.
    let root = scratch_root("absent");
    let written = std::fs::read_dir(&root).map_or(0, |dir| dir.count());
    assert_eq!(written, 0, "{} holds {} file(s)", root.display(), written);
}

/// A failure of the harness's **own** scratch work is a skipped row, not a failed msolve.
///
/// Driven for real rather than asserted on a constructed report: the binary is present, so the
/// absent-tool short cut does not fire, and the scratch root is named under an existing *file*
/// so `create_dir_all` cannot succeed. Needs no msolve (#610).
#[test]
fn test_a_failed_scratch_write_is_a_skipped_row_and_not_a_failed_solve() {
    let blocker = scratch_root("harness-io-blocker");
    if let Some(parent) = blocker.parent() {
        std::fs::create_dir_all(parent).expect("a writable temp dir");
    }
    std::fs::write(&blocker, b"not a directory").expect("the blocking file");
    // `true` exists and is executable, so absence is not what this row reports.
    let mut solver = MsolveSolver::new(super::super::true_binary(), blocker.join("work"));
    let report = solver.run(
        &pair(P30),
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(30)),
    );
    let _ = std::fs::remove_file(&blocker);

    match &report.status {
        RunStatus::Failed(RunFailure::Harness { detail }) => {
            assert!(detail.contains("work"), "{}", detail)
        }
        other => panic!("expected Harness, got {:?}", other),
    }
    assert!(
        report.was_skipped(),
        "the harness's own filesystem failed, so msolve was never attempted"
    );
    assert!(!report.status.is_timing_evidence());
    assert!(report.measurement.is_unmeasured());
}

/// msolve's own `Cannot open output file` is the **tool's** I/O, so the row is attempted.
///
/// The other half of #610's split, read off the log the way every other msolve failure is.
#[test]
fn test_msolves_own_output_file_error_is_the_tools_io_and_not_skipped() {
    let failure = failure_from_log("Cannot open output file\n", Some(1));
    match &failure {
        RunFailure::Io { reason } => assert!(reason.contains("output file"), "{}", reason),
        other => panic!("expected Io, got {:?}", other),
    }
    let report = RunReport::new(
        "msolve",
        &pair(P30),
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(30)),
        RunStatus::Failed(failure),
        Measurement::unmeasured(),
    );
    assert!(
        !report.was_skipped(),
        "msolve ran and reported a failure of its own I/O"
    );
}

/// An absent msolve fails the version probe the same way.
#[test]
fn test_an_absent_binary_fails_the_version_probe_the_same_way() {
    let mut solver = solver("zeebra-no-such-msolve", "absent-probe");
    match solver.probe_version() {
        Err(RunFailure::Unavailable { binary, .. }) => {
            assert_eq!(binary, "zeebra-no-such-msolve")
        }
        other => panic!("expected Unavailable, got {:?}", other),
    }
}

/// An unsupported instance yields an unsupported run with no measurement, without spawning
/// anything.
#[test]
fn test_an_unsupported_instance_is_not_a_timing() {
    let mut solver = solver("zeebra-no-such-msolve", "unsupported");
    let report = solver.run(
        &pair(0xFFFF_FFFF_0000_0001),
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(5)),
    );
    assert!(matches!(report.status, RunStatus::Unsupported(_)));
    assert!(!report.status.is_timing_evidence());
    assert!(report.measurement.is_unmeasured());
    // Nothing was run, so there is no command to reproduce.
    assert!(report.command_line.is_none());
}

/// msolve's own error lines are mapped to failures, and an unrecognised non-zero exit is kept
/// as one.
#[test]
fn test_msolves_error_lines_are_recognised() {
    for line in [
        "Warning: characteristic must be < 2^62\n",
        "Warning: characteristic must be 0 or < 2^31\n",
        "For field characteristics >= 2^31 msolve only computes Groebner bases (option -g 1 or -g 2).\n",
        "Over GF(16) and GF(256) msolve only computes Groebner bases (option -g 1 or -g 2).\n",
        "Error: not implemented yet (rational parametrizations need a characteristic < 1515531528)\n",
        "Error when parsing term x*z (unknown variable or invalid coefficient for finite field: z)\n",
        "Error when parsing term x10*x10 (variable appears multiple times)\n",
    ] {
        assert!(
            matches!(
                failure_from_log(line, Some(1)),
                RunFailure::Reported { .. }
            ),
            "{:?}",
            line
        );
    }
    assert!(matches!(
        failure_from_log("\n=====> Computation failed <=====\n", Some(1)),
        RunFailure::Reported { .. }
    ));
    match failure_from_log("something nobody has seen before", Some(7)) {
        RunFailure::NonZeroExit { code } => assert_eq!(code, Some(7)),
        other => panic!("expected a non-zero exit, got {:?}", other),
    }
    // A signal death carries no code and must not be reported as an exit status.
    match failure_from_log("", None) {
        RunFailure::NonZeroExit { code } => assert_eq!(code, None),
        other => panic!("expected a signal death, got {:?}", other),
    }
}

/// The run's flags are the ones the comparison depends on: `-v 1`, `-t` from the declared
/// worker count, and `-g 2` for a basis.
///
/// Checked through the recorded command line of a run against an absent binary, so no msolve
/// is needed. `-t` matters because msolve's default is **1** thread: an unflagged msolve would
/// be measured single-threaded against a parallel Zeebra.
#[test]
fn test_the_invocation_sets_verbosity_threads_and_the_basis_mode() {
    let mut solver = solver("zeebra-no-such-msolve", "flags");
    let limits = Limits::wall(Duration::from_secs(5)).with_workers(8);
    let basis = solver.run(&pair(P30), Task::ReducedGrobnerBasis, &limits);
    let line = basis.command_line.expect("a recorded command line");
    assert!(line.contains("-v 1"), "{}", line);
    assert!(line.contains("-t 8"), "{}", line);
    assert!(line.contains("-g 2"), "{}", line);

    let lex = solver.run(&pair(P30), Task::LexBasisByConversion, &limits);
    let line = lex.command_line.expect("a recorded command line");
    assert!(line.contains("-x 2"), "{}", line);
    assert!(
        !line.split_whitespace().any(|token| token == "-g"),
        "{}",
        line
    );

    // The eliminant uses the default mode, so it must *not* pass `-g`. Asserted over the
    // command line's **tokens**: the recorded line embeds the temporary input and output paths,
    // and a substring test for `-g` matches any checkout directory that happens to contain one
    // — which made this assertion a fact about where the repository was cloned.
    let eliminant = solver.run(&pair(P30), Task::UnivariateEliminant, &limits);
    let line = eliminant.command_line.expect("a recorded command line");
    assert!(
        !line.split_whitespace().any(|token| token == "-g"),
        "{}",
        line
    );
    assert!(line.contains("-t 8"), "{}", line);
}

/// The invocation is the solver itself, never a shell or a `timeout`/`taskset` wrapper.
///
/// The contract's rule 2: the direct child has to be msolve, or the peak-RSS figure is a
/// wrapper's.
#[test]
fn test_the_child_is_msolve_and_not_a_wrapper() {
    let mut solver = solver("zeebra-no-such-msolve", "wrapper");
    let report = solver.run(
        &pair(P30),
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(5)),
    );
    let line = report.command_line.expect("a recorded command line");
    assert!(line.starts_with("zeebra-no-such-msolve"), "{}", line);
    for wrapper in ["sh ", "timeout", "taskset", "/bin/sh"] {
        assert!(
            !line.contains(wrapper),
            "{} must not appear in {}",
            wrapper,
            line
        );
    }
}

// ---------------------------------------------------------------------------------------
// The prefix collision, and the undeclared-variable drop
// ---------------------------------------------------------------------------------------

/// `x1` and `x10` are distinct identifiers, so a fourteen-variable instance is representable.
///
/// The hazard this guards: a greedy tokenizer reads `x1*x10` as `x1*x1*0`. msolve is immune by
/// construction — `store_exponent` (`iofiles.c:26-73`) splits each term on `*` and matches
/// factor names with a full `strcmp` — and this adapter's own identifier check has to be
/// whole-token for the same reason, or it would reject what msolve accepts.
#[test]
fn test_a_variable_that_is_a_prefix_of_another_is_not_confused() {
    let names: Vec<String> = (1..=14).map(|i| format!("x{}", i)).collect();
    assert_eq!(unknown_identifier("x1*x10+x10*x14-x1^2", &names), None);
    assert_eq!(unknown_identifier("x1*x10", &names), None);
    // And a genuinely absent name is still caught even though `x1` is present.
    assert_eq!(unknown_identifier("x1*x15", &names).as_deref(), Some("x15"));

    let solver = solver("msolve", "prefix");
    let wide = instance(
        "wide",
        P30,
        &names.iter().map(String::as_str).collect::<Vec<_>>(),
        &["x1*x10-1", "x2*x11+x10*x14"],
    );
    assert!(solver
        .supports(&wide, Task::ReducedGrobnerBasis)
        .is_supported());
    // Line 1 carries all fourteen in order, and `x1` is not `x10`.
    let first = input_file(&wide).lines().next().unwrap().to_string();
    assert_eq!(first, "x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14");
}

/// A coefficient is never mistaken for an identifier.
#[test]
fn test_digits_are_not_identifiers() {
    let names = vec!["x".to_string(), "y".to_string()];
    assert_eq!(unknown_identifier("1073741826*x^2+12*y+7", &names), None);
    assert_eq!(unknown_identifier("-x+2*y-1", &names), None);
}

/// A generator naming a variable that is not declared is unsupported, not run.
///
/// **The third silent failure mode.** `store_exponent`'s matching loop (`iofiles.c:57-62`) has
/// no `else`, so a factor matching no declared name is dropped and msolve computes a basis of a
/// different ideal, exits 0, and reports `#invalid equations 0`. Measured: `x*z-1` with only
/// `x,y` declared yields the leading ideal `{x, y^2}` instead of `{x*z, y^2}`.
#[test]
fn test_a_generator_naming_an_undeclared_variable_is_unsupported() {
    let solver = solver("msolve", "undeclared");
    let dropped = instance("dropped", P30, &["x", "y"], &["x*z-1", "y^2-1"]);
    match solver.supports(&dropped, Task::ReducedGrobnerBasis) {
        Support::No(Unsupported::Representation { detail }) => {
            assert!(detail.contains("\"z\""), "got {:?}", detail);
            assert!(detail.contains("silently"), "got {:?}", detail);
        }
        other => panic!("an undeclared variable must be refused, got {:?}", other),
    }
}

/// A repeated variable name is unsupported.
#[test]
fn test_a_repeated_variable_name_is_unsupported() {
    let solver = solver("msolve", "dup");
    let repeated = instance("dup", P30, &["x", "y", "x"], &["x+y"]);
    assert!(matches!(
        solver.supports(&repeated, Task::ReducedGrobnerBasis),
        Support::No(Unsupported::Representation { .. })
    ));
}

/// msolve's own `#invalid equations` echo is checked, so a discarded generator is a failure.
#[test]
fn test_a_discarded_generator_is_self_inconsistent() {
    let instance = corpus_instance("katsura-4", P31);
    let discarded = KATSURA_4_LOG.replace(
        "size of basis                     7",
        "#invalid equations               1\nsize of basis                     7",
    );
    match parse_basis(KATSURA_4_BASIS, &instance, &discarded) {
        Err(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains("invalid equations"), "got {:?}", detail)
        }
        other => panic!("expected self-inconsistent, got {:?}", other),
    }
}

// ---------------------------------------------------------------------------------------
// Live, and skipped wherever msolve is not installed
// ---------------------------------------------------------------------------------------

/// Against a real msolve, the version probe reports a version.
#[test]
fn test_a_real_msolve_reports_its_version() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let mut solver = MsolveSolver::new(&binary, std::env::temp_dir().join("zeebra-msolve-live-v"));
    let version = solver.probe_version().expect("msolve -V");
    assert_eq!(version.tool, "msolve");
    assert!(
        version.version.starts_with(char::is_numeric),
        "got {:?}",
        version.version
    );
}

/// Against a real msolve, the katsura and cyclic rungs agree with Zeebra's own F4.
///
/// The end-to-end correctness check, through `ExternalSolver::run` rather than through a
/// recorded fixture. Skipped where msolve is absent, so CI never needs it; the recorded
/// fixtures above cover the same ground there.
#[test]
fn test_a_real_msolve_agrees_with_zeebra_on_katsura_and_cyclic() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-{}", std::process::id())),
    );
    let limits = Limits::wall(Duration::from_secs(60));

    // Every rung on the corpus ladder, so a rung added there is covered here without an edit.
    // A rung with no compiled Zeebra side is skipped, and the skipped set is asserted below
    // rather than left implicit: a loop that silently covers less than it appears to is the
    // failure this milestone keeps finding.
    //
    // Three outcomes per rung, not two, because "no oracle" has two causes that must not be
    // conflated. `skipped` is the structural one — another field — and is asserted against an
    // explicit constant. `over_budget` is Zeebra's own F4 running out of time, which varies
    // with the machine and so cannot be asserted, and is therefore **printed**: a rung that
    // quietly loses its oracle is the recurring defect of this milestone, and making it say so
    // is the fix.
    let mut skipped: Vec<&str> = Vec::new();
    let mut over_budget: Vec<&str> = Vec::new();
    for entry in corpus::ladder() {
        let instance = corpus_instance(entry.name, P31);
        // Checked for every rung, including the ones with no oracle: a row is only the problem
        // the corpus pinned if its digest is the frozen one.
        assert_eq!(
            Some(instance.digest().as_str()),
            entry.digest_at(instance.field.characteristic),
            "{}: the corpus digest must be frozen",
            entry.name
        );
        if !has_compiled_pair(&instance) {
            skipped.push(entry.name);
            continue;
        }
        if instance.variables.len() > oracle_width_ceiling() {
            eprintln!(
                "{}: NO ORACLE — {} variables is above the default ceiling of {}; \
                 set ZEEBRA_FULL_CORPUS_ORACLE=1 to include it",
                entry.name,
                instance.variables.len(),
                DEFAULT_ORACLE_WIDTH_CEILING
            );
            over_budget.push(entry.name);
            continue;
        }
        let Some(ours) = zeebra_oracle(&instance) else {
            eprintln!(
                "{}: NO ORACLE — Zeebra's own F4 crossed its {:?} budget, so msolve's answer \
                 for this rung is unchecked",
                entry.name, ZEEBRA_ORACLE_BUDGET
            );
            over_budget.push(entry.name);
            continue;
        };
        let report = solver.run(&instance, Task::ReducedGrobnerBasis, &limits);
        let answer = match &report.status {
            RunStatus::Complete(answer) => answer,
            other => panic!("{} did not complete: {:?}", instance.name, other),
        };
        assert!(
            ours.overlap(&answer.invariants) >= 2,
            "{}: nothing shared is not agreement",
            instance.name
        );
        assert_eq!(
            ours.agree(&answer.invariants),
            vec![],
            "{} disagreed between msolve and Zeebra",
            instance.name
        );
        // The run is timing evidence and carries msolve's own stage breakdown.
        assert!(report.status.is_timing_evidence());
        assert!(
            report
                .measurement
                .stages
                .iter()
                .any(|(name, _)| name == "f4/linear algebra"),
            "{}: msolve's stage breakdown should be captured",
            instance.name
        );
    }

    skipped.sort_unstable();
    let mut expected = WITHOUT_A_COMPILED_PAIR.to_vec();
    expected.sort_unstable();
    assert_eq!(
        skipped, expected,
        "a corpus rung gained or lost a compiled Zeebra side; see #333"
    );
    // Printed and not asserted: the width ceiling is liftable and a budget crossing depends on
    // the machine, so pinning either would make the test fail for being run somewhere slower
    // or configured differently. Saying how many rungs went unchecked is what stops the loop
    // from appearing to cover more than it did — which is the recurring defect this issue is
    // about.
    if !over_budget.is_empty() {
        eprintln!(
            "{} of {} rungs had msolve's answer left unchecked: {:?}",
            over_budget.len(),
            corpus::ladder().len(),
            over_budget
        );
    }
}

/// Against a real msolve, a fourteen-variable monomial ideal round-trips as a **set**.
///
/// The direct test of the `x1`/`x10` prefix collision, and the reason it is a set equality
/// rather than a basis comparison: a set of *distinct degree-2 monomials* is pairwise
/// non-dividing, so the reduced Gröbner basis of the monomial ideal they generate **is that
/// set**. Any tokenizer error changes the set, and nothing else can. Every single-digit index
/// is paired with every double-digit one, in both orders of appearance.
///
/// Cross-engine agreement cannot catch this class of bug — every engine is handed the same
/// bytes, so a prefix collision makes all of them agree on the wrong ideal — which is why the
/// check has to be against the input rather than against another tool.
#[test]
fn test_a_real_msolve_round_trips_fourteen_variables_as_a_set() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let names: Vec<String> = (1..=14).map(|i| format!("x{}", i)).collect();
    let render = |a: usize, b: usize| {
        if a == b {
            format!("x{}^2", a)
        } else {
            let (lo, hi) = (a.min(b), a.max(b));
            format!("x{}*x{}", lo, hi)
        }
    };
    let mut monomials: Vec<String> = Vec::new();
    for i in 1..=9 {
        for j in 10..=14 {
            monomials.push(render(i, j));
            monomials.push(render(j, i));
        }
    }
    for (a, b) in [
        (10, 11),
        (11, 14),
        (12, 13),
        (1, 2),
        (9, 9),
        (10, 10),
        (14, 14),
        (1, 1),
    ] {
        monomials.push(render(a, b));
    }
    monomials.sort();
    monomials.dedup();

    let wide = Instance::new(
        "prefix-14",
        "test",
        FieldSpec::prime(P30),
        names,
        monomials.clone(),
        GREVLEX,
    );
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-p-{}", std::process::id())),
    );
    let report = solver.run(
        &wide,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(60)),
    );
    let answer = match &report.status {
        RunStatus::Complete(answer) => answer,
        other => panic!(
            "the fourteen-variable instance did not complete: {:?}",
            other
        ),
    };
    // The leading monomials msolve reports must be exactly the generators it was given.
    assert_eq!(
        answer.invariants.leading_monomials.as_ref(),
        Some(&monomials),
        "msolve did not round-trip the generators of a monomial ideal"
    );
}

/// Against a real msolve, cyclic-4's eliminant is refused as positive-dimensional and
/// katsura's is produced with the quotient dimension Zeebra's FGLM also reports.
#[test]
fn test_a_real_msolve_handles_the_eliminant_task() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-e-{}", std::process::id())),
    );
    let limits = Limits::wall(Duration::from_secs(60));

    // `P30`, not the corpus's reference field: `P31` is above
    // `MAX_CHARACTERISTIC_ELIMINANT`, so an eliminant row over it is `Unsupported` by design.
    let katsura_5 = corpus_instance("katsura-5", P30);
    match &solver
        .run(&katsura_5, Task::UnivariateEliminant, &limits)
        .status
    {
        RunStatus::Complete(answer) => {
            assert_eq!(answer.invariants.quotient_dimension, Some(16));
            assert_eq!(answer.invariants.eliminant_degree, Some(16));
            // The eliminant is in the last variable of the corpus's order.
            assert!(answer
                .eliminant
                .as_deref()
                .is_some_and(|e| e.contains("x5")));
        }
        other => panic!("katsura-5's eliminant did not complete: {:?}", other),
    }

    let cyclic_4 = corpus_instance("cyclic-4", P30);
    match &solver
        .run(&cyclic_4, Task::UnivariateEliminant, &limits)
        .status
    {
        RunStatus::Failed(RunFailure::Reported { message }) => {
            assert!(
                message.contains("not zero-dimensional"),
                "got {:?}",
                message
            )
        }
        other => panic!("cyclic-4 has no eliminant; got {:?}", other),
    }
}

/// msolve and Zeebra return the **same eliminant** on katsura-5, polynomial not text.
///
/// The corroboration gain #465 unlocked. Until Zeebra served the task, the eliminant was the
/// only one the board defines with two external engines and no in-crate operand — the
/// invariant could not be checked against Zeebra at all. Both renderers were already made to
/// agree (`render_eliminant` matches Zeebra's printer), but a text comparison would pass on a
/// coincidence of formatting and fail on a harmless one, so this parses both sides back into
/// polynomials over the same field and compares those.
///
/// `P30`, not the corpus reference prime: `P31` is above `MAX_CHARACTERISTIC_ELIMINANT`, so
/// msolve is `Unsupported` there by design.
#[test]
fn test_a_real_msolve_and_zeebra_return_the_same_eliminant() {
    use crate::fields::PrimeFieldElement64;
    use crate::grobner::external::zeebra::ZeebraSolver;
    use crate::MultivariatePolynomial;

    let Some(binary) = installed_binary() else {
        return;
    };
    let katsura_5 = corpus_instance("katsura-5", P30);
    let limits = Limits::wall(Duration::from_secs(60));

    let mut msolve = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-agree-{}", std::process::id())),
    );
    let theirs = match msolve
        .run(&katsura_5, Task::UnivariateEliminant, &limits)
        .status
    {
        RunStatus::Complete(answer) => answer,
        other => panic!("msolve's eliminant did not complete: {:?}", other),
    };

    let mut zeebra = ZeebraSolver::new();
    let ours = match zeebra
        .run(&katsura_5, Task::UnivariateEliminant, &limits)
        .status
    {
        RunStatus::Complete(answer) => answer,
        other => panic!("zeebra's eliminant did not complete: {:?}", other),
    };

    // The invariant first, which is what a board row compares.
    assert_eq!(ours.invariants.eliminant_degree, Some(16));
    assert_eq!(
        ours.invariants.eliminant_degree,
        theirs.invariants.eliminant_degree
    );

    // Then the polynomial. Parsed rather than string-compared: equality has to be on the
    // object, since both sides are rendered by printers that could agree or differ for
    // reasons that have nothing to do with the mathematics.
    type F = PrimeFieldElement64<P30>;
    let names: Vec<&str> = katsura_5.variables.iter().map(String::as_str).collect();
    let mut compiled = [""; 5];
    compiled.copy_from_slice(&names[..5]);
    let parse = |text: &str, who: &str| {
        MultivariatePolynomial::<5, F>::parse(text, compiled)
            .unwrap_or_else(|e| panic!("{}'s eliminant does not parse: {} ({})", who, text, e))
    };
    assert_eq!(
        parse(ours.eliminant.as_deref().expect("ours"), "zeebra"),
        parse(theirs.eliminant.as_deref().expect("theirs"), "msolve"),
    );
}

/// Against a real msolve, the smoke system's eliminant request hits the silent failure and is
/// reported rather than completed.
///
/// The live counterpart of `test_an_added_variable_is_a_failure_and_never_an_answer`: msolve
/// really does exit 0 here with a well-formed answer about a different ideal.
#[test]
fn test_a_real_msolve_does_not_pass_off_an_augmented_ideal() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-a-{}", std::process::id())),
    );
    let smoke = instance(
        "smoke",
        P30,
        &["x", "y", "z"],
        &[
            "x^2+y^2+z^2+1073741826",
            "x*y+y*z+x*z+1073741826",
            "x*y*z+1073741826",
        ],
    );
    let report = solver.run(
        &smoke,
        Task::UnivariateEliminant,
        &Limits::wall(Duration::from_secs(60)),
    );
    match &report.status {
        RunStatus::Failed(RunFailure::SelfInconsistent { detail }) => {
            assert!(detail.contains('A'), "got {:?}", detail)
        }
        other => panic!(
            "expected the genericity substitution to be caught, got {:?}",
            other
        ),
    }
    assert!(
        !report.status.is_timing_evidence(),
        "a substituted problem must never be a timing"
    );
}

// ---------------------------------------------------------------------------------------
// 0.12.0's capability table, against the installed binary (#2256)

/// A completed run's basis as polynomials over `F`, sorted by their rendering.
fn parsed_basis<const N: usize, F: FiniteField>(
    status: &RunStatus,
    instance: &Instance,
    order: MonomialOrder,
    who: &str,
) -> Vec<String> {
    let answer = match status {
        RunStatus::Complete(answer) => answer,
        other => panic!("{} did not complete {}: {:?}", who, instance.name, other),
    };
    let names: [&str; N] = instance
        .variable_refs()
        .try_into()
        .unwrap_or_else(|_| panic!("{} has {} variables", instance.name, N));
    let mut rendered: Vec<String> = answer
        .basis
        .as_ref()
        .unwrap_or_else(|| panic!("{} returned no basis text", who))
        .iter()
        .map(|element| {
            let parsed = MultivariatePolynomial::<N, F>::parse(element, names)
                .unwrap_or_else(|e| panic!("{}'s {:?} does not parse: {}", who, element, e));
            crate::grobner::differential::polynomial_to_string(&parsed, &names, order)
        })
        .collect();
    rendered.sort_unstable();
    rendered
}

/// katsura-5 over `GF(P)`: msolve's reduced grevlex basis against Zeebra's F4, as polynomials.
fn assert_katsura_5_agrees_at<F: FiniteField>(binary: &str, characteristic: u64) {
    let names = ["x1", "x2", "x3", "x4", "x5"];
    let system = katsura::<5, F>();
    let posed = instance(
        "katsura-5",
        characteristic,
        &names,
        &system
            .iter()
            .map(|p| crate::grobner::differential::polynomial_to_string(p, &names, GREVLEX))
            .collect::<Vec<_>>()
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>(),
    );
    let mut solver = MsolveSolver::new(
        binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-wide-{}", std::process::id())),
    );
    let report = solver.run(
        &posed,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(60)),
    );
    let theirs = parsed_basis::<5, F>(&report.status, &posed, GREVLEX, "msolve");
    let mut ours: Vec<String> = f4(&system, GREVLEX)
        .expect("Zeebra computes katsura-5")
        .iter()
        .map(|p| crate::grobner::differential::polynomial_to_string(p, &names, GREVLEX))
        .collect();
    ours.sort_unstable();
    assert!(theirs.len() > 5, "katsura-5 at {}", characteristic);
    assert_eq!(ours, theirs, "katsura-5 at {}", characteristic);
}

/// From `2^31` to `2^62` msolve's `-g 2` returns the reduced basis Zeebra's F4 computes.
///
/// The widened range of [`MAX_CHARACTERISTIC`], at its three edges: the first prime above `2^31`,
/// the first above `2^32`, and the last below `2^62`.
#[test]
fn test_a_real_msolve_agrees_with_zeebra_from_two_to_the_31_to_two_to_the_62() {
    let Some(binary) = installed_binary() else {
        return;
    };
    assert_katsura_5_agrees_at::<PrimeFieldElement64<2_147_483_659>>(&binary, 2_147_483_659);
    assert_katsura_5_agrees_at::<PrimeFieldElement64<4_294_967_311>>(&binary, 4_294_967_311);
    assert_katsura_5_agrees_at::<PrimeFieldElement64<4_611_686_018_427_387_847>>(
        &binary,
        4_611_686_018_427_387_847,
    );
}

/// msolve's `-x 2` and Zeebra's FGLM return the same lex basis of katsura-5 at `2^31 - 1`, a
/// prime above the eliminant ceiling, and `-x` reports cyclic-4 as not zero-dimensional.
#[test]
fn test_a_real_msolve_and_zeebra_return_the_same_lex_basis() {
    use crate::grobner::external::zeebra::ZeebraSolver;

    let Some(binary) = installed_binary() else {
        return;
    };
    let lex = MonomialOrder::Lexicographic;
    let katsura_5 = corpus_instance("katsura-5", P31);
    let limits = Limits::wall(Duration::from_secs(60));
    let mut msolve = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-lex-{}", std::process::id())),
    );
    let theirs = msolve.run(&katsura_5, Task::LexBasisByConversion, &limits);
    let ours = ZeebraSolver::new().run(&katsura_5, Task::LexBasisByConversion, &limits);
    assert_eq!(
        parsed_basis::<5, Reference>(&ours.status, &katsura_5, lex, "zeebra"),
        parsed_basis::<5, Reference>(&theirs.status, &katsura_5, lex, "msolve"),
    );
    // The conversion is charged to its own block, which is what a conversion row sums.
    for stage in ["f4/overall(elapsed)", "sparse-fglm/overall(elapsed)"] {
        assert!(
            theirs
                .measurement
                .stages
                .iter()
                .any(|(name, _)| name == stage),
            "{} missing from {:?}",
            stage,
            theirs.measurement.stages
        );
    }

    let cyclic_4 = corpus_instance("cyclic-4", P31);
    match &msolve
        .run(&cyclic_4, Task::LexBasisByConversion, &limits)
        .status
    {
        RunStatus::Failed(RunFailure::Reported { message }) => {
            assert!(message.contains("not zero-dimensional"), "{:?}", message)
        }
        other => panic!("cyclic-4 has no lex basis by -x; got {:?}", other),
    }
}

/// Below `2^15`, where msolve answers with a lex basis, its eliminant is Zeebra's: katsura-5 at
/// 32003, and cyclic-5 at characteristic two, where 0.11.0 looped.
#[test]
fn test_a_real_msolve_and_zeebra_return_the_same_small_prime_eliminants() {
    use crate::grobner::external::zeebra::ZeebraSolver;

    let Some(binary) = installed_binary() else {
        return;
    };
    let limits = Limits::wall(Duration::from_secs(60));
    let mut msolve = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-small-{}", std::process::id())),
    );
    for (name, characteristic, degree) in [
        ("katsura-5", corpus::SMALL_PRIME_CHARACTERISTIC, 16),
        ("cyclic-5", corpus::BINARY_CHARACTERISTIC, 15),
    ] {
        let posed = corpus_instance(name, characteristic);
        let eliminant = |status: RunStatus, who: &str| match status {
            RunStatus::Complete(answer) => answer,
            other => panic!(
                "{}'s eliminant of {} at {} did not complete: {:?}",
                who, name, characteristic, other
            ),
        };
        let theirs = eliminant(
            msolve
                .run(&posed, Task::UnivariateEliminant, &limits)
                .status,
            "msolve",
        );
        let ours = eliminant(
            ZeebraSolver::new()
                .run(&posed, Task::UnivariateEliminant, &limits)
                .status,
            "zeebra",
        );
        assert_eq!(theirs.invariants.eliminant_degree, Some(degree), "{}", name);
        assert_eq!(
            ours.invariants.eliminant_degree,
            theirs.invariants.eliminant_degree
        );
        // Both sides render descending with residues in [0, p), so the text is the polynomial.
        assert_eq!(ours.eliminant, theirs.eliminant, "{}", name);
    }
}

/// With `--signature-f4 0`, msolve's plain F4 returns the basis its default engine returns.
#[test]
fn test_a_real_msolve_f4_only_arm_returns_the_default_arms_basis() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let katsura_6 = corpus_instance("katsura-6", P31);
    let wall = Limits::wall(Duration::from_secs(60));
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-live-f4-{}", std::process::id())),
    );
    let basis = |report: RunReport| match report.status {
        RunStatus::Complete(answer) => answer.basis.expect("a basis"),
        other => panic!("katsura-6 did not complete: {:?}", other),
    };
    let default = basis(solver.run(&katsura_6, Task::ReducedGrobnerBasis, &wall));
    let f4_only = solver.run(
        &katsura_6,
        Task::ReducedGrobnerBasis,
        &wall.clone().with_tool_cap("--signature-f4 0"),
    );
    assert!(f4_only
        .command_line
        .as_deref()
        .is_some_and(|line| line.contains("--signature-f4 0")));
    assert_eq!(default, basis(f4_only));
}

/// The installed msolve refuses, in its own words, what the capability table says it refuses,
/// and reads the two extension fields and the boolean ring the adapter does not pose.
///
/// Driven past the adapter, whose `supports` never lets these reach msolve.
#[test]
fn test_a_real_msolve_states_the_bounds_the_adapter_declares() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("zeebra-msolve-live-raw-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let raw = |tag: &str, input: &str, flags: &[&str]| -> (bool, String, String) {
        let (path, out) = (
            dir.join(format!("{tag}.ms")),
            dir.join(format!("{tag}.out")),
        );
        std::fs::write(&path, input).expect("a writable scratch file");
        let _ = std::fs::remove_file(&out);
        let run = std::process::Command::new(&binary)
            .arg("-f")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .args(flags)
            .output()
            .expect("msolve runs");
        (
            run.status.success(),
            std::fs::read_to_string(&out).unwrap_or_default(),
            String::from_utf8_lossy(&run.stderr).into_owned(),
        )
    };
    let small = |line_2: &str| format!("x,y\n{line_2}\nx^2-2,\ny-x-1\n");

    // The basis ceiling: the last prime below 2^62 runs, 2^62 does not.
    let (ok, out, _) = raw("p62", &small("4611686018427387847"), &["-g", "2"]);
    assert!(ok && out.contains("#field characteristic: 4611686018427387847"));
    let (ok, out, log) = raw("p62-over", &small("4611686018427387904"), &["-g", "2"]);
    assert!(!ok && out.is_empty() && log.contains("characteristic must be < 2^62"));

    // The lex ceiling: -x at 2^31 - 1 runs, above 2^31 msolve only has -g.
    let (ok, out, _) = raw("lex31", &small("2147483647"), &["-x", "2"]);
    assert!(ok && out.contains("#monomial order:       lexicographical"));
    let (ok, _, log) = raw("lex32", &small("4294967311"), &["-x", "2"]);
    assert!(!ok && log.contains("msolve only computes Groebner bases"));
    let (ok, _, log) = raw("param32", &small("4294967311"), &[]);
    assert!(!ok && log.contains("msolve only computes Groebner bases"));

    // The eliminant ceiling, in msolve's own figure, and the 2^15 switch to a lex basis.
    let (ok, out, _) = raw("elim-in", &small("1515531527"), &[]);
    assert!(ok && out.contains("[1515531526, 1515531525, 1]"));
    let (ok, out, log) = raw("elim-over", &small("1515531529"), &[]);
    assert!(!ok && out.is_empty());
    assert!(log.contains("Prime 1515531529 is too large."));
    assert!(log.contains("rational parametrizations need a characteristic < 1515531528"));
    let (_, out, _) = raw("below-2-15", &small("32749"), &[]);
    assert!(out.contains("1*y^2+32747*y^1+32748"), "{}", out);
    let (_, out, _) = raw("above-2-15", &small("32771"), &[]);
    assert!(out.contains("[32770, 32769, 1]"), "{}", out);

    // What 0.11.0 misread silently is an error: an undeclared factor, a repeated variable.
    for (tag, generator, words) in [
        ("undeclared", "x*z-1", "unknown variable"),
        ("repeated", "x*x-1", "variable appears multiple times"),
    ] {
        let input = format!("x,y\n1073741827\n{generator},\ny-1\n");
        let (ok, out, log) = raw(tag, &input, &["-g", "2"]);
        assert!(!ok && out.is_empty(), "{}", tag);
        assert!(log.contains("Error when parsing term"), "{}", log);
        assert!(log.contains(words), "{}", log);
    }

    // GF(16), GF(256) and the boolean ring: -g only, in msolve's own encodings.
    let (ok, out, _) = raw(
        "gf16",
        "x,y\n2^4\n0x3*x^2+0xb*y+1,\nx*y+0x7\n",
        &["-g", "2"],
    );
    assert!(ok && out.contains("GF(16), coefficient byte encoding via: @^4 + @ + 1"));
    let (ok, out, _) = raw(
        "gf256",
        "x,y\n2^8\n0x1b*x^2+0xb3*y+1,\nx*y+0x7\n",
        &["-g", "2"],
    );
    assert!(ok && out.contains("GF(256), coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1"));
    let (ok, _, log) = raw("gf256-param", "x,y\n2^8\nx^2+y+1,\nx*y+0x7\n", &[]);
    assert!(!ok && log.contains("msolve only computes Groebner bases"));
    let (ok, _, log) = raw("gf65536", "x,y\n2^16\nx^2+y+1,\nx*y+1\n", &["-g", "2"]);
    assert!(!ok && log.contains("only 2^4 and 2^8 are supported"));
    let boolean = "x,y,z\nboolean\nx*y+z+1,\ny*z+x,\nx*z+y+1\n";
    let (ok, out, _) = raw("boolean", boolean, &["-g", "2"]);
    assert!(ok && out.contains("#boolean ring:         x^2 = x for all variables x"));
    let (ok, _, log) = raw("boolean-param", boolean, &[]);
    assert!(!ok && log.contains("msolve only computes Groebner bases"));
    let _ = std::fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------------------
// `-l 42` at 2^31 - 1 (#1593): verified where `rand()` is not Park–Miller, refused where it is.

fn probabilistic_42() -> Limits {
    Limits::wall(Duration::from_secs(60)).with_tool_cap("-l 42")
}

/// `-l 42` at 2^31 - 1 is refused under a Park–Miller `rand()`, and the reason names #1593.
#[test]
fn test_l42_at_mersenne31_is_refused_under_a_park_miller_rand() {
    let instance = corpus_instance("katsura-5", P31);
    let refused = unverified_configuration(&instance, &probabilistic_42(), true)
        .expect("refused under Park–Miller");
    assert!(refused.to_string().contains("#1593"), "{refused}");
}

/// `-l 42` at 2^31 - 1 runs where `rand()` is not Park–Miller, the configuration verified there.
#[test]
fn test_l42_at_mersenne31_runs_under_another_rand() {
    let instance = corpus_instance("katsura-5", P31);
    assert_eq!(
        unverified_configuration(&instance, &probabilistic_42(), false),
        None
    );
}

/// Only `-l 42` at 2^31 - 1 is refused: another prime, no cap, `-l 2` and `-l 44` all run.
#[test]
fn test_only_l42_at_mersenne31_is_refused() {
    let at_p31 = corpus_instance("katsura-5", P31);
    let at_p30 = corpus_instance("katsura-5", P30);
    let wall = Limits::wall(Duration::from_secs(60));
    assert_eq!(
        unverified_configuration(&at_p30, &probabilistic_42(), true),
        None
    );
    for limits in [
        wall.clone(),
        wall.clone().with_tool_cap("-l 2"),
        wall.clone().with_tool_cap("-l 44"),
    ] {
        assert_eq!(
            unverified_configuration(&at_p31, &limits, true),
            None,
            "{limits:?}"
        );
    }
}

/// Every spelling getopt accepts for `-l 42` is recognised, and the last `-l` given wins.
#[test]
fn test_every_spelling_of_l42_is_recognised_and_the_last_one_wins() {
    let at_p31 = corpus_instance("katsura-5", P31);
    let wall = Limits::wall(Duration::from_secs(60));
    for cap in [
        "-l42",
        "--linear-algebra 42",
        "--linear-algebra=42",
        "-l 2 -l 42",
    ] {
        let limits = wall.clone().with_tool_cap(cap);
        assert!(
            unverified_configuration(&at_p31, &limits, true).is_some(),
            "{cap}"
        );
    }
    let overridden = wall.with_tool_cap("-l 42").with_tool_cap("-l 2");
    assert_eq!(unverified_configuration(&at_p31, &overridden, true), None);
}

/// The probe's test: a 16807-multiplier sequence is Park–Miller, glibc's first draws are not.
#[test]
fn test_the_rand_probe_recognises_park_miller_and_not_glibc() {
    let mut park_miller = vec![12345_i64];
    for _ in 0..4 {
        park_miller.push(park_miller.last().unwrap() * 16807 % 2_147_483_647);
    }
    assert!(draws_are_park_miller(&park_miller));
    let glibc = [
        1804289383_i64,
        846930886,
        1681692777,
        1714636915,
        1957747793,
    ];
    assert!(!draws_are_park_miller(&glibc));
}

/// On glibc the host probe reports another generator, so `-l 42` at 2^31 - 1 is not refused.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_glibc_rand_is_not_park_miller() {
    assert!(!host_rand_is_park_miller());
}

/// Live where msolve is installed: `-l 42` at 2^31 - 1 returns Zeebra's Katsura-5 basis, or on a
/// Park–Miller host is refused before anything runs.
#[test]
fn test_a_real_msolve_l42_at_mersenne31_agrees_with_zeebra_or_is_refused() {
    let Some(binary) = installed_binary() else {
        return;
    };
    let instance = corpus_instance("katsura-5", P31);
    let mut solver = MsolveSolver::new(
        &binary,
        std::env::temp_dir().join(format!("zeebra-msolve-l42-{}", std::process::id())),
    );
    let report = solver.run(&instance, Task::ReducedGrobnerBasis, &probabilistic_42());
    if host_rand_is_park_miller() {
        assert!(
            matches!(report.status, RunStatus::Unsupported(_)),
            "{:?}",
            report.status
        );
        return;
    }
    let answer = match &report.status {
        RunStatus::Complete(answer) => answer,
        other => panic!("-l 42 did not complete: {other:?}"),
    };
    let ours = zeebra_oracle(&instance).expect("katsura-5 has an oracle");
    assert!(ours.overlap(&answer.invariants) >= 2);
    assert_eq!(ours.agree(&answer.invariants), vec![]);
}

// ---------------------------------------------------------------------------------------
// msolve 0.12.0's binary field lines: `2`, `2^4`, `2^8` and `boolean` (#2259)

fn gf16() -> FieldSpec {
    FieldSpec::extension(2, 4, "t^4+t+1")
}

fn gf256() -> FieldSpec {
    FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1")
}

fn over(field: FieldSpec, variables: &[&str], system: &[&str]) -> Instance {
    let mut posed = instance("binary", 2, variables, system);
    posed.field = field;
    posed
}

/// The GF(256) system the fixtures below were taken on, in the contract's text: a coefficient
/// is the decimal of its bit pattern.
fn gf256_triple() -> Instance {
    over(
        gf256(),
        &["x1", "x2", "x3"],
        &["27*x1^2+3*x2*x3+x1+1", "x1*x2+255*x3^2+2", "x2^2+x3+87*x1"],
    )
}

/// `x1*x2 + x3` with the three field equations: the boolean fixtures' instance.
fn boolean_triple() -> Instance {
    instance(
        "boolean-triple",
        2,
        &["x1", "x2", "x3"],
        &["x1*x2+x3", "x1^2+x1", "x2^2+x2", "x3^2+x3"],
    )
}

/// msolve 0.12.0 `-g 2` on `ring_input_file(&gf256_triple(), false)`, 2026-12-24, verbatim.
const GF256_BASIS: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 2^8 -> GF(256), coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1
#variable order:       x1, x2, x3
#monomial order:       graded reverse lexicographical
#length of basis:      6 elements sorted by increasing leading monomials
#---
[0x1*x2^2+0x57*x1^1+0x1*x3^1,
0x1*x1^1*x2^1+0xff*x3^2+0x2,
0x1*x1^2+0x4f*x2^1*x3^1+0xcc*x1^1+0xcc,
0x1*x2^1*x3^2+0x1c*x1^1*x3^1+0x3d*x2^1*x3^1+0xe2*x1^1+0x38*x2^1+0xe2,
0x1*x1^1*x3^2+0x3d*x1^1*x3^1+0x39*x3^2+0x38*x1^1+0x53*x2^1+0xa6,
0x1*x3^4+0x3d*x3^3+0x5a*x1^1*x3^1+0x20*x2^1*x3^1+0xbf*x1^1+0xd3*x2^1+0x51*x3^1+0xde]:
";

/// msolve 0.12.0 `-g 2` on `ring_input_file(&boolean_triple(), true)`, 2026-12-24, verbatim.
const BOOLEAN_BASIS: &str = "\
#Reduced Groebner basis data
#---
#field characteristic: 2
#boolean ring:         x^2 = x for all variables x
#variable order:       x1, x2, x3
#monomial order:       graded reverse lexicographical
#length of basis:      3 elements sorted by increasing leading monomials
#---
[1*x2^1*x3^1+1*x3^1,
1*x1^1*x3^1+1*x3^1,
1*x1^1*x2^1+1*x3^1]:
";

/// The `-v 1` lines of the same boolean run that the parser cross-checks.
const BOOLEAN_LOG: &str = "\
--------------- INPUT DATA ---------------
#variables                       3
#equations                       1
#invalid equations               0
field characteristic             2
boolean ring (x^2 = x)         yes
------------------------------------------
---------- COMPUTATIONAL DATA -----------
size of basis                     3
-----------------------------------------
";

/// A basis's text as polynomials over `F`, rendered by Zeebra's printer and sorted.
fn rendered<const N: usize, F: FiniteField>(basis: &[String], names: [&str; N]) -> Vec<String> {
    let mut rendered: Vec<String> = basis
        .iter()
        .map(|element| {
            let parsed = MultivariatePolynomial::<N, F>::parse(element, names)
                .unwrap_or_else(|e| panic!("{element:?} does not parse: {e}"));
            crate::grobner::differential::polynomial_to_string(&parsed, &names, GREVLEX)
        })
        .collect();
    rendered.sort_unstable();
    rendered
}

/// Zeebra's reduced grevlex basis of an instance's text over `F`, rendered and sorted.
fn zeebra_basis<const N: usize, F: FiniteField>(posed: &Instance) -> Vec<String> {
    let names: [&str; N] = posed.variable_refs().try_into().expect("N variables");
    let system: Vec<MultivariatePolynomial<N, F>> = posed
        .system
        .iter()
        .map(|g| MultivariatePolynomial::<N, F>::parse(g, names).expect("the contract's text"))
        .collect();
    let mut ours: Vec<String> = f4(&system, GREVLEX)
        .expect("Zeebra computes the basis")
        .iter()
        .map(|p| crate::grobner::differential::polynomial_to_string(p, &names, GREVLEX))
        .collect();
    ours.sort_unstable();
    ours
}

/// GF(2) on line 2, and GF(16) and GF(256) under msolve's own moduli, are served for the
/// grevlex basis. Over an extension msolve has no `-x` and no default mode.
#[test]
fn test_the_binary_field_lines_are_capabilities_for_the_basis_alone() {
    let solver = solver("msolve", "binary-caps");
    assert_eq!(super::GF16_MODULUS, 0b1_0011);
    assert_eq!(super::GF256_MODULUS, 0x11B);
    assert!(solver
        .supports(&pair(2), Task::ReducedGrobnerBasis)
        .is_supported());
    for field in [
        gf16(),
        gf256(),
        FieldSpec::extension(2, 8, "1 + a + a^3 + a^4 + a^8"),
    ] {
        let posed = over(field.clone(), &["x1", "x2"], &["x1^2+x2", "x2^2+3"]);
        assert!(
            solver
                .supports(&posed, Task::ReducedGrobnerBasis)
                .is_supported(),
            "{field:?}"
        );
        for task in [
            Task::UnivariateEliminant,
            Task::LexBasisByConversion,
            Task::LexBasis,
        ] {
            let mut posed = posed.clone();
            if task == Task::LexBasis {
                posed.order = MonomialOrder::Lexicographic;
            }
            assert_eq!(
                solver.supports(&posed, task),
                Support::No(Unsupported::Task { task }),
                "{field:?}"
            );
        }
    }
}

/// Line 2 names the field as msolve spells it and every coefficient is a hexadecimal byte: a
/// decimal integer there would be read modulo 2.
#[test]
fn test_an_extension_input_file_writes_the_field_line_and_hexadecimal_bytes() {
    let text = ring_input_file(&gf256_triple(), false).expect("GF(256) is written");
    assert_eq!(
        text,
        "x1,x2,x3\n2^8\n0x1+0x1*x1+0x1b*x1^2+0x3*x2*x3,\n0x2+0x1*x1*x2+0xff*x3^2,\n\
         0x57*x1+0x1*x2^2+0x1*x3\n"
    );
    let text = ring_input_file(
        &over(gf16(), &["x", "y"], &["9*x^2 - 13*y + 1", "2*9*x*y+5*x*y"]),
        false,
    )
    .expect("GF(16) is written");
    // 2 * 9 = t * (t^3 + 1) = 1 modulo t^4 + t + 1, and 1 + 5 = 4.
    assert_eq!(text, "x,y\n2^4\n0x1+0x9*x^2+0xd*y,\n0x4*x*y\n");
    // A prime field is written as it always was.
    assert_eq!(
        ring_input_file(&pair(P30), false).as_deref(),
        Ok(input_file(&pair(P30)).as_str())
    );
    assert_eq!(
        ring_input_file(&pair(2), false).as_deref(),
        Ok("x1,x2\n2\nx1^2+x2,\nx2^2-1\n")
    );
}

/// A coefficient that is not a reduced element, and a generator that vanishes in the field, are
/// refused before msolve reads them.
#[test]
fn test_an_unreduced_or_vanishing_extension_generator_is_unrepresentable() {
    let solver = solver("msolve", "binary-unrepresentable");
    for (field, system, words) in [
        (gf16(), ["16*x+y", "x*y+1"], "16"),
        (gf256(), ["300*x+y", "x*y+1"], "300"),
        (gf256(), ["7*x+7*x", "x*y+1"], "zero"),
    ] {
        let posed = over(field, &["x", "y"], &system);
        match solver.supports(&posed, Task::ReducedGrobnerBasis) {
            Support::No(Unsupported::Representation { detail }) => {
                assert!(detail.contains(words), "{detail}")
            }
            other => panic!("{system:?}: {other:?}"),
        }
        assert!(ring_input_file(&posed, false).is_err());
    }
}

/// A GF(256) basis is read back as decimal bit patterns, and the recorded one is the basis
/// Zeebra computes over `Gf256`, coefficient for coefficient.
#[test]
fn test_a_recorded_gf256_basis_agrees_with_zeebras() {
    use crate::fields::Gf256;
    let posed = gf256_triple();
    let answer = parse_basis(GF256_BASIS, &posed, "").expect("the fixture parses");
    let basis = answer.basis.clone().expect("a basis");
    assert_eq!(basis[0], "1*x2^2+87*x1^1+1*x3^1");
    assert_eq!(basis[1], "1*x1^1*x2^1+255*x3^2+2");
    assert_eq!(
        answer.invariants.leading_monomials.as_deref(),
        Some(
            &[
                "x1*x2".to_string(),
                "x1*x3^2".to_string(),
                "x1^2".to_string(),
                "x2*x3^2".to_string(),
                "x2^2".to_string(),
                "x3^4".to_string(),
            ][..]
        )
    );
    assert_eq!(
        rendered::<3, Gf256>(&basis, ["x1", "x2", "x3"]),
        zeebra_basis::<3, Gf256>(&posed)
    );
    // The same bytes under the other GF(256) modulus are a different ideal's basis.
    assert_ne!(
        rendered::<3, crate::fields::Gf256Mq>(&basis, ["x1", "x2", "x3"]),
        zeebra_basis::<3, crate::fields::Gf256Mq>(&posed)
    );
}

/// The header states the field msolve computed in, and it is checked: another modulus, the prime
/// subfield, or a coefficient outside the field is msolve contradicting its input file.
#[test]
fn test_an_extension_header_or_byte_that_disagrees_is_self_inconsistent() {
    let posed = gf256_triple();
    for edited in [
        GF256_BASIS.replace("@^8 + @^4 + @^3 + @ + 1", "@^8 + @^4 + @^3 + @^2 + 1"),
        GF256_BASIS.replace(
            "2^8 -> GF(256), coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1",
            "2",
        ),
        GF256_BASIS.replace(
            "2^8 -> GF(256), coefficient byte encoding via: @^8 + @^4 + @^3 + @ + 1",
            "2^4 -> GF(16), coefficient byte encoding via: @^4 + @ + 1",
        ),
        GF256_BASIS.replace("0x57", "0x157"),
        GF256_BASIS.replace("0x57", "87"),
    ] {
        assert!(
            matches!(
                parse_basis(&edited, &posed, ""),
                Err(RunFailure::SelfInconsistent { .. })
            ),
            "{edited}"
        );
    }
    // And a GF(256) header on a run posed over GF(2) is the same contradiction.
    let mut prime = posed.clone();
    prime.field = FieldSpec::prime(2);
    assert!(matches!(
        parse_basis(GF256_BASIS, &prime, ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
}

/// The boolean ring is a GF(2) instance that carries `x^2 + x` for every variable, posed to a
/// solver switched to msolve's boolean F4, and only for the basis.
#[test]
fn test_the_boolean_ring_needs_gf2_and_every_field_equation() {
    let boolean = solver("msolve", "boolean-caps").in_boolean_ring();
    let posed = boolean_triple();
    assert!(boolean
        .supports(&posed, Task::ReducedGrobnerBasis)
        .is_supported());
    // Any spelling of a field equation counts.
    let respelled = instance(
        "respelled",
        2,
        &["x1", "x2", "x3"],
        &["x1*x2+x3", "x1 - x1^2", "x2^2 + x2", "x3+x3^2"],
    );
    assert!(boolean
        .supports(&respelled, Task::ReducedGrobnerBasis)
        .is_supported());
    for task in [Task::UnivariateEliminant, Task::LexBasisByConversion] {
        assert_eq!(
            boolean.supports(&posed, task),
            Support::No(Unsupported::Task { task })
        );
    }
    // One field equation short: msolve would answer for an ideal the instance does not pose.
    let mut short = posed.clone();
    short.system.pop();
    match boolean.supports(&short, Task::ReducedGrobnerBasis) {
        Support::No(Unsupported::Representation { detail }) => {
            assert!(detail.contains("x3^2+x3"), "{detail}")
        }
        other => panic!("{other:?}"),
    }
    // No other field has a boolean ring.
    for field in [FieldSpec::prime(3), gf16()] {
        let mut other = posed.clone();
        other.field = field;
        assert!(!boolean
            .supports(&other, Task::ReducedGrobnerBasis)
            .is_supported());
    }
    // Nothing but field equations is the zero ideal of the boolean ring, which msolve has no
    // generator for.
    let mut empty = posed.clone();
    empty.system.remove(0);
    assert!(matches!(
        boolean.supports(&empty, Task::ReducedGrobnerBasis),
        Support::No(Unsupported::Representation { .. })
    ));
    // A solver that was not switched serves the same instance over GF(2), as before.
    assert!(solver("msolve", "boolean-plain")
        .supports(&posed, Task::ReducedGrobnerBasis)
        .is_supported());
}

/// The boolean input file says `boolean` on line 2 and leaves the field equations out, since the
/// ring carries them.
#[test]
fn test_the_boolean_input_file_names_the_ring_and_drops_the_field_equations() {
    assert_eq!(
        ring_input_file(&boolean_triple(), true).as_deref(),
        Ok("x1,x2,x3\nboolean\nx1*x2+x3\n")
    );
    assert_eq!(
        ring_input_file(&boolean_triple(), false).as_deref(),
        Ok("x1,x2,x3\n2\nx1*x2+x3,\nx1^2+x1,\nx2^2+x2,\nx3^2+x3\n")
    );
}

/// msolve prints the boolean basis without the field equations. The answer puts back the ones
/// the reduced basis of the posed ideal contains, and is then the basis Zeebra computes.
#[test]
fn test_a_recorded_boolean_basis_is_completed_to_the_posed_ideals_basis() {
    use crate::fields::Zp2;
    let posed = boolean_triple();
    let answer =
        parse_boolean_basis(BOOLEAN_BASIS, &posed, BOOLEAN_LOG).expect("the fixture parses");
    let basis = answer.basis.clone().expect("a basis");
    assert_eq!(basis.len(), 6);
    assert_eq!(answer.invariants.basis_cardinality, Some(6));
    assert!(basis.contains(&"1*x3^2+1*x3^1".to_string()));
    assert_eq!(
        rendered::<3, Zp2>(&basis, ["x1", "x2", "x3"]),
        zeebra_basis::<3, Zp2>(&posed)
    );

    // Where a variable is itself a leading monomial its field equation is not in the basis.
    let pinned = instance(
        "boolean-pinned",
        2,
        &["x1", "x2", "x3"],
        &["x1*x2+x3+1", "x2*x3+x1", "x1^2+x1", "x2^2+x2", "x3^2+x3"],
    );
    let output = BOOLEAN_BASIS
        .replace(
            "[1*x2^1*x3^1+1*x3^1,\n1*x1^1*x3^1+1*x3^1,\n1*x1^1*x2^1+1*x3^1]:",
            "[1*x3^1+1,\n1*x2^1,\n1*x1^1]:",
        )
        .to_string();
    let answer = parse_boolean_basis(&output, &pinned, "").expect("the edited fixture parses");
    let basis = answer.basis.clone().expect("a basis");
    assert_eq!(basis, ["1*x3^1+1", "1*x2^1", "1*x1^1"]);
    assert_eq!(
        rendered::<3, Zp2>(&basis, ["x1", "x2", "x3"]),
        zeebra_basis::<3, Zp2>(&pinned)
    );
}

/// The `#boolean ring:` header is what says which ring msolve computed in, so it is required of
/// a boolean run and forbidden on any other: `--boolean` as a tool cap changes the ideal.
#[test]
fn test_a_boolean_header_must_match_the_ring_that_was_posed() {
    let posed = boolean_triple();
    assert!(matches!(
        parse_basis(BOOLEAN_BASIS, &posed, ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
    let plain = BOOLEAN_BASIS.replace("#boolean ring:         x^2 = x for all variables x\n", "");
    assert!(matches!(
        parse_boolean_basis(&plain, &posed, ""),
        Err(RunFailure::SelfInconsistent { .. })
    ));
    // The equation count msolve read is the instance's less its field equations.
    let miscounted = BOOLEAN_LOG.replace("#equations                       1", "#equations   4");
    assert!(matches!(
        parse_boolean_basis(BOOLEAN_BASIS, &posed, &miscounted),
        Err(RunFailure::SelfInconsistent { .. })
    ));
}

/// The two extension lines and `boolean` exist from 0.12.0: a solver whose probe found an older
/// msolve refuses them, and still serves GF(2).
#[test]
fn test_a_probed_msolve_older_than_0_12_refuses_the_new_field_lines() {
    use crate::grobner::external::ToolVersion;
    assert_eq!(super::MIN_VERSION_BINARY_FIELDS, "0.12.0");
    let extension = over(gf256(), &["x1", "x2"], &["x1^2+x2", "x2^2+3"]);
    for (version, served) in [
        ("0.11.0", false),
        ("0.9.4", false),
        ("0.12.0", true),
        ("0.12.1", true),
        ("1.0.0", true),
        ("unreadable", true),
    ] {
        let mut probed = solver("msolve", "binary-version");
        probed.version = Some(ToolVersion::new("msolve", version));
        assert_eq!(
            probed
                .supports(&extension, Task::ReducedGrobnerBasis)
                .is_supported(),
            served,
            "{version}"
        );
        assert_eq!(
            probed
                .clone()
                .in_boolean_ring()
                .supports(&boolean_triple(), Task::ReducedGrobnerBasis)
                .is_supported(),
            served,
            "{version}"
        );
        assert!(probed
            .supports(&pair(2), Task::ReducedGrobnerBasis)
            .is_supported());
        if !served {
            match probed.supports(&extension, Task::ReducedGrobnerBasis) {
                Support::No(Unsupported::Representation { detail }) => {
                    assert!(detail.contains(version) && detail.contains("0.12.0"))
                }
                other => panic!("{other:?}"),
            }
        }
    }
}

/// A seeded dense quadratic system, `m` equations in `N` variables with every coefficient drawn
/// from the whole field, in the contract's text.
fn random_quadratics<const N: usize, F: crate::KnownOrder>(
    seed: u64,
    m: usize,
    field: FieldSpec,
) -> Instance {
    use crate::Monomial;
    use rand::{prelude::StdRng, Rng, SeedableRng};
    let mut rng = StdRng::seed_from_u64(seed);
    let order = F::order_u128().expect("a small field");
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let mut monomials: Vec<[u32; N]> = vec![[0; N]];
    for i in 0..N {
        let mut linear = [0u32; N];
        linear[i] = 1;
        monomials.push(linear);
        for j in i..N {
            let mut quadratic = [0u32; N];
            quadratic[i] += 1;
            quadratic[j] += 1;
            monomials.push(quadratic);
        }
    }
    let system: Vec<String> = (0..m)
        .map(|_| {
            let terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|e| {
                    (
                        Monomial::new(e),
                        F::element_at(rng.gen_range(0..order)).unwrap(),
                    )
                })
                .collect();
            crate::grobner::differential::polynomial_to_string(
                &MultivariatePolynomial::<N, F>::new(&terms),
                &refs,
                GREVLEX,
            )
        })
        .collect();
    Instance::new("mq-random", "mq", field, names, system, GREVLEX)
}

fn live_basis(solver: &mut MsolveSolver, posed: &Instance) -> Vec<String> {
    let report = solver.run(
        posed,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(120)),
    );
    match report.status {
        RunStatus::Complete(answer) => answer.basis.expect("a basis"),
        other => panic!("msolve did not complete {}: {:?}", posed.name, other),
    }
}

/// Live: random dense quadratics over GF(2), GF(16) and GF(256) through the adapter, each basis
/// compared with Zeebra's F4 over `Zp2`, `Gf16` and `Gf256` coefficient for coefficient.
#[test]
fn test_a_real_msolve_agrees_with_zeebra_over_gf2_gf16_and_gf256() {
    use crate::fields::{Gf16, Gf256, Gf256Mq, Zp2};
    let Some(binary) = installed_binary() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("zeebra-msolve-live-gf2k-{}", std::process::id()));
    let mut solver = MsolveSolver::new(&binary, &dir);
    solver.probe_version().expect("msolve reports its version");
    let names = ["x1", "x2", "x3", "x4"];

    let gf2 = random_quadratics::<4, Zp2>(2259, 4, FieldSpec::prime(2));
    let theirs = live_basis(&mut solver, &gf2);
    assert!(theirs.len() > 4, "{theirs:?}");
    assert_eq!(
        rendered::<4, Zp2>(&theirs, names),
        zeebra_basis::<4, Zp2>(&gf2)
    );

    let small = random_quadratics::<4, Gf16>(2259, 4, gf16());
    let theirs = live_basis(&mut solver, &small);
    assert!(theirs.len() > 4, "{theirs:?}");
    assert_eq!(
        rendered::<4, Gf16>(&theirs, names),
        zeebra_basis::<4, Gf16>(&small)
    );

    let byte = random_quadratics::<4, Gf256>(2259, 4, gf256());
    let theirs = live_basis(&mut solver, &byte);
    assert!(theirs.len() > 4, "{theirs:?}");
    assert_eq!(
        rendered::<4, Gf256>(&theirs, names),
        zeebra_basis::<4, Gf256>(&byte)
    );
    // The presentation is what agrees: the same text over 0x11D is another ideal.
    assert_ne!(
        rendered::<4, Gf256Mq>(&theirs, names),
        zeebra_basis::<4, Gf256Mq>(&byte)
    );

    // Coefficients in GF(2) posed over GF(256): msolve computes over GF(2) and prints over
    // GF(256), and the basis is still Zeebra's over `Gf256`.
    let mut subfield = gf2.clone();
    subfield.field = gf256();
    let theirs = live_basis(&mut solver, &subfield);
    assert_eq!(
        rendered::<4, Gf256>(&theirs, names),
        zeebra_basis::<4, Gf256>(&subfield)
    );
    let _ = std::fs::remove_dir_all(dir);
}

/// Live: msolve's boolean F4 on random quadratics with the field equations, completed by the
/// adapter, is the reduced basis Zeebra computes with the field equations as generators, and the
/// one msolve computes over GF(2) from the same generators.
#[test]
fn test_a_real_msolve_boolean_ring_agrees_with_zeebra_and_with_field_equations() {
    use crate::fields::Zp2;
    let Some(binary) = installed_binary() else {
        return;
    };
    let dir = std::env::temp_dir().join(format!("zeebra-msolve-live-bool-{}", std::process::id()));
    let names = ["x1", "x2", "x3", "x4", "x5", "x6"];
    for (seed, m) in [(2259, 2), (2260, 3), (2261, 6)] {
        let mut posed = random_quadratics::<6, Zp2>(seed, m, FieldSpec::prime(2));
        posed
            .system
            .extend(names.iter().map(|x| format!("{x}^2+{x}")));
        let posed = posed.transformed("field equations added");
        let mut plain = MsolveSolver::new(&binary, &dir);
        let mut boolean = MsolveSolver::new(&binary, &dir).in_boolean_ring();
        let in_ring = rendered::<6, Zp2>(&live_basis(&mut boolean, &posed), names);
        // msolve's own statement that it computed in the ring, from the run just made.
        let log = dir.join(format!("msolve-{}-1.log", std::process::id()));
        let log = std::fs::read_to_string(&log).expect("the run's log");
        assert!(log.contains("boolean ring (x^2 = x)"), "{log}");
        assert_eq!(in_ring, zeebra_basis::<6, Zp2>(&posed), "seed {seed}");
        assert_eq!(
            in_ring,
            rendered::<6, Zp2>(&live_basis(&mut plain, &posed), names),
            "seed {seed}"
        );
    }
    let _ = std::fs::remove_dir_all(dir);
}
