"""Prepare the existing controls and two Poseidon2 guards in a private copy."""
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
work.mkdir()
for name in ('src', 'examples'):
    shutil.copytree(root / name, work / name)
for name in ('build.rs', 'Cargo.toml', 'Cargo.lock', 'README.md'):
    shutil.copy(root / name, work)
for name in ('tools', 'tests', 'docs', 'research', 'benches', '.cargo'):
    (work / name).symlink_to(root / name)

# Keep the old probe's fixture constructors, census and external digest contract.
s = (here / 'probe.rs').read_text()
s = s[:s.index('// A zero relation')] + s[s.index('fn chain<'):]
s = s.replace('let (out, s) = split(basis, &options).unwrap();', '''
    let (out, report) = zeebra::grobner::fglm_to_lex_with_isolated_factors(
        basis, GREVLEX, &options, &zeebra::grobner::FglmControl::unlimited());
    assert_eq!(report.factors, isolated(basis).len());
    let (out, s) = (out.unwrap(), report.core);
    singular_check(name, basis, &out, dimension);''')
s = s.replace('    census("wd-4-8"', '''    guard(&wd);
    census("wd-4-8"''').replace('    census("cyclic-7"', '''    guard(&cyclic);
    census("cyclic-7"''')
s += '''
fn guard<const N: usize>(basis: &[Poly<N>]) {
    let opts = FglmOptions::recommended();
    let (expected, stats) = fglm_to_lex_with_options(basis, GREVLEX, &opts).unwrap();
    let (out, report) = zeebra::grobner::fglm_to_lex_with_isolated_factors(
        basis, GREVLEX, &opts, &zeebra::grobner::FglmControl::unlimited());
    assert_eq!(report.factors, 0);
    assert_eq!(out.unwrap(), expected);
    // peak_live_closures depends on thread scheduling.
    assert_eq!(report.core.conversion_route, stats.conversion_route);
    assert_eq!(report.core.quotient_dimension, stats.quotient_dimension);
    assert_eq!(report.core.wiedemann_fallback, stats.wiedemann_fallback);
    assert_eq!(report.core.wiedemann_products, stats.wiedemann_products);
    assert_eq!(report.core.span_row_operations, stats.span_row_operations);
    assert_eq!(report.core.operators_built, stats.operators_built);
}
'''
s += (here / 'singular.rs').read_text()
lex = (root / 'examples/lex_pipeline.rs').read_text()
start = lex.index('fn basis_m33<')
(work / 'examples/split_check.rs').write_text(s + lex[start:lex.index('\n}', start)+2])

# Limit monomorphization to the two #1969 fixtures.
example = work / 'examples/m34_matrix.rs'
text = example.read_text()
i = text.index('            "2" => Zp2:', text.index('macro_rules! full_shapes'))
j = text.index('\n        }', i)
text = text[:i] + '''
            "2130706433" => KoalaBear: [21],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>: [11]''' + text[j:]
marker = '    staged.push(("fglm_ns",'
assert text.count(marker) == 1
example.write_text(text.replace(marker, '''
    let (out, report) = zeebra::grobner::fglm_to_lex_with_isolated_factors(
        basis, ORDER, &fglm_options(args), &FglmControl::unlimited().with_time_limit(args.wall));
    assert_eq!(report.factors, 0);
    assert_eq!(&out.unwrap(), lex.as_ref().unwrap());
    assert_eq!(report.core.conversion_route, stats.conversion_route);
    assert_eq!(report.core.quotient_dimension, stats.quotient_dimension);
    assert_eq!(report.core.wiedemann_fallback, stats.wiedemann_fallback);
    eprintln!("guard {} {:?} {:?}", stats.quotient_dimension, stats.conversion_route,
              stats.wiedemann_fallback);
''' + marker))
