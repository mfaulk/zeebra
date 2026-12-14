"""Specialize the current scalar path for a point-only development binary."""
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

fglm = work / 'src/grobner/fglm'
path = fglm / 'wiedemann.rs'
text = path.read_text()


def specialize(start):
    i = text.index(start)
    j = text.index('\n}', i) + 2
    return text[i:j].replace('F: FiniteField', 'F: crate::KnownOrder')


outer = specialize('pub(super) fn try_conversion<')
outer = outer.replace('try_conversion<', 'try_point<').replace(
    'Option<Vec<MultivariatePolynomial<N, F>>>', 'Option<Decision<N,F>>').replace(
    'match reconstruct(', 'match point_attempt(')
outer = outer.replace('pub(super) fn try_point', 'fn try_point')
inner = specialize('fn reconstruct<').replace('fn reconstruct<', 'fn point_attempt<')
inner = inner.replace('-> Attempt<N, F>', '-> Result<Result<Decision<N,F>, Rejection>, FglmError>')
inner = inner.replace('    let d = algebra.dimension();',
                      '    assert!(session.is_none());\n    let d = algebra.dimension();')
inner = inner.replace('    let reconstructed = (|| {', (here / 'gate.rs.in').read_text() +
                      '    let reconstructed = (|| {')
inner = inner.replace('Ok(Ok(result))', 'Ok(Ok(Decision::Shape(result, roots)))')
path.write_text(text + '\n' + outer + '\n' + inner + '\n' + (here / 'screen.rs.in').read_text())
with (fglm / 'mod.rs').open('a') as f:
    f.write('\npub use wiedemann::screen;\n')

path = fglm / 'statistics.rs'
marker = 'pub struct FglmStageTimings {'
path.write_text(path.read_text().replace(marker, marker + '\n    pub root_gate: Duration,'))
