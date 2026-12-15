"""Expose the production partial constructor and transpose in a private copy."""
from pathlib import Path
import shutil
import sys

root = Path(__file__).resolve().parents[2]
work = Path(sys.argv[1]).resolve()
work.mkdir()
shutil.copytree(root / 'src', work / 'src')
for name in ('build.rs', 'Cargo.toml', 'Cargo.lock', 'README.md'):
    shutil.copy(root / name, work)
for name in ('examples', 'tools', 'tests', 'docs', 'research', 'benches', '.cargo'):
    (work / name).symlink_to(root / name)
for name, decl in [('quotient_algebra', 'pub(crate) fn new_controlled_borrowing('),
                   ('multiplication', 'pub(super) fn apply_transpose('),
                   ('multiplication', 'pub(super) fn transpose_range('),
                   ('multiplication', 'pub(super) fn transpose_blocks(')]:
    path = work / 'src/grobner/fglm' / (name + '.rs')
    text = path.read_text()
    if text.count(decl) != 1:
        raise ValueError(decl)
    path.write_text(text.replace(decl, 'pub fn ' + decl.split(' fn ')[1]))
