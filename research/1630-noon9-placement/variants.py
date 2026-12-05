#!/usr/bin/env python3
"""variants.py SRC MARKS: insert inline attributes into an extracted `git archive` tree.

Marks are comma-separated tokens. P Q M T F put #[inline] on the product, checked_div, mask,
Signature::times and the impl_mul_variants forwarders. A token `attr@file@needle` puts `#[attr]`
before the first line of `file` containing `needle`.
"""
import pathlib
import sys

src, marks = pathlib.Path(sys.argv[1]), sys.argv[2]
MONO = 'src/poly/multivariate/monomial_arithmetic.rs'
SIG = 'src/grobner/sigf4/signature.rs'
MACRO = 'src/util/impl_mul_variants.rs'
NAMED = {
    'P': [('inline', MONO, 'fn mul(self, rhs: &Monomial<N>) -> Self::Output')],
    'Q': [('inline', MONO, 'pub fn checked_div(')],
    'M': [('inline', SIG, 'pub fn mask<const N')],
    'T': [('inline', SIG, 'pub fn times(')],
}


def insert(attr, file, needle, every=False):
    path = src / file
    out, hit = [], 0
    for line in path.read_text().splitlines(keepends=True):
        if needle in line and (every or not hit):
            indent = line[:len(line) - len(line.lstrip())]
            out.append(f'{indent}#[{attr}]\n')
            hit += 1
        out.append(line)
    assert hit, (file, needle)
    path.write_text(''.join(out))
    print(f'{attr} x{hit} {file} :: {needle}')


for token in [t for t in marks.split(',') if t and t != '-']:
    if token == 'F':
        insert('inline', MACRO, 'fn mul(self', every=True)
        insert('inline', MACRO, 'fn mul_assign(', every=True)
    elif token in NAMED:
        for spec in NAMED[token]:
            insert(*spec)
    elif token.startswith('always@'):
        _, file, needle = token.split('@')
        path = src / file
        lines = path.read_text().splitlines(keepends=True)
        k = next(i for i, l in enumerate(lines) if needle in l)
        assert lines[k - 1].strip() == '#[inline]', lines[k - 1]
        lines[k - 1] = lines[k - 1].replace('#[inline]', '#[inline(always)]')
        path.write_text(''.join(lines))
        print(f'always {file} :: {needle}')
    else:
        insert(*token.split('@'))
