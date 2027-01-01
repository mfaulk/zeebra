#!/usr/bin/env python3
"""Turns off every unit-test module under `src/` but one part's, for a CI job that builds the part.

    tools/ci-harness-part.py base|solve|poly|f4     edit `src/` in place; on a hosted runner only
    tools/ci-harness-part.py --parts                list the parts

The whole lib test harness is one rustc that outgrew the hosted runner's 16 GB; a part is a little
over half of it (#2167). A module's path alone decides its part, so a new test module needs nothing
here. One that `MODULE` does not match is built in every part: it runs more than once, never not at
all. Exits 2 when it cannot do what was asked.
"""
import os
import re
import sys
from pathlib import Path

PARTS = ('base', 'solve', 'poly', 'f4')

# Test modules whose names do not end in `tests`. Fixtures and helpers stay out of this list: other
# modules' tests use them.
NAMED = ('corpus_contracts', 'equality_corpus', 'extraction_cost_509', 'singular_reference',
         'weighted_reference_bases', 'work_counts')
MODULE = re.compile(
    r'#\[cfg\((?:test|all\(test, [^\n]*\))\)\]'
    r'(\n(?:[ \t]*(?:#\[[^\n]*\]|//[^\n]*)\n)*'
    r'[ \t]*(?:pub(?:\([a-z]+\))? )?mod (?P<name>tests?|\w+_tests?|' + '|'.join(NAMED) + r')\b)([ \t]*;)?')
PATH = re.compile(r'#\[path = "([^"]+)"\]')

SOLVE = ('differential', 'resultant', 'solve_zero', 'benchmark_systems', 'weight')


def part_of(path):
    """The part that builds the test modules written in `path`, relative to `src/`."""
    if not path.startswith('grobner/'):
        return 'poly' if path.startswith('poly/') else 'base'
    inner = path[len('grobner/'):]
    if inner.startswith(('f4/', 'sigf4/')):
        return 'f4'
    if inner.startswith('external/'):
        return 'base'
    return 'solve' if inner.startswith(SOLVE) else 'poly'


def child_file(match, path):
    """The file that holds a module declared in `path`, or None for one written inline."""
    if not match.group(3):
        return None
    given = PATH.search(match.group(1))
    if given:
        return path.parent / given.group(1)
    home = path.parent if path.name in ('mod.rs', 'lib.rs') else path.with_suffix('')
    nested = home / match.group('name') / 'mod.rs'
    return nested if nested.is_file() else home / (match.group('name') + '.rs')


def owner(match, path, src):
    """The module's part. A declaration goes with the file it names: were the two in different
    parts, each would turn the other off and the tests would run in none."""
    return part_of((child_file(match, path) or path).relative_to(src).as_posix())


def keep_only(part, src):
    """Edits the tree and returns how many modules were kept and how many turned off."""
    kept = off = 0
    for path in sorted(src.rglob('*.rs')):
        text = path.read_text(encoding='utf-8')
        others = [m for m in MODULE.finditer(text) if owner(m, path, src) != part]
        kept += len(MODULE.findall(text)) - len(others)
        off += len(others)
        # Same number of lines, so a compiler error still points at the committed line.
        for match in reversed(others):
            text = text[:match.start()] + '#[cfg(any())]' + text[match.start(1):]
        if others:
            path.write_text(text, encoding='utf-8')
    return kept, off


def main(argv):
    if argv == ['--parts']:
        print(' '.join(PARTS))
        return 0
    if len(argv) != 1 or argv[0] not in PARTS:
        print(f'usage: ci-harness-part.py --parts | {"|".join(PARTS)}', file=sys.stderr)
        return 2
    if os.environ.get('GITHUB_ACTIONS') != 'true':
        print('ci-harness-part: edits src/ in place; runs on a GitHub-hosted runner only',
              file=sys.stderr)
        return 2
    kept, off = keep_only(argv[0], Path('src'))
    print(f'{argv[0]}: kept {kept} test modules, turned off {off}')
    if not kept or not off:
        print('ci-harness-part: nothing to split; is this the repository root?', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
