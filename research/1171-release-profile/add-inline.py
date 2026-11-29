#!/usr/bin/env python3
"""The `#[inline]` experiment of #1171: annotate every function with a body under src/fields/.

    add-inline.py <source-dir>        edits an extracted tree in place; prints the count per file

Not for the repository checkout: this is the blunt version of the change, made to measure whether
cross-CGU inlining of field arithmetic is what a non-fat profile loses. #1173 would annotate only
the functions the measurement implicates.
"""
import re
import sys
from pathlib import Path

FN = re.compile(r'^(\s*)(pub(\([a-z ]+\))? )?(const )?(unsafe )?fn \w+')
total = 0
for path in sorted(Path(sys.argv[1], 'src/fields').glob('*.rs')):
    lines = path.read_text().split('\n')
    out, added = [], 0
    for i, line in enumerate(lines):
        m = FN.match(line)
        if m:
            # A prototype (trait method without a body) ends in `;` before any `{`.
            j, body = i, False
            while j < len(lines):
                if '{' in lines[j]:
                    body = True
                    break
                if lines[j].rstrip().endswith(';'):
                    break
                j += 1
            k = len(out) - 1
            attributes = []
            while k >= 0 and (out[k].strip().startswith('#[') or out[k].strip().startswith('///')):
                attributes.append(out[k])
                k -= 1
            skip = any('inline' in a or '#[test]' in a or 'target_feature' in a for a in attributes)
            if body and not skip:
                out.append(f'{m.group(1)}#[inline]')
                added += 1
        out.append(line)
    path.write_text('\n'.join(out))
    total += added
    print(f'{path.name}: {added}')
print(f'total: {total}')
