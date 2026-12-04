"""samples.py FILE...: the lookup's symbols' share of a macOS `sample` file's top-of-stack samples.

Reads the "Sort by top of stack" list. `lookup` sums find_or_insert, local and
View::intern_times (where intern_times and the hint loop inline); `mul` is the Monomial product;
`harness` is the digest and its formatting, which the share excludes in its second column."""
import re
import sys

GROUPS = {
    'find_or_insert': r'MonomialTable.*::find_or_insert',
    'local': r'MonomialTable.*::local::',
    'View::intern_times': r'View\$LT\$.*::intern_times',
    'Monomial mul': r'Monomial\$LT\$_\$GT\$\$GT\$::mul',
}
HARNESS = r'sha256|core3fmt|fmt..Write|Formatter|Display3fmt'

print('| Row | Samples | find_or_insert | local | View::intern_times | Monomial mul | '
      'Lookup together | Lookup, harness excluded |')
print('|---|--:|--:|--:|--:|--:|--:|--:|')
for path in sys.argv[1:]:
    rows, on = [], False
    with open(path) as f:
        for line in f:
            if line.startswith('Sort by top of stack'):
                on = True
                continue
            if on:
                m = re.match(r'\s+(.*\S)\s+(\d+)\s*$', line)
                if not m:
                    if rows:
                        break
                    continue
                rows.append((m.group(1), int(m.group(2))))
    total = sum(n for _, n in rows)
    harness = sum(n for s, n in rows if re.search(HARNESS, s))
    got = {g: sum(n for s, n in rows if re.search(p, s)) for g, p in GROUPS.items()}
    lookup = got['find_or_insert'] + got['local'] + got['View::intern_times']
    name = path.rsplit('/', 1)[-1].removesuffix('.txt')
    cells = ' | '.join(f'{100 * got[g] / total:.1f}%' for g in GROUPS)
    print(f'| {name} | {total} | {cells} | {100 * lookup / total:.1f}% | '
          f'{100 * lookup / (total - harness):.1f}% |')
