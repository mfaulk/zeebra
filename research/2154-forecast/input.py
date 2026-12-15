"""Turn one generated Goldilocks T-PT1 catalog row into a Rust expression."""
import json
import sys

row, = json.load(sys.stdin)
assert int(row['field']['characteristic']) == 2**64 - 2**32 + 1
n = len(row['variables'])
print('vec![')
for poly in row['equations']:
    print('Poly::new(&[')
    for term in poly:
        c, = term['coefficient']
        powers = list(map(int, term['exponents']))
        assert len(powers) == n
        print(f'(Monomial::new(&{powers}), Gold::new({int(c)})),')
    print(']),')
print(']')
