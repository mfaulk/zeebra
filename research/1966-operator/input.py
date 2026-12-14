"""Turn the generated Goldilocks catalog into a Rust expression."""
import json
import sys

row, = json.load(sys.stdin)
assert row['id'] == 'poseidon2-rf2-rp2-s0@goldilocks'
assert int(row['field']['characteristic']) == 2**64 - 2**32 + 1
print('vec![')
for poly in row['equations']:
    print('Poly::new(&[')
    for term in poly:
        c, = term['coefficient']
        powers = list(map(int, term['exponents']))
        assert len(powers) == 11
        print(f'(Monomial::new(&{powers}), Gold::new({int(c)})),')
    print(']),')
print(']')
