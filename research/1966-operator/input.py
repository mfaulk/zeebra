"""Turn the generated Goldilocks catalog into a Rust expression."""
import json
import sys

rounds = sys.argv[1] if len(sys.argv) > 1 else '2'
row, = json.load(sys.stdin)
assert row['id'] == f'poseidon2-rf2-rp{rounds}-s0@goldilocks'
assert int(row['field']['characteristic']) == 2**64 - 2**32 + 1
print('vec![')
for poly in row['equations']:
    print('Poly::new(&[')
    for term in poly:
        c, = term['coefficient']
        powers = list(map(int, term['exponents']))
        assert len(powers) == 9 + int(rounds)
        print(f'(Monomial::new(&{powers}), Gold::new({int(c)})),')
    print(']),')
print(']')
