"""Compile just the laptop rows, with identical variable and generator order."""
import json
import sys

fields = {2130706433: 'KoalaBear', 18446744069414584321: 'Gold', 18446744073709551557: 'Wide'}
print('match name.as_str() {')
for row in json.load(sys.stdin):
    n = len(row['variables'])
    field = fields[int(row['field']['characteristic'])]
    print(f'"{row["id"]}" => run::<{n}, {field}>(&name, fast, vec![')
    for equation in row['equations']:
        print('Poly::new(&[')
        for term in equation:
            powers = list(map(int, term['exponents']))
            assert len(powers) == n
            c, = term['coefficient']
            print(f'(Monomial::new(&{powers}), {field}::new({int(c)})),')
        print(']),')
    print(']),')
print('_ => panic!("unexpected input"), }')
