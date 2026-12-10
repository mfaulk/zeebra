#!/usr/bin/env python3
"""#1827: a Singular script counting a `corpus-instance-v1` row's base-field points.

    singular_check.py ROW.json [frobenius] > row.sing

Grevlex `std` and `vdim`; `fglm` to lex with the first variable last, so the first element is the
eliminant f in it; then deg gcd(f, x^p - x) by square-and-multiply modulo f. With `frobenius`, the
same for x^(p^2) and x^(p^3).
"""
import json
import sys

r = json.load(open(sys.argv[1]))[0]
p = r['field']['characteristic']
vs = r['variables']
polys = []
for eq in r['equations']:
    terms = []
    for t in eq:
        mon = '*'.join(f'{v}^{e}' for v, e in zip(vs, t['exponents']) if e)
        terms.append(t['coefficient'][0] + ('*' + mon if mon else ''))
    polys.append('+'.join(terms))
x = vs[0]
print(f'ring r = {p}, ({",".join(vs)}), dp;')
print('option(redSB);')
print('ideal I = ' + ',\n'.join(polys) + ';')
print('ideal G = std(I);')
print('print("vdim " + string(vdim(G)));')
print(f'ring s = {p}, ({",".join(reversed(vs))}), lp;')
print('ideal L = fglm(r, G);')
print('poly f = L[1];')
print('print("eliminant degree " + string(deg(f)));')
print(f'ring u = {p}, ({x}), dp;')
print('poly f = imap(s, f);')
print('ideal F = std(f);')
print(f'bigint e = {p}; poly acc = 1; poly b = reduce({x}, F);')
print('while (e > 0) { if (e mod 2 == 1) { acc = reduce(acc*b, F); } b = reduce(b*b, F); e = e div 2; }')
print(f'poly g = gcd(f, acc - {x});')
print('print("base-field roots of eliminant " + string(deg(g)));')
if len(sys.argv) > 2 and sys.argv[2] == 'frobenius':
    print('poly fr = acc; int d; poly a2; poly b2;')
    print('for (d = 2; d <= 3; d++) {')
    print(f'  e = {p}; a2 = 1; b2 = fr;')
    print('  while (e > 0) { if (e mod 2 == 1) { a2 = reduce(a2*b2, F); } b2 = reduce(b2*b2, F); e = e div 2; }')
    print(f'  fr = a2; print("roots over GF(p^" + string(d) + ") " + string(deg(gcd(f, fr - {x}))));')
    print('}')
print('quit;')
