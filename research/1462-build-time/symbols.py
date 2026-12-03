#!/usr/bin/env python3
"""symagg.py <nm -S --size-sort text rows: size name> [top]: text bytes by generic-erased name, N, field, module."""
import re, collections, subprocess, sys
rows = [l.split() for l in open(sys.argv[1])]
dem = subprocess.run(['c++filt'], input="\n".join(r[1] for r in rows), capture_output=True, text=True).stdout.split("\n")


def strip(d):
    out = []
    depth = 0
    for ch in d:
        if ch == '<':
            depth += 1
        elif ch == '>':
            depth -= 1
        elif depth == 0:
            out.append(ch)
    return ''.join(out)


agg = collections.defaultdict(lambda: [0, 0])
tot = 0
byN = collections.Counter()
byF = collections.Counter()
mod = collections.Counter()
fields = ['Zp2147483647', 'Zp18446744073709551557', 'Zp32003', 'Zp31', 'BabyBear', 'KoalaBear', 'Bn254', 'Bls12_381',
          'PrimeFieldElement32', 'PrimeFieldElement64', 'MontgomeryPrime', 'Zp2']
for r, d in zip(rows, dem):
    s = int(r[0], 16)
    tot += s
    d2 = re.sub(r'\[[0-9a-f]+\]', '', d)
    k = strip(d2)
    agg[k][0] += s
    agg[k][1] += 1
    m = re.search(r'(\d+): usize', d2)
    byN[m.group(1) if m else '-'] += s
    f = [x for x in fields if x in d2]
    byF[f[0] if f else '-'] += s
    m = re.search(r'zeebra::(\w+)::(\w+)', d2)
    mod[m.group(0) if m else 'std/other'] += s
print(f"text symbols total {tot/1e6:.1f} MB; {len(rows)} symbols; {len(agg)} distinct after erasing generics")
top = int(sys.argv[2]) if len(sys.argv) > 2 else 15
for k, (s, c) in sorted(agg.items(), key=lambda x: -x[1][0])[:top]:
    print(f"{s/1e6:7.2f} MB {c:5d} copies  {k[:100]}")
print("by N:", [(k, round(v / 1e6, 1)) for k, v in sorted(byN.items(), key=lambda x: -x[1])][:30])
print("by field:", [(k, round(v / 1e6, 1)) for k, v in byF.most_common()])
print("by module:", [(k, round(v / 1e6, 1)) for k, v in mod.most_common(12)])
