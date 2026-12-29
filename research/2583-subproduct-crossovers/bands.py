import re, sys
rows={};cur=None
for line in open(sys.argv[1]):
    if 'speedup' in line: cur=line.split('(')[0].strip(); rows[cur]={}
    elif line.strip().startswith('n='):
        m=re.findall(r'[\d.]+',line); rows[cur][int(m[0])]=(float(m[1]),float(m[2]))
K,M,G,P='KoalaBear, 32-bit backing','Mersenne-31, 32-bit backing','Goldilocks','2^64 - 59'
spec=[('interp',K,40,64),('interp',M,40,64),('interp',G,28,128),('interp',P,28,128),
      ('eval',K,52,64),('eval',M,52,64),('eval',G,40,128),('eval',P,40,128),
      ('from_zeros',K,48,256),('from_zeros',M,48,256)]
for sw,f,lo,hi in spec:
    d=rows[f+' / '+sw]
    v=[(d[n][0],n) for n in d if lo<n<=hi]; w=[(d[n][1],n) for n in d if lo<n<=hi]
    first=next(n for n in sorted(d) if all(d[m][0]>=1.0 for m in d if m>=n))
    print(f"{sw:10s} {f.split(',')[0]:12s} band ({lo},{hi}]: min med {min(v)[0]:.2f}@{min(v)[1]}  min-of-min {min(w)[0]:.2f}@{min(w)[1]}  at old {d[hi][0]:.2f}  tree>=1.00 for all n>= {first}  med@lo {d[lo][0]:.2f}")
for f in [K,M]:
    d=rows[f+' / from_zeros']; print('from_zeros',f.split(',')[0],'n=43',d[43],'n=33',d[33])
