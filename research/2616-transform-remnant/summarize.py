import sys,glob,re,statistics,collections
d=sys.argv[1]; data=collections.defaultdict(list)
for f in glob.glob(d+'/*-r*.txt'):
    b,field=re.match(r'(base|new)-([\w-]+)-r\d',f.split('/')[-1]).groups()
    for line in open(f):
        p=[x.strip() for x in line.split('|')]
        if len(p)>7 and p[1].isdigit(): data[(field,int(p[1]),b,'i')].append(float(p[4])); data[(field,int(p[1]),b,'e')].append(float(p[7]))
med=lambda k: statistics.median(data[k])
for field in ['bn254','bls12-381','pallas','goldilocks']:
    ns=sorted({k[1] for k in data if k[0]==field})
    if not ns: continue
    print(f'\n{field}\n| n | interp base | interp new | gate | eval base | eval new | gate |\n|---:|---:|---:|---:|---:|---:|---:|')
    for n in ns:
        row=[]
        for e in 'ie':
            b,nw=med((field,n,'base',e)),med((field,n,'new',e)); row+= [f'{b:.3f}',f'{nw:.3f}',f'{max(1,b)/nw:.3f}']
        print(f'| {n} | '+' | '.join(row)+' |')
