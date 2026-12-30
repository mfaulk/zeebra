import sys,glob,re,statistics,collections
d=sys.argv[1]
data=collections.defaultdict(list)
for f in glob.glob(d+'/*.txt'):
    m=re.search(r'([\w-]+)-s(\w+)-r\d',f.split('/')[-1]); field,fl=m.group(1),m.group(2)
    for line in open(f):
        p=[x.strip() for x in line.split('|')]
        if len(p)>7 and p[1].isdigit():
            data[(field,int(p[1]),fl)].append(float(p[4]))
fields=sorted({k[0] for k in data}); ns=sorted({k[1] for k in data}); fls=sorted({k[2] for k in data},key=lambda x:int(x) if x.isdigit() else 0)
for field in fields:
    print(field); print('n  '+'  '.join(f'{x:>6}' for x in fls))
    for n in ns:
        print(f'{n:5} '+'  '.join(f'{statistics.median(data[(field,n,x)]):6.3f}' if (field,n,x) in data else '     -' for x in fls))
