import re,sys,subprocess,os
S=os.path.dirname(os.path.abspath(__file__))
def loop(path,start):
    ins=[]
    for l in open(path):
        m=re.match(r'\s*([0-9a-f]+):\s+(\S+)\s*(.*)',l)
        if m: ins.append((int(m.group(1),16),m.group(2),m.group(3).split('#')[0].split('<')[0].strip()))
    i=[k for k,(a,_,_) in enumerate(ins) if a==start][0]
    out=[]
    for a,op,arg in ins[i:]:
        if op.startswith('j'):
            out.append(f"{op} .Lloop"); break
        out.append(f"{op} {arg}")
    return out
cases=[l.split() for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
for name,f,start,prods in cases:
    body=loop(f"{S}/{f}",int(start,16))
    src=os.path.join(S,'mca',name+'.s')
    open(src,'w').write(".text\n.Lloop:\n"+"\n".join(body)+"\n")
    r=subprocess.run([f"{S}/llvm/bin/llvm-mca","-mtriple=x86_64-unknown-linux-gnu","-mcpu=znver3","-iterations=500","-bottleneck-analysis","-resource-pressure",src],capture_output=True,text=True)
    open(src[:-2]+'.mca','w').write(r.stdout+r.stderr)
    g=lambda k: re.search(k+r':\s+([0-9.]+)',r.stdout)
    it=500; cyc=float(g('Total Cycles').group(1)); ins=float(g('Instructions').group(1)); uops=float(g('Total uOps').group(1))
    print(f"{name:28s} prods/iter={prods} ins/iter={ins/it:.0f} uops/iter={uops/it:.0f} cyc/iter={cyc/it:.2f} RThr={g('Block RThroughput').group(1)} cyc/prod={cyc/it/int(prods):.3f} ins/prod={ins/it/int(prods):.2f}")
