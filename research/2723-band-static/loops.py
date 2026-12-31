import re,sys
lines=open(sys.argv[1]).read().splitlines()
ins=[]
for l in lines:
    m=re.match(r'\s*([0-9a-f]+):\s+(\S+)\s*(.*)',l)
    if m: ins.append((int(m.group(1),16),m.group(2),m.group(3)))
addr={a:i for i,(a,_,_) in enumerate(ins)}
for i,(a,op,arg) in enumerate(ins):
    if op.startswith('j'):
        m=re.match(r'0x([0-9a-f]+)',arg)
        if m:
            t=int(m.group(1),16)
            if t<=a and t in addr:
                body=ins[addr[t]:i+1]
                if len(body)<=60 and any(o.startswith('v') for _,o,_ in body):
                    print(f"LOOP {t:x}-{a:x} n={len(body)}")
                    for b in body: print(f"  {b[1]} {b[2]}")
