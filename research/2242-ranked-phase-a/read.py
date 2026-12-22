import json,subprocess,sys,statistics,itertools
CATALOG=sys.argv[5]
ids=sys.argv[1].split(','); workers=sys.argv[2]; reps=int(sys.argv[3]); tag=sys.argv[4]
arms=[('main-off','target/release/examples/m34_matrix','--no-ranked-cascade'),('main-on','target/release/examples/m34_matrix','--ranked-cascade'),('fix-on','./m34_fix','--ranked-cascade')]
out=open(f'reads/{tag}.jsonl','a')
res={}
for i in ids:
    for r in range(reps):
        order=arms[r%3:]+arms[:r%3]
        for name,binp,flag in order:
            p=subprocess.run([binp,'--catalog',CATALOG,'--id',i,'--workers',workers,'--wall-s','900','--engine','adaptive','--stages',flag],capture_output=True,text=True)
            d=json.loads(p.stdout)
            rec=dict(id=i,workers=int(workers),rep=r,arm=name,call_ns=d['call_ns'],elimination_ns=d['stages']['elimination_ns'],band_rows=d['band_rows'],basis_sha256=d['basis_sha256'],status=d['status'])
            out.write(json.dumps(rec)+'\n'); out.flush()
            res.setdefault((i,name),[]).append(rec)
    off=res[(i,'main-off')]
    assert len({x['basis_sha256'] for a in arms for x in res[(i,a[0])]})==1
    line=f"{i} w={workers} off={statistics.median(x['call_ns'] for x in off)/1e9:.3f}s"
    for a in ('main-on','fix-on'):
        ratios=[x['call_ns']/o['call_ns'] for x,o in zip(res[(i,a)],off)]
        line+=f"  {a}: {statistics.median(x['call_ns'] for x in res[(i,a)])/1e9:.3f}s ratio {statistics.median(ratios):.3f} [{min(ratios):.3f},{max(ratios):.3f}] band={res[(i,a)][0]['band_rows']}"
    print(line,flush=True)
