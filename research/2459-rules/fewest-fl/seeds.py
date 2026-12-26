import json,subprocess,sys,concurrent.futures as cf,os
R='/buildcache/cargo-target/zeebra-2459/research/release/examples'
names=[f'mq-random-10-s{s}' for s in range(1,25)]+[f'mq-random-11-s{s}' for s in range(1,7)]
def gen(name):
    g=json.loads(subprocess.run([R+'/sig_f4_study','--generate','--engine','f4','--field','m31','--name',name,'--input-only'],capture_output=True,text=True,check=True).stdout)
    ms=name+'.ms'
    open(ms,'w').write(','.join(g['variables'])+'\n'+g['modulus']+'\n'+',\n'.join(g['generators'])+'\n')
    json.dump(g,open(name+'.gen.json','w'))
    return ms
def run(a):
    k,(name,flag)=a
    ms=name+'.ms'
    if not os.path.exists(ms): gen(name)
    out=f"{name}{flag or '--off'}.json"
    r=subprocess.run(['taskset','-c',str(8+k%16),R+'/small_prime_work','--field','m31','--input',ms]+([flag] if flag else []),capture_output=True,text=True)
    open(out,'w').write(r.stdout or json.dumps({'error':r.stderr[-300:]}))
    return out
for n in names: gen(n)
jobs=[(n,f) for n in names for f in ('','--dense-quadratic')]
with cf.ThreadPoolExecutor(16) as ex:
    for o in ex.map(run, enumerate(jobs)): print(o,flush=True)
