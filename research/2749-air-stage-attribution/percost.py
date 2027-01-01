import json, sys, re, math, statistics as st
S = sys.argv[1]
R = [json.loads(l) for l in open(f'{S}/runs.jsonl')]
med = st.median
def staged(h, w): return [r['reply'] for r in R if r['height']==h and r['workers']==w and r['arm']=='staged']
def gsum(h, e):
    t = open(f'{S}/grobx/h{h}-e{e}-r1.txt').read()
    rows = [dict(re.findall(r'(?<= )([a-z]+)=([0-9.]+)', l)) for l in t.splitlines() if ' round ' in l]
    return sum(int(r['columns']) for r in rows), sum(int(r['entries']) for r in rows)
def stage(h, w, k):
    xs = staged(h, w)
    if k == 'dispatch': return med([x['call_ns']-x['stages']['total_ns'] for x in xs])
    if k in xs[0]['stages']: return med([x['stages'][k] for x in xs])
    return med([x['remainder_stages'][k] for x in xs])
W = 8
ks = ['pairs_ns','symbolic_ns','interreduction_ns','dispatch','elimination_ns','construction_ns','extraction_ns','setup_ns','other_ns','criteria_ns','selection_ns','update_ns']
print('| stage | h1 | h2 | h3 | h4 | share h4 | growth exponent h1->h4 |')
call4 = med([x['call_ns'] for x in staged(4, W)])
for k in ks:
    v = [stage(h, W, k)/1e6 for h in (1,2,3,4)]
    print(f"| {k} | " + ' | '.join(f'{x:.1f}' for x in v) + f" | {100*v[3]*1e6/call4:.0f}% | {math.log(v[3]/v[0])/math.log(4):.2f} |")
print()
print('| per-unit (8 workers) | h1 | h2 | h3 | h4 |')
def c(h, k): return staged(h, 1)[0]['counters'][k]
rows = [
 ('symbolic ns / column', lambda h: stage(h,W,'symbolic_ns')/c(h,'total_columns')),
 ('symbolic ns / enqueued monomial', lambda h: stage(h,W,'symbolic_ns')/c(h,'monomials_enqueued')),
 ('divisor scan steps / query', lambda h: c(h,'divisor_scan_steps')/c(h,'divisor_queries')),
 ('pair stage ns / candidate visited', lambda h: stage(h,W,'pairs_ns')/c(h,'pair_candidates')),
 ('pair candidates / pair inserted', lambda h: c(h,'pair_candidates')/c(h,'pairs_inserted')),
 ('construction ns / initial nonzero', lambda h: stage(h,W,'construction_ns')/c(h,'initial_nonzeros')),
 ('elimination ns / coefficient product', lambda h: stage(h,W,'elimination_ns')/c(h,'coefficient_products')),
 ('extraction ns / inserted term', lambda h: stage(h,W,'extraction_ns')/c(h,'inserted_terms')),
 ('dispatch ns / input term', lambda h: stage(h,W,'dispatch')/(129929*h)),
 ('Zeebra columns / grobx plain columns', lambda h: c(h,'total_columns')/gsum(h,0)[0]),
 ('Zeebra nonzeros / grobx plain entries', lambda h: c(h,'initial_nonzeros')/gsum(h,0)[1]),
 ('Zeebra call ns / column', lambda h: med([x['call_ns'] for x in staged(h,W)])/c(h,'total_columns')),
 ('grobx plain ns / column', lambda h: med([float(r['probe']['secs'])*1e9 for r in R if r['height']==h and r['workers']==W and r['arm']=='grobx-plain'])/gsum(h,0)[0]),
]
for name, f in rows:
    print(f'| {name} | ' + ' | '.join(f'{f(h):.2f}' for h in (1,2,3,4)) + ' |')
print('grobx columns/entries', [gsum(h,0) for h in (1,2,3,4)])
