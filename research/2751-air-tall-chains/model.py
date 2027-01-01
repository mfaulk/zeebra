"""#2751: fit heights 1-4, predict 5-8. python3 model.py <scratch> > predictions.json"""
import json, sys, math, statistics as st
S = sys.argv[1]
R = [json.loads(l) for l in open(f'{S}/runs.jsonl')]
M = [json.loads(l) for l in open(f'{S}/mem.jsonl') if json.loads(l)['height'] <= 4]
H = (1, 2, 3, 4); P = (5, 6, 7, 8)
def staged(h, w): return [r['reply'] for r in R if r['height']==h and r['workers']==w and r['arm']=='staged']
def powfit(xs, ys):  # least squares on logs
    lx = [math.log(x) for x in xs]; ly = [math.log(y) for y in ys]
    mx, my = st.mean(lx), st.mean(ly)
    b = sum((a-mx)*(c-my) for a, c in zip(lx, ly)) / sum((a-mx)**2 for a in lx)
    return math.exp(my - b*mx), b
def polyfit(xs, ys, deg):  # exact small least squares via normal equations
    import itertools
    n = deg + 1
    A = [[sum(x**(i+j) for x in xs) for j in range(n)] for i in range(n)]
    y = [sum(yv * x**i for x, yv in zip(xs, ys)) for i in range(n)]
    for i in range(n):  # gaussian elimination
        p = A[i][i]
        for j in range(i+1, n):
            f = A[j][i]/p
            A[j] = [a - f*b for a, b in zip(A[j], A[i])]; y[j] -= f*y[i]
    c = [0]*n
    for i in reversed(range(n)):
        c[i] = (y[i] - sum(A[i][j]*c[j] for j in range(i+1, n)))/A[i][i]
    return c
ev = lambda c, x: sum(ci * x**i for i, ci in enumerate(c))
out = {'fit_heights': list(H), 'predict_heights': list(P)}
# call time: sum of per-stage power laws fitted on h2-h4 (h1 is dominated by fixed costs)
for w in (1, 8):
    parts = {}
    def stage_vals(k):
        vals = []
        for h in H:
            xs = staged(h, w)
            if k == 'dispatch': vals.append(st.median([x['call_ns']-x['stages']['total_ns'] for x in xs]))
            elif k in xs[0]['stages']: vals.append(st.median([x['stages'][k] for x in xs]))
            else: vals.append(st.median([x['remainder_stages'][k] for x in xs]))
        return vals
    ks = ['pairs_ns','symbolic_ns','interreduction_ns','dispatch','elimination_ns','construction_ns','extraction_ns','setup_ns','other_ns','criteria_ns','selection_ns','update_ns']
    pred = {h: 0.0 for h in P}; fits = {}
    for k in ks:
        v = stage_vals(k); a, b = powfit(H[1:], v[1:]); fits[k] = round(b, 3)
        for h in P: pred[h] += a * h**b
    # whole-call power law as a cross-check
    calls = [st.median([x['call_ns'] for x in staged(h, w)]) for h in H]
    a, b = powfit(H[1:], calls[1:])
    out[f'call_ms_w{w}'] = {h: round(pred[h]/1e6, 1) for h in P}
    out[f'call_ms_w{w}_single_power'] = {h: round(a*h**b/1e6, 1) for h in P}
    out[f'stage_exponents_w{w}'] = fits
# counts: exact polynomials in h where the data are (checked on 1-4)
c1 = lambda k: [staged(h, 1)[0]['counters'][k] for h in H]
for k, deg in [('batches',1),('total_columns',1),('initial_nonzeros',1),('pair_candidates',2),('divisor_scan_steps',2),('max_matrix_columns',1)]:
    c = polyfit(H, c1(k), deg)
    resid = max(abs(ev(c, h) - v) for h, v in zip(H, c1(k)))
    out[k] = {'fit': [round(x, 3) for x in c], 'max_residual_on_fit': round(resid, 1), 'pred': {h: round(ev(c, h)) for h in P}}
# memory (bytes): input footprint before the call, and the call's increment above it
mh = lambda key: [st.median([m[key] for m in M if m['height']==h]) for h in H]
inp = mh('footprint_before'); inc = [p - b for p, b in zip(mh('footprint_peak'), inp)]
ci = polyfit(H, inp, 2); a, b = powfit(H, inc)
out['input_footprint_gb'] = {h: round(ev(ci, h)/1e9, 2) for h in P}
out['call_increment_mb'] = {h: round(a*h**b/1e6) for h in P}; out['call_increment_exponent'] = round(b, 3)
# the harness's catalog-parse peak (m34_matrix --route-only), for the bench's view
route = [st.median([r['max_rss'] for r in R if r['height']==h and r['arm']=='route']) for h in H]
cr = polyfit(H, route, 2); a2, b2 = powfit(H, route)
out['harness_peak_gb'] = {h: round(ev(cr, h)/1e9, 1) for h in P}
out['harness_peak_gb_power'] = {h: round(a2*h**b2/1e9, 1) for h in P}
print(json.dumps(out, indent=1))
