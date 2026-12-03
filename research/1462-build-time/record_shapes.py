import json, sys, os, collections
root = sys.argv[1]
pairs = collections.defaultdict(set)
def charof(o):
    if "characteristic" in o: return str(o["characteristic"])
    f = o.get("field")
    if isinstance(f, dict) and "characteristic" in f: return str(f["characteristic"])
    return None
def varsof(o):
    for k in ("variables", "n_variables", "num_variables", "nvars"):
        v = o.get(k)
        if isinstance(v, int): return v
        if isinstance(v, list): return len(v)
    return None
def walk(o, path):
    if isinstance(o, dict):
        c, n = charof(o), varsof(o)
        if c and n: pairs[(c, n)].add(path.split("/")[1] if "/" in path else path)
        for v in o.values(): walk(v, path)
    elif isinstance(o, list):
        for v in o: walk(v, path)
for d, _, fs in os.walk(root):
    if "/.git" in d: continue
    for f in fs:
        if not f.endswith((".json", ".jsonl")): continue
        p = os.path.join(d, f)
        try: txt = open(p).read()
        except Exception: continue
        if 'characteristic' not in txt: continue
        try: docs = [json.loads(txt)]
        except Exception:
            docs = []
            for line in txt.splitlines():
                try: docs.append(json.loads(line))
                except Exception: pass
        for doc in docs: walk(doc, os.path.relpath(p, root))
by_p = collections.defaultdict(list)
for (p, n) in pairs: by_p[p].append(n)
for p, ns in sorted(by_p.items(), key=lambda x: (len(x[0]), x[0])): print(p[:22], sorted(ns))
print(len(pairs), "pairs;", sorted({d for v in pairs.values() for d in v})[:40])
