"""Module graph of src/, outside tests and comments. Root: argv[1]."""
import os, re, sys, collections
root = os.path.join(sys.argv[1], "src")
GROB = {"grobner"}

def strip(s):
    s = re.sub(r"/\*.*?\*/", "", s, flags=re.S)
    s = re.sub(r"//[^\n]*", "", s)
    # drop `#[cfg(test)] item { ... }` and `#[cfg(test)] item;`
    out, i = [], 0
    for m in iter(lambda: re.compile(r"#\[cfg\((?:test|all\(test[^\]]*)\)\]").search(s, i), None):
        out.append(s[i:m.start()])
        j = m.end(); depth = 0
        while j < len(s):
            if s[j] == "{": depth += 1
            elif s[j] == "}":
                depth -= 1
                if depth == 0: j += 1; break
            elif s[j] == ";" and depth == 0: j += 1; break
            j += 1
        i = j
    out.append(s[i:])
    return "".join(out)

def paths(tree, prefix):
    """Expand a use tree."""
    tree = tree.strip()
    m = re.match(r"^([\w:]*?)(?:::)?\{(.*)\}$", tree, re.S)
    if m:
        depth, cur, parts = 0, "", []
        for ch in m[2]:
            if ch == "{": depth += 1
            if ch == "}": depth -= 1
            if ch == "," and depth == 0: parts.append(cur); cur = ""
            else: cur += ch
        parts.append(cur)
        for p in parts:
            if p.strip(): yield from paths(p, prefix + [x for x in m[1].split("::") if x])
    else:
        yield prefix + [x.strip() for x in re.sub(r"\s+as\s+\w+", "", tree).split("::") if x.strip()]

files = {}
for d, _, fs in os.walk(root):
    for f in fs:
        if not f.endswith(".rs"): continue
        p = os.path.join(d, f); rel = os.path.relpath(p, root)
        parts = rel[:-3].split("/")
        if "tests" in parts or parts[-1] in ("tests", "test_support") or parts[0] == "bin" : continue
        if parts[-1] in ("mod", "lib"): parts = parts[:-1]
        files[rel] = (parts, strip(open(p).read()), open(p).read().count("\n"))

# re-exports: name -> module path, for the crate root, poly, fields, fft, grobner
reexport = {}
for rel, (mod, src, _) in files.items():
    if rel == "lib.rs" or rel.endswith("mod.rs"):
        for m in re.finditer(r"\bpub(?:\(crate\))? use ([^;]+);", src):
            for p in paths(m[1], []):
                if p and p[0] == "crate": full = p[1:]
                elif p and p[0] == "self": full = mod + p[1:]
                else: full = mod + p
                reexport.setdefault((tuple(mod), p[-1]), full)

names = {tuple(v[0]) for v in files.values()}
def resolve(path, hops=0):
    """Deepest module of a crate-relative path, following re-exports."""
    if hops > 6: return path[:1]
    for k in range(len(path)):
        mod, name = tuple(path[:k]), path[k]
        if tuple(path[: k + 1]) in names: continue
        if (mod, name) in reexport:
            return resolve(reexport[(mod, name)] + path[k + 1 :], hops + 1)
        return list(mod)
    return list(path)

def group(mod):
    if not mod: return "(root)"
    return "grobner::" + mod[1] if mod[0] == "grobner" and len(mod) > 1 else mod[0]

edges, where, lines = collections.Counter(), collections.defaultdict(list), collections.Counter()
for rel, (mod, src, n) in files.items():
    me = group(mod); lines[me] += n
    refs = []
    for m in re.finditer(r"\buse ([^;]+);", src):
        refs += list(paths(m[1], []))
    body = re.sub(r"\buse [^;]+;", "", src)
    refs += [m[0].split("::") for m in re.finditer(r"\b(?:crate|super)(?:::\w+)+", body)]
    for p in refs:
        if p[0] == "crate": full = p[1:]
        elif p[0] == "super":
            k = 0
            while k < len(p) and p[k] == "super": k += 1
            full = mod[: len(mod) - k] + p[k:]
        else: continue
        if not full or full == ["*"]: continue
        g = group(resolve([x for x in full if x not in ("*", "self")]))
        if g != me: edges[me, g] += 1; where[me, g].append(rel + " " + "::".join(p))

if len(sys.argv) > 3:
    for w in sorted(where[sys.argv[2], sys.argv[3]]): print(w)
    sys.exit()
for g, n in lines.most_common(): print(f"{n:7} {g:28} ->", ", ".join(f"{b}:{c}" for (a, b), c in sorted(edges.items()) if a == g))
