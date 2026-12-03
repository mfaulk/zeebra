"""Crate-private names one layer uses from another. argv: worktree. A text match by
name: common names match by chance, so this is an estimate and not a bound."""
import os, re, sys, collections
root = os.path.join(sys.argv[1], "src")
CORE = ("fields", "integers", "fft", "poly", "linalg", "util", "rings")
HARNESS = ("grobner/external", "grobner/differential", "grobner/record", "grobner/benchmark_systems", "grobner/f4/matrix_corpus", "grobner/sigf4/corpus", "bin")
def layer(rel):
    if rel.startswith(HARNESS): return "harness"
    if rel.startswith("grobner"): return "engine"
    if rel.startswith(CORE) or rel in ("identities.rs", "left_scalar_mul.rs"): return "core"
    return "other"
decl, text = collections.defaultdict(dict), collections.defaultdict(str)
for d, _, fs in os.walk(root):
    for f in fs:
        if not f.endswith(".rs"): continue
        p = os.path.join(d, f); rel = os.path.relpath(p, root)
        s = re.sub(r"//[^\n]*", "", open(p).read())
        is_test = "/tests" in rel or "test" in f
        L = layer(rel)
        if not is_test:
            s = s.split("#[cfg(test)]\nmod tests {")[0]
            for m in re.finditer(r"pub\((?:crate|in [^)]*)\)\s+(?:const\s+|unsafe\s+|async\s+)*(fn|struct|enum|trait|type|const|static|mod)\s+(\w+)", s):
                decl[L][m[2]] = (m[1], rel)
            text[L] += s
for a, b in (("engine", "core"), ("harness", "core"), ("harness", "engine")):
    hits = {n: v for n, v in decl[b].items() if len(n) > 3 and re.search(r"\b%s\b" % n, text[a]) and n not in ("new", "from", "terms", "push", "clear", "len", "iter")}
    print(f"{a} -> {b}: {len(hits)} of {len(decl[b])} crate-private names appear")
    for n, (k, r) in sorted(hits.items(), key=lambda x: x[1][1]): print("   ", k, n, r)
