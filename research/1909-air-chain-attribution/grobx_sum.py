import re, sys
for path in sys.argv[1:]:
    t = open(path).read()
    pick = lambda tag: [dict(re.findall(r"(?<= )([a-z]+)=([0-9.]+)", l)) for l in t.splitlines() if f" {tag} " in l]
    R = pick("round"); T = pick("tails")
    s = lambda k: sum(int(r.get(k, 0)) for r in R)
    print(path.split("/")[-1], "rounds", len(R), "pairs", s("pairs"), "rows", s("rows"), "given", s("given"),
          "entries", s("entries"), "zero", s("zero"), "subtracted", s("subtracted"),
          "maxrows", max(int(r["rows"]) for r in R), "maxcols", max(int(r["columns"]) for r in R),
          "maxdeg", max(int(r["degree"]) for r in R),
          "tails_rounds", len(T), "tails_rows", sum(int(r.get("rows", 0)) for r in T))
