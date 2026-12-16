import json, sys

r = json.loads(sys.stdin.read())
with open(sys.argv[1], "w") as f:
    f.write(",".join(r["variables"]) + "\n" + r["modulus"] + "\n" + ",\n".join(r["generators"]) + "\n")
