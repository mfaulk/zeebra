"""Interleaved main/branch timings of m34_matrix --engine adaptive. Appends JSON lines."""
import json, subprocess, sys, random
M = "/private/tmp/claude-501/zb-1918-meas"
BIN = "/private/tmp/claude-501/zb-1918-bin"
ARMS = {
    "main": [f"{BIN}/main/m34_matrix"],
    "branch": [f"{BIN}/branch2/m34_matrix", "--keep-unreached"],
}
plan = json.loads(sys.argv[1])  # [[id, workers, reps, [extra flags]], ...]
out = open(sys.argv[2], "a")
random.seed(1918)
for rep in range(max(p[2] for p in plan)):
    for row_id, w, reps, extra in plan:
        if rep >= reps:
            continue
        arms = list(ARMS)
        if rep % 2:
            arms.reverse()
        for arm in arms:
            cmd = ARMS[arm][:1] + ["--catalog", f"{M}/catalog.json", "--id", row_id,
                   "--engine", "adaptive", "--workers", str(w)] + extra + ARMS[arm][1:]
            r = subprocess.run(cmd, capture_output=True, text=True)
            line = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else "{}"
            try:
                d = json.loads(line)
            except Exception:
                d = {}
            rec = {"arm": arm, "id": row_id, "workers": w, "rep": rep, "extra": extra,
                   "call_ns": d.get("call_ns"), "basis_sha256": d.get("basis_sha256"),
                   "route": d.get("route"), "rc": r.returncode, "cmd": " ".join(cmd)}
            out.write(json.dumps(rec) + "\n"); out.flush()
            print(arm, row_id, w, rep, rec["call_ns"], (rec["basis_sha256"] or "")[:12], flush=True)
