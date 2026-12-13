"""Replay the two M42 shapes. Compare exact snapshots within each shape."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
import permutation_corpus

BASE = "b9f033a6626a6685ec1345466984e3b7c8176008"
PRICES = ("allocation_ns", "stairs_ns", "classification_ns", "closure_ns", "assembly_ns",
          "workspace_bytes", "dense_columns", "audit_ns")


def read(binary, field, rp, seed, d, ref, workers):
    name = f"poseidon2-rf2-rp{rp}-s{seed}"
    record = permutation_corpus.record(name, field, BASE, task="T-PT1")
    with tempfile.TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        catalog = tmp / "catalog.json"
        catalog.write_text(json.dumps([record]))
        run = subprocess.run([binary, "--catalog", catalog, "--id", record["id"],
                              "--task", "lex", "--stages", "--engine", "adaptive",
                              "--workers", "8", "--wiedemann-workers", workers, "--wall-s", "600",
                              "--matrix-side", "100000000", "--live-budget-mb", "8192",
                              "--conversion-mb", "8192", "--conversion-dimension", "40000"],
                             env=dict(os.environ, SNAPSHOT=scratch), text=True, capture_output=True)
        if run.returncode:
            raise RuntimeError((record["id"], run.stderr[-800:], run.stdout[-400:]))
        reply = json.loads(run.stdout)
        if reply["status"] != "complete":
            raise RuntimeError((record["id"], reply.get("error")))
        stats = reply["fglm"]
        if stats["quotient_dimension"] != d:
            raise ValueError((record["id"], stats))
        prices, recs = [], []
        for line in run.stderr.splitlines():
            if line.startswith("REC "):
                recs.append(list(map(int, line.split()[1:])))
            if line.startswith("PRICE "):
                prices.append(dict(zip(PRICES, map(int, line.split()[1:]), strict=True)))
        price, = prices
        result = dict(field=field, seed=seed, digest=record["normalized_input_digest"],
                      lex=reply["basis_sha256"], recurrence=recs,
                      conversion_ns=reply["fglm_ns"] - price["audit_ns"], **stats, **price)
        for key in ("leads", "stairs", "kinds", "pattern"):
            data = (tmp / key).read_bytes()
            base = ref.setdefault(key, data)
            result[key] = hashlib.sha256(data).hexdigest()
            result[key + "_same"] = data == base
            if key == "pattern":
                assert len(data) == d*d
                result["different_cells"] = sum(a != b for a, b in zip(data, base)) if data != base else 0
            if key == "kinds":
                assert len(data) == d and set(data) <= set(b"USD")
                result["kinds_usd"] = [data.count(c) for c in b"USD"]
        return result


if __name__ == "__main__":
    workers = sys.argv[2] if len(sys.argv) > 2 else "16"
    for field, rp, d in [("goldilocks", 2, 2401), ("koalabear", 3, 2187)]:
        ref = {}
        for seed in range(7):
            print(json.dumps(read(sys.argv[1], field, rp, seed, d, ref, workers)), flush=True)
