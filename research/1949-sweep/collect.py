"""Run the private m34 probe outside the checkout. Retain no fixture text."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import campaign_record
from research_records import sha256_file

PIN = "f18c2db3a288f20f63f752b44e0171cf1cb86163"
HASHES = {7: "1e55fd15f4828367ec0a3006958f01c369a27326a1ed481b14549e957dc40d2e",
          8: "f11f9261cb03e4ff8e3e6c8c8381679478aff1ec436047b0da428263feffe646"}
ARMS = {"off": ["--no-lane16"], "never": ["--lane16", "--lane16-min-reuse", "4294967295"],
        "default": [], "pack": ["--interreduction-lane"],
        "gate": ["--interreduction-lane", "--interreduction-min-column-entries", "512"]}


def noon():
    # benchmark_systems::noon, with the generator's coefficients reduced in the field.
    xs = [f"x{i}" for i in range(1, 8)]
    polys = ["+".join([f"10*{x}*{y}^2" for y in xs if x != y] + [f"31992*{x}", "10"]) for x in xs]
    row = dict(name="noon-7", field="gf32003", modulus=32003, variables=xs, generators=polys)
    row["digest"] = campaign_record.contract_digest(row)
    return campaign_record.record(row, "sig_f4_study", "14e690d80c53288e58021b403bec2caedeef2f44")


def minrank(q):
    source = Path("gamba") / f"minrank_d_3_p_2_q_{q}_r_2-15.txt"
    assert sha256_file(source) == HASHES[q]
    return campaign_record.gamba_record(source.read_bytes(), source.name, PIN)


def attempt(row, arm, count):
    cmd = ["work/target/release/examples/m34_matrix", "--catalog", "input.json",
           "--id", row["id"], "--engine", "sig", "--workers", "1", "--stages",
           "--wall-s", "600", "--memory-ceiling", "18G", *ARMS[arm]]
    env = os.environ.copy()
    env.pop("COUNT", None)
    if count:
        env["COUNT"] = "1"
    proc = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=720)
    if proc.returncode:
        raise RuntimeError(proc.stderr[-500:])
    reply = json.loads(proc.stdout)
    assert reply["status"] == "complete", reply.get("error")
    log = [line.split() for line in proc.stderr.splitlines()]
    work = [list(map(int, a[1:])) for a in log if a and a[0] == "WORK"]
    [packed] = [int(a[1]) for a in log if a and a[0] == "SWEEP"]
    [alloc] = [list(map(int, a[1:])) for a in log if a and a[0] == "ALLOC"]
    c = reply["counters"]
    result = dict(row=row["id"], arm=arm, counted=count, work=work, allocations=alloc,
                  packed=packed, digest=reply["basis_sha256"], call_ns=reply["call_ns"],
                  batches=reply["lane_batches"])
    for name in ("products", "nonzeros", "columns", "rows", "ns"):
        result[name] = c["interreduction_" + name]
    return result


def collect(row, arms, repeats, count):
    Path("input.json").write_text(json.dumps([row]))
    for rep in range(repeats):
        offset = rep % len(arms)
        for arm in arms[offset:] + arms[:offset]:
            print(json.dumps(attempt(row, arm, count)), flush=True)


if __name__ == "__main__":
    collect(noon(), list(ARMS), 5, True)
    collect(noon(), list(ARMS), 15, False)
    for q in HASHES:
        collect(minrank(q), ["default", "gate"], 1, False)
