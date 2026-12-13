"""Collect counts only, with paired basis and product checks."""
import json
import os
from pathlib import Path
import subprocess
import sys

binary = Path(sys.argv[1]).resolve()
samples = Path(__file__).resolve().parents[1] / "1572-sparse-arm-screen"
for name in ("eco-13", "katsura-12"):
    data = subprocess.check_output([binary], env=dict(os.environ, SAMPLE=str(samples / (name + ".sample"))))
    pivots, applications, width, products = map(int, data.split())
    print(json.dumps(dict(row=name, field="m31", pivots=pivots, applications=applications,
                          width=width, products=products)), flush=True)

for name in ("mq-12", "katsura-12", "eco-13", "h-13"):
    cmd = [binary, "--field", "babybear", "--row", name, "--workers", "1"]
    base, shared = [json.loads(subprocess.check_output(cmd + flags))
                    for flags in ([], ["--shared-lane-reducers"])]
    for key in ("basis_sha256", "coefficient_products", "batches", "lane_batches", "targets"):
        if base[key] != shared[key]:
            raise ValueError((name, key))
    x, y, z = base["sparse_products"]
    own, narrow, wide = shared["sparse_products"]
    if y or z or x != own + narrow + wide:
        raise ValueError((name, "different sparse work"))
    print(json.dumps(dict(row=name, field="babybear", basis=base["basis_sha256"],
                          batches=base["batches"], lane_batches=base["lane_batches"],
                          total=base["coefficient_products"], products=x, own=own, narrow=narrow, wide=wide,
                          peak=[r["heap_peak_bytes"] for r in (base, shared)])), flush=True)
