"""Record production attempts and the extra GF(2) retry replay."""
import json
import subprocess
import sys
from pathlib import Path

target = Path(sys.argv[1])
examples = target / "release/examples"


def record(row, *args):
    output = subprocess.check_output(args, text=True, timeout=180)
    print(json.dumps(dict(row=row, output=output.splitlines())), flush=True)


for arm in ("wiedemann", "adaptive"):
    record("powers", examples / "block_krylov_study", "--mode", "stages", "--family",
           "powers", "--field", "zp65537", "--variables", "5", "--route", arm,
           "--repeats", "1")
    for row in ("cyclic-7", "wd-4-8"):
        record(row, examples / "lex_pipeline", "--family", row, "--arm", arm,
               "--budget", "lifted")
record("binary", target / "retry")
