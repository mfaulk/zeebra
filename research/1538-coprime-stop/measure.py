#!/usr/bin/env python3
"""#1538: products and dev timings, switch off against on, interleaved, one worker."""
import json, subprocess, sys

B = sys.argv[1]
OUT = sys.argv[2]
REPEAT = int(sys.argv[3]) if len(sys.argv) > 3 else 3
ROWS = [
    ("planted 10x20", "gf32003", "mq-dense-10-s1", ["--generate", "--m", "20"]),
    ("planted 11x22", "gf32003", "mq-dense-11-s1", ["--generate", "--m", "22"]),
    ("planted 12x24", "gf32003", "mq-dense-12-s1", ["--generate", "--m", "24"]),
    ("planted 12x24", "gf31", "mq-dense-12-s1", ["--generate", "--m", "24"]),
    ("planted 13x26", "gf32003", "mq-dense-13-s1", ["--generate", "--m", "26"]),
    ("planted 14x28", "gf32003", "mq-dense-14-s1", ["--generate", "--m", "28"]),
    ("planted 15x30", "gf32003", "mq-dense-15-s1", ["--generate", "--m", "30"]),
    ("planted 16x29", "gf31", "mq-dense-16-s1", ["--generate", "--m", "29"]),
    ("katsura-9", "gf32003", "katsura-9", ["--generate"]),
    ("katsura-10", "gf32003", "katsura-10", ["--generate"]),
    ("eco-10", "gf32003", "eco-10", ["--generate"]),
    ("eco-11", "gf32003", "eco-11", ["--generate"]),
    ("square dense 10x10", "gf32003", "mq-dense-10-s1", ["--generate", "--m", "10"]),
    ("square dense 11x11", "gf32003", "mq-dense-11-s1", ["--generate", "--m", "11"]),
]


def run(field, name, argv, on):
    cmd = [B, "--field", field, "--name", name, "--engine", "sigf4", "--id-terms",
           "--digest-only", "--workers", "1", *argv] + (["--coprime-stop"] if on else [])
    done = subprocess.run(cmd, capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(" ".join(cmd) + "\n" + done.stderr)
    return json.loads(done.stdout)


rows = [r for r in ROWS if len(sys.argv) <= 4 or sys.argv[4] in f"{r[0]}@{r[1]}"]
with open(OUT, "a") as out:
    for label, field, name, argv in rows:
        for k in range(REPEAT):
            for on in (False, True) if k % 2 == 0 else (True, False):
                r = run(field, name, argv, on)
                r["row"], r["field_label"], r["on"], r["rep"] = label, field, on, k
                out.write(json.dumps(r) + "\n")
                out.flush()
        print(label, field, "done", flush=True)
