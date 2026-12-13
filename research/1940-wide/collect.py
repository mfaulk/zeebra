"""Run from the instrumented copy. Watch the whole child, including AIR import."""
import json
import os
import subprocess
import tempfile
import time

FIELDS = {
    "query": "total high blind cached scan indexed entered visited",
    "clock": "lookup intern ordering symbolic",
    "memory": "entries table work columns handles rows terms syzygies trie queue inputs metadata positions basis row_count pending",
    "pairs": "visited singular created product koszul zero rewrite duplicate pushed targets",
    "time": "wall symbolic elimination selection criteria pairs update extraction setup",
}


def run(details):
    env = os.environ.copy()
    env.pop("DETAILS", None)
    if details:
        env["DETAILS"] = "1"
    peak = 0
    start = time.monotonic()
    with tempfile.TemporaryFile(mode="w+") as log:
        with subprocess.Popen(["target/release/examples/wide"], stdout=log, env=env) as child:
            try:
                while child.poll() is None:
                    rss = subprocess.run(["ps", "-o", "rss=", "-p", str(child.pid)],
                                         capture_output=True, text=True)
                    if rss.returncode and child.poll() is None:
                        raise RuntimeError(rss.stderr)
                    peak = max(peak, int(rss.stdout.strip() or 0) * 1024)
                    if peak > 8_000_000_000 or time.monotonic() - start > 120:
                        raise RuntimeError("watchdog limit")
                    time.sleep(0.1)
            finally:
                if child.poll() is None:
                    child.kill()
            if child.returncode:
                raise RuntimeError(child.returncode)
        log.seek(0)
        result = dict(details=details, sampled_rss=peak, batches={})
        for line in log:
            key, *values = line.split()
            if key == "stop":
                result[key] = " ".join(values)
                continue
            dest = result
            if key in ("query", "clock", "memory"):
                dest = result["batches"].setdefault(values.pop(0), {})
            fields = FIELDS[key].split()
            assert len(fields) == len(values) and key not in dest
            dest[key] = dict(zip(fields, map(int, values)))
        return result


if __name__ == "__main__":
    for details in (True, False, False, False):
        print(json.dumps(run(details)), flush=True)
