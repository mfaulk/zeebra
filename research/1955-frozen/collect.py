"""Run each census in a fresh process and time a separate solve with tracing off."""
import json
import os
import subprocess
import sys
import tempfile
import time

ROWS = ("cyclic", "air1", "air2", "katsura", "rp3")
SUMMARY = "wall selection update criteria batches added considered reduced updates lcms".split()
GROUPS = {
    "select": "degree considered reduced ordered filtered".split(),
    "update": "degree old added independent actual lost gained internal pending".split(),
}


def run(row, workers, trace):
    env = os.environ.copy()
    env.pop("PAIR_TRACE", None)
    if trace:
        env["PAIR_TRACE"] = "1"
    cmd = ["target/release/examples/frozen", row, str(workers)]
    start = time.monotonic()
    peak = 0
    with tempfile.TemporaryFile(mode="w+") as log:
        with subprocess.Popen(cmd, env=env, stdout=subprocess.PIPE, text=True, stderr=log) as proc:
            try:
                while proc.poll() is None:
                    rss = subprocess.run(["ps", "-o", "rss=", "-p", str(proc.pid)],
                                         capture_output=True, text=True)
                    if rss.returncode and proc.poll() is None:
                        raise RuntimeError(rss.stderr)
                    peak = max(peak, 1024 * int(rss.stdout.strip() or 0))
                    if peak > 30_000_000_000 or time.monotonic() - start > 1300:
                        raise RuntimeError((row, peak, "watchdog"))
                    time.sleep(0.25)
            finally:
                if proc.poll() is None:
                    proc.kill()
            log.seek(0)
            if proc.returncode:
                raise RuntimeError((cmd, proc.returncode, log.read()[-900:]))
            system, basis, *counts = proc.stdout.read().split()
        record = dict(row=row, workers=workers, trace=trace, sampled_rss=peak,
                      system=system, basis=basis, **dict(zip(SUMMARY, map(int, counts), strict=True)))
        events = []
        for line in log:
            tag, *args = line.split()
            if tag in GROUPS:
                fields = GROUPS[tag]
                values = [int(x) if len(x) < 64 else x for x in args]
                events.append(dict(kind=tag, **dict(zip(fields, values, strict=True))))
        assert bool(events) == trace
        return dict(record, events=events)


if __name__ == "__main__":
    team = int(os.environ.get("FROZEN_WORKERS", "8"))
    assert team > 1
    for name in sys.argv[1:] or ROWS:
        assert name in ROWS
        for width, audit in [(team, False), (team, True), (1, True)]:
            print(json.dumps(run(name, width, audit)), flush=True)
