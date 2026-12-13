"""Run each input in fresh processes. Keep counts, discard instrumented clocks."""
import json
import subprocess

FIELDS = ("degree prior current pairs queued selected known seeds reducers unchanged "
          "clean stable reachable regular entries stable_entries reached_terms regular_terms").split()


def run(name, workers):
    result = subprocess.run(["target/release/examples/overlap", name, str(workers)],
                            text=True, capture_output=True, timeout=480)
    if result.returncode:
        raise RuntimeError(result.stderr[-1200:])
    tag, system, basis, _, _ = result.stdout.split()
    assert tag == "solve"
    batches = []
    for line in result.stderr.splitlines():
        if line.startswith("batch "):
            batches.append(dict(zip(FIELDS, map(int, line.split()[1:]), strict=True)))
    return dict(name=name, workers=workers, input_sha256=system, basis_sha256=basis,
                batches=batches)


if __name__ == "__main__":
    for workers in (8, 1):
        for name in ("eco", "bilinear", "mq"):
            print(json.dumps(run(name, workers)), flush=True)
