#!/usr/bin/env python3
"""Read the block census from the build tagged measured/1692-interreduction-memory."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
CATALOG = ROOT / "research/1135-size-gated-workers/catalog.json"
ROWS = ("zb-eco-13@p31", "zb-katsura-13@p31")
BLOCK_FIELDS = (
    "default_block", "block", "first", "seeds", "field_entries", "lane_entries",
    "matrix_bytes", "prefix_entries", "block_entries", "largest_row",
    "workspace_bytes", "workspaces", "columns",
)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    args = cli.parse_args()

    for row in ROWS:
        digest = None
        for arm in ("default", "64", "32", "serial"):
            env = os.environ.copy()
            env.pop("ZEEBRA_1692_BLOCK", None)
            if arm.isdecimal():
                env["ZEEBRA_1692_BLOCK"] = arm
            team = "--no-interreduction-team" if arm == "serial" else "--interreduction-team"
            run = subprocess.run(
                ["/usr/bin/time", "-l", str(args.binary.resolve()), "--catalog", str(CATALOG),
                 "--id", row, "--engine", "adaptive", "--workers", "8", "--wall-s", "180",
                 "--stages", team],
                env=env, text=True, capture_output=True, check=True, timeout=240,
            )
            reply = json.loads(run.stdout)
            # A refusal or a changed basis does not count as a successful census.
            if reply["status"] != "complete" or not reply["basis_sha256"]:
                raise RuntimeError(f"{row} {arm}: {reply}")
            if digest is None:
                digest = reply["basis_sha256"]
            if reply["basis_sha256"] != digest:
                raise RuntimeError(f"{row} {arm}: basis differs")
            blocks = []
            for line in run.stderr.splitlines():
                if line.startswith("census1692 "):
                    counts = map(int, line.split()[1:])
                    blocks.append(dict(zip(BLOCK_FIELDS, counts, strict=True)))
            if bool(blocks) != (arm != "serial"):
                raise RuntimeError(f"{row} {arm}: unexpected team route")
            rss = next(
                int(line.split()[0]) for line in run.stderr.splitlines()
                if line.strip().endswith("maximum resident set size")
            )
            if blocks:
                entries = 0
                seeds = 0
                for block in blocks:
                    assert block["first"] == seeds and block["prefix_entries"] == entries
                    seeds += block["seeds"]
                    entries += block["block_entries"]
                assert seeds == reply["basis_elements"]
            json.dump(dict(row=row, arm=arm, rss_bytes=rss, reply=reply, blocks=blocks), sys.stdout)
            print(flush=True)


if __name__ == "__main__":
    main()
