"""Build a count-only grobx adapter outside the checkout and check its kept spans."""
import json
import runpy
import shutil
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tools"))
import campaign_record
import m34_public_corpus as public
from research_records import iter_jsonl, sha256_file

source, scratch = map(lambda s: Path(s).resolve(), sys.argv[1:])
pin = "0ac297af76c594162e0de80578be9a84e0d3d795"
lib = scratch / "grobx"
lib.mkdir()
subprocess.run(["git", "archive", pin, "-o", scratch / "src.tar"], cwd=source, check=True)
subprocess.run(["tar", "-xf", scratch / "src.tar"], cwd=lib, check=True)
matrix = lib / "src/matrix.rs"
text = matrix.read_text()
marker = "        self.spans.push((taken.from, taken.to));"
assert text.count(marker) == 1
matrix.write_text(text.replace(marker, marker + '\n        eprintln!("span {}", taken.to - taken.from);'))
driver = scratch / "driver"
shutil.copytree(root / "tools/external/grobx-driver", driver, ignore=shutil.ignore_patterns("target"))
manifest = driver / "Cargo.toml"
dependency = 'grobx = { git = "https://github.com/code1-de/grobx", rev = "' + pin + '" }'
assert dependency in manifest.read_text()
manifest.write_text(manifest.read_text().replace(dependency, 'grobx = { path = "../grobx" }'))
subprocess.run(["cargo", "build", "--release", "--offline"], cwd=driver, check=True)

panel = runpy.run_path(str(root / "research/1787-small-field-gap/run.py"))
name = "gamba-minrank_d_3_p_2_q_7_r_2-15"
fixture = panel["ROWS"][name][2]
assert sha256_file(scratch / "minrank") == panel["GAMBA_SHA256"][fixture]
record = campaign_record.gamba_record((scratch / "minrank").read_bytes(), fixture, panel["GAMBA_REVISION"])
ref = next(r for r in iter_jsonl(root / "research/1787-small-field-gap/census.jsonl.gz") if r.get("id") == name)
request = dict(ref["request"], generators=public.generator_texts(record))
path = scratch / "request.json"
path.write_text(json.dumps(request))
binary = driver / "target/release/grobx-driver"
run = subprocess.run([binary, path], capture_output=True, text=True, check=True)
reply = json.loads(run.stdout)
assert reply["basis_reduced_v1"] == ref["grobx"]["basis_reduced_v1"]
assert reply["input_sha256"] == ref["grobx"]["input_sha256"]
spans = [int(l.split()[1]) for l in run.stderr.splitlines() if l.startswith("span ")]
parse = runpy.run_path(str(root / "tools/external/grobx-trajectory.py"))["parse_report"]
rounds = [r for run in parse(reply["report"])["runs"] for r in run["rounds"]]
assert len(spans) == sum(r["kept"] for r in rounds)
print(json.dumps(dict(row="q7", mode="spans", basis=reply["basis_reduced_v1"],
                      binary=sha256_file(binary), rows=len(spans), terms=sum(spans),
                      entries=sum(r["entries"] for r in rounds))))
